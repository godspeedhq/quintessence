"""Minimal C-3-style core: fact store + installed programs + scoped constraints.

This is a cost-accounting model of C-3 sections 3-5, not an L evaluator.
Programs, guards and constraints are written as Python functions that touch
state ONLY through the metered View API below (lookup / has / scan). The
bodies are hand-compiled goal-directed plans, i.e. what C-3 section 9.1's
C_Delta semantics *charges* for a given hint. Whether a generic L evaluator
achieves these plans is C-3's open hypothesis and is NOT tested here.

Charging rules (F-005 section 1.3):
  lookup(head, col, v)  : 1 probe + 1 probe per returned fact
  has(head, tuple)      : 1 probe
  scan(head)            : 1 probe per fact (naive full-state evaluation)
  insert fact, arity a  : a logical words; 2a physical (a index entries)
  delete fact, arity a  : 1 logical word (free mark); 1+a physical
  mint                  : 0 logical; 1 physical (private Alloc high-water mark)
"""
from collections import defaultdict


class View:
    """Read access to a state. `dels`/`ins` overlay gives the post-state."""

    def __init__(self, store, dels=None, ins=None):
        self.s = store
        self.m = store.m
        self.dels = dels or {}
        self.ins = ins or {}
        self._dix = {}
        if ins:
            for h, tups in ins.items():
                ar = store.arity[h]
                for t in tups:
                    for c in range(ar):
                        self._dix.setdefault((h, c, t[c]), []).append(t)

    def lookup(self, head, col, val):
        self.m.probe(1)
        base = self.s.idx[head][col].get(val, ())
        d = self.dels.get(head)
        out = [t for t in base if not (d and t in d)]
        out.extend(self._dix.get((head, col, val), ()))
        self.m.probe(len(out))
        return out

    def one(self, head, col, val, pos):
        r = self.lookup(head, col, val)
        return r[0][pos] if r else None

    def has(self, head, tup):
        self.m.probe(1)
        if tup in self.ins.get(head, ()):
            return True
        d = self.dels.get(head)
        return tup in self.s.rel[head] and not (d and tup in d)

    def scan(self, head):
        d = self.dels.get(head)
        out = [t for t in self.s.rel[head] if not (d and t in d)]
        out.extend(self.ins.get(head, ()))
        self.m.probe(len(out))
        return out


class Store:
    def __init__(self, meter, schema):
        self.m = meter
        self.arity = dict(schema)
        self.rel = {h: set() for h in schema}
        self.idx = {h: [defaultdict(set) for _ in range(a)] for h, a in schema.items()}

    def add_schema(self, schema):
        for h, a in schema.items():
            self.arity[h] = a
            self.rel[h] = set()
            self.idx[h] = [defaultdict(set) for _ in range(a)]

    def _ins(self, h, t):
        if t in self.rel[h]:
            return
        self.rel[h].add(t)
        for c, v in enumerate(t):
            self.idx[h][c][v].add(t)
        a = self.arity[h]
        self.m.write(a, 2 * a)

    def _del(self, h, t):
        if t not in self.rel[h]:
            return
        self.rel[h].discard(t)
        for c, v in enumerate(t):
            s = self.idx[h][c][v]
            s.discard(t)
            if not s:
                del self.idx[h][c][v]
        self.m.write(1, 1 + self.arity[h])

    def space_words(self, heads=None):
        hs = heads if heads is not None else self.rel.keys()
        logical = sum(self.arity[h] * len(self.rel[h]) for h in hs)
        return logical, 2 * logical


class Prog:
    def __init__(self, name, writes, delta, guard=None):
        self.name, self.writes, self.delta, self.guard = name, set(writes), delta, guard


class Constraint:
    def __init__(self, name, scope, check, owner=None):
        self.name, self.scope, self.check, self.owner = name, set(scope), check, owner


class Core:
    """invoke(p, o, args, w) of C-3 section 4, steps 1-7 (no Pi0 meta-policy:
    installation is done directly; only the per-commit costs are measured)."""

    def __init__(self, meter, scoped=True):
        self.m = meter
        self.store = Store(meter, {})
        self.constraints = []
        self.alloc = 0
        self.scoped = scoped
        self.seal_ignores_trigger = False  # E5 ablation: seal written as "invoked in P" only

    def install(self, schema, constraints=(), seal_progs=None):
        self.store.add_schema(schema)
        self.constraints.extend(constraints)
        if seal_progs is not None:
            heads = set(schema)
            allowed = set(seal_progs)

            def seal(pre, post, dels, ins, invoked, heads=heads, allowed=allowed):
                # (exists head in V touched) -> invoked in P.  O(1) with invoked(o) an input.
                self.m.probe(1)
                if self.seal_ignores_trigger:
                    return invoked in allowed
                touched = any(s for h, s in dels.items() if h in heads) or \
                    any(s for h, s in ins.items() if h in heads)
                return (not touched) or invoked in allowed

            self.constraints.append(Constraint("seal", heads, seal))

    def mint(self):
        self.alloc += 1
        self.m.write(0, 1)
        return self.alloc

    def invoke(self, prog, args, w=None):
        m = self.m
        pre = View(self.store)
        if prog.guard is not None:
            m.phase = "guard"
            lab = prog.guard(pre, args, w)
            if lab:
                m.phase = "ref"
                return False, lab
        m.phase = "delta"
        dl, il = prog.delta(pre, args, w, self.mint)
        dels, ins = defaultdict(set), defaultdict(set)
        for h, t in dl:
            if t in self.store.rel[h]:
                dels[h].add(t)
        for h, t in il:
            if t in dels[h]:
                dels[h].discard(t)
            elif t not in self.store.rel[h]:
                ins[h].add(t)
        touched = {h for h, s in dels.items() if s} | {h for h, s in ins.items() if s}
        assert touched <= prog.writes, (prog.name, touched - prog.writes)
        m.phase = "constraint"
        post = View(self.store, dels, ins)
        for c in self.constraints:
            if self.scoped and not (c.scope & touched):
                continue
            if not c.check(pre, post, dels, ins, prog.name):
                m.phase = "ref"
                return False, "violation(%s)" % c.name
        m.phase = "apply"
        for h, s in dels.items():
            for t in s:
                self.store._del(h, t)
        for h, s in ins.items():
            for t in s:
                self.store._ins(h, t)
        m.phase = "ref"
        return True, None


# ---------------------------------------------------------------------------
# Generic (structure-agnostic) recursive checks over a binary edge relation
# given by a step function. These are the evaluator strategies compared in
# experiment E3/E4: they are NOT specialised to trees or DAGs.
# ---------------------------------------------------------------------------

def reach(view, start, target, step):
    """Seeded goal-directed search: does `start` reach `target`?"""
    if start == target:
        return True
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y in step(view, x):
            if y == target:
                return True
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return False


def reach_bidir(view, a, b, fwd, bwd):
    """Hint-free seeded search: alternate forward from a and backward from b."""
    if a == b:
        return True
    fa, fb = {a}, {b}
    qa, qb = [a], [b]
    turn = 0
    while qa and qb:
        turn ^= 1
        if len(qa) < len(qb) or (len(qa) == len(qb) and turn):
            nq = []
            for x in qa:
                for y in fwd(view, x):
                    if y in fb:
                        return True
                    if y not in fa:
                        fa.add(y)
                        nq.append(y)
            qa = nq
        else:
            nq = []
            for x in qb:
                for y in bwd(view, x):
                    if y in fa:
                        return True
                    if y not in fb:
                        fb.add(y)
                        nq.append(y)
            qb = nq
    return False


def naive_acyclic(view, edges):
    """Full-state re-check: Kahn's algorithm over all edges (O(n+m) per commit)."""
    out, indeg = defaultdict(list), defaultdict(int)
    nodes = set()
    for u, v in edges:
        view.m.probe(1)
        out[u].append(v)
        indeg[v] += 1
        nodes.add(u)
        nodes.add(v)
    q = [x for x in nodes if indeg[x] == 0]
    seen = 0
    while q:
        x = q.pop()
        seen += 1
        for y in out[x]:
            view.m.probe(1)
            indeg[y] -= 1
            if indeg[y] == 0:
                q.append(y)
    return seen == len(nodes)


def naive_lfp_acyclic(view, edges):
    """D1-style: materialise R+ by semi-naive LFP, then test irreflexivity.
    Charged one probe per derived tuple and per join probe."""
    succ = defaultdict(list)
    for u, v in edges:
        view.m.probe(1)
        succ[u].append(v)
    tc = set(edges)
    delta = set(edges)
    while delta:
        new = set()
        for (x, y) in delta:
            for z in succ.get(y, ()):
                view.m.probe(1)
                if (x, z) not in tc:
                    new.add((x, z))
        tc |= new
        delta = new
    view.m.probe(len(tc))
    return all(x != y for x, y in tc)
