"""C-3 section 10 constructions of the four visible structures on the core.

Each class installs an extension (heads, programs, scoped constraints, seal)
and exposes the S-operations as single program invocations (mechanism M-op).
Witness-variant clients compute witnesses in phase 'client' (not core work).
"""
from core import Core, Prog, Constraint, View, reach, reach_bidir, naive_acyclic, naive_lfp_acyclic
from refs import pk_reorder


class DB:
    """Delta builder with cancellation (del then ins of the same fact = no-op)."""

    def __init__(self):
        self.d, self.i = set(), set()

    def dele(self, h, t):
        if (h, t) in self.i:
            self.i.discard((h, t))
        else:
            self.d.add((h, t))

    def ins(self, h, t):
        if (h, t) in self.d:
            self.d.discard((h, t))
        else:
            self.i.add((h, t))

    def out(self):
        return list(self.d), list(self.i)


def _ins(ins, h):
    return ins.get(h, ())


def _del(dels, h):
    return dels.get(h, ())


# ======================================================================== KV
class C3KV:
    def __init__(self, core, count_witness=True):
        self.c, self.m, self.cw = core, core.m, count_witness
        schema = {"kv": 2}
        if count_witness:
            schema["count"] = 1

        def fd(pre, post, dels, ins, o):
            for (k, v) in _ins(ins, "kv"):
                if len(post.lookup("kv", 0, k)) != 1:
                    return False
            return True

        cons = [Constraint("kv.fd", {"kv"}, fd)]
        if count_witness:
            def cnt(pre, post, dels, ins, o):
                a = pre.scan("count")
                b = post.scan("count")
                if not a:  # installation: count must start at |kv| = 0
                    return b == [(0,)] and not post.scan("kv")
                return b[0][0] == a[0][0] + len(_ins(ins, "kv")) - len(_del(dels, "kv"))
            cons.append(Constraint("kv.count", {"kv", "count"}, cnt))

        def put_delta(pre, a, w, mint):
            k, v = a
            db = DB()
            old = pre.lookup("kv", 0, k)
            for t in old:
                db.dele("kv", t)
            db.ins("kv", (k, v))
            if count_witness and not old:
                c = pre.scan("count")[0][0]
                db.dele("count", (c,))
                db.ins("count", (c + 1,))
            return db.out()

        def rm_guard(pre, a, w):
            return None if pre.lookup("kv", 0, a[0]) else "absent"

        def rm_delta(pre, a, w, mint):
            db = DB()
            for t in pre.lookup("kv", 0, a[0]):
                db.dele("kv", t)
            if count_witness:
                c = pre.scan("count")[0][0]
                db.dele("count", (c,))
                db.ins("count", (c - 1,))
            return db.out()

        W = set(schema)
        self.put_p = Prog("kv.put", W, put_delta)
        self.rm_p = Prog("kv.remove", W, rm_delta, rm_guard)
        init = Prog("kv.init", W, lambda pre, a, w, mint: ([], [("count", (0,))]))
        core.install(schema, cons, seal_progs={"kv.put", "kv.remove", "kv.init"})
        if count_witness:
            assert core.invoke(init, ())[0]

    def put(self, k, v):
        return self.c.invoke(self.put_p, (k, v))

    def remove(self, k):
        return self.c.invoke(self.rm_p, (k,))

    def get(self, k):
        self.m.phase = "obs"
        r = View(self.c.store).lookup("kv", 0, k)
        self.m.phase = "ref"
        return r[0][1] if r else None

    def size(self):
        self.m.phase = "obs"
        v = View(self.c.store)
        r = v.scan("count")[0][0] if self.cw else len(v.scan("kv"))
        self.m.phase = "ref"
        return r


# ===================================================================== table
class C3Table:
    """Columnar form with row identity: Row(r), A(r,a) [key], B(r,b), C(r,c), Sum(s)."""

    def __init__(self, core):
        self.c, self.m = core, core.m
        schema = {"Row": 1, "A": 2, "B": 2, "C": 2, "Sum": 1}
        attrs = ("A", "B", "C")

        def cells(pre, post, dels, ins, o):
            for h in attrs:
                for (r, v) in _ins(ins, h):
                    if len(post.lookup(h, 0, r)) != 1 or not post.has("Row", (r,)):
                        return False
            for (r,) in _ins(ins, "Row"):          # NOT NULL
                for h in attrs:
                    if not post.lookup(h, 0, r):
                        return False
            for (r,) in _del(dels, "Row"):          # no orphan cells
                for h in attrs:
                    if post.lookup(h, 0, r):
                        return False
            for h in attrs:                          # deleted cell of a live row
                for (r, v) in _del(dels, h):
                    if post.has("Row", (r,)) and not post.lookup(h, 0, r):
                        return False
            return True

        def key(pre, post, dels, ins, o):
            for (r, a) in _ins(ins, "A"):
                if len(post.lookup("A", 1, a)) != 1:
                    return False
            return True

        def sm(pre, post, dels, ins, o):
            a, b = pre.scan("Sum"), post.scan("Sum")
            if not a:
                return b == [(0,)] and not post.scan("C")
            d = sum(v for (_, v) in _ins(ins, "C")) - sum(v for (_, v) in _del(dels, "C"))
            return b[0][0] == a[0][0] + d

        cons = [Constraint("t.cells", set(schema), cells), Constraint("t.key", {"A"}, key),
                Constraint("t.sum", {"C", "Sum"}, sm)]

        def ins_delta(pre, a, w, mint):
            x, y, z = a
            r = mint()
            s = pre.scan("Sum")[0][0]
            return [("Sum", (s,))], [("Row", (r,)), ("A", (r, x)), ("B", (r, y)), ("C", (r, z)), ("Sum", (s + z,))]

        def upd_guard(pre, a, w):
            return None if pre.lookup("A", 1, a[0]) else "absent"

        def upd_delta(pre, a, w, mint):
            r = pre.lookup("A", 1, a[0])[0][0]
            old = pre.lookup("C", 0, r)[0]
            s = pre.scan("Sum")[0][0]
            return ([("C", old), ("Sum", (s,))],
                    [("C", (r, a[1])), ("Sum", (s - old[1] + a[1],))])

        def del_delta(pre, a, w, mint):
            r = pre.lookup("A", 1, a[0])[0][0]
            dl = [("Row", (r,))]
            cv = 0
            for h in attrs:
                for t in pre.lookup(h, 0, r):
                    dl.append((h, t))
                    if h == "C":
                        cv = t[1]
            s = pre.scan("Sum")[0][0]
            dl.append(("Sum", (s,)))
            return dl, [("Sum", (s - cv,))]

        W = set(schema)
        self.ins_p = Prog("t.insert", W, ins_delta)
        self.upd_p = Prog("t.update", W, upd_delta, upd_guard)
        self.del_p = Prog("t.delete", W, del_delta, upd_guard)
        core.install(schema, cons, seal_progs={"t.insert", "t.update", "t.delete", "t.init"})
        assert core.invoke(Prog("t.init", W, lambda pre, a, w, mint: ([], [("Sum", (0,))])), ())[0]

    def insert(self, a, b, c):
        return self.c.invoke(self.ins_p, (a, b, c))

    def update_c(self, a, c):
        return self.c.invoke(self.upd_p, (a, c))

    def delete(self, a):
        return self.c.invoke(self.del_p, (a,))

    def total(self, witness=True):
        self.m.phase = "obs"
        v = View(self.c.store)
        r = v.scan("Sum")[0][0] if witness else sum(t[1] for t in v.scan("C"))
        self.m.phase = "ref"
        return r


# ====================================================================== tree
def t_up(v, x):
    return [t[0] for t in v.lookup("Child", 1, x)]


def t_down(v, x):
    return [t[1] for t in v.lookup("Child", 0, x)]


def n_fwd(v, x):
    return [t[1] for t in v.lookup("Next", 0, x)]


def n_bwd(v, x):
    return [t[0] for t in v.lookup("Next", 1, x)]


class C3Tree:
    """Node(x), Root(x), Label(x,l), Child(p,c), First(p,c), Next(a,b) [+ Rank(x,k)].

    acyc selects the strategy for C5 (Child acyclic) and C7 (Next acyclic):
      'up'    seeded, always walk upward from the new parent (fixed hint)
      'hint'  C-3 section 9.2 plan: if the new child has no children, done (fresh);
              else walk upward from the new parent. C7: walk Next backward.
      'bidir' hint-free seeded bidirectional search
      'naive' full re-check (Kahn) of Child and Next on every commit
      'lfp'   D1-style: materialise Child+ / Next+ by semi-naive LFP every commit
      'rank'  stored witness Rank(x,k) with FO check rank(p) < rank(c); C7 as 'hint'
    """

    def __init__(self, core, acyc="hint"):
        self.c, self.m, self.acyc = core, core.m, acyc
        self.max_rank = 0
        schema = {"Node": 1, "Root": 1, "Label": 2, "Child": 2, "First": 2, "Next": 2}
        if acyc == "rank":
            schema["Rank"] = 2
        S = set(schema)

        def local(pre, post, dels, ins, o):
            # C1 label total+functional, C2 unique parent, C3 root no parent, C4 parent exists
            for (x, l) in _ins(ins, "Label"):
                if len(post.lookup("Label", 0, x)) != 1:
                    return False
            for (x, l) in _del(dels, "Label"):
                if post.has("Node", (x,)) and not post.lookup("Label", 0, x):
                    return False
            for (p, c) in _ins(ins, "Child"):
                if len(post.lookup("Child", 1, c)) != 1 or post.has("Root", (c,)):
                    return False
                if not (post.has("Node", (p,)) and post.has("Node", (c,))):
                    return False
            for (p, c) in _del(dels, "Child"):
                if post.has("Node", (c,)) and not post.lookup("Child", 1, c):
                    return False
            for (x,) in _ins(ins, "Node"):
                if not (post.has("Root", (x,)) or post.lookup("Child", 1, x)):
                    return False
                if not post.lookup("Label", 0, x):
                    return False
            for (x,) in _del(dels, "Node"):
                for h in ("Child", "First", "Next"):
                    if post.lookup(h, 0, x) or post.lookup(h, 1, x):
                        return False
                if post.lookup("Label", 0, x):
                    return False
            return True

        def sib(pre, post, dels, ins, o):
            # C6: First/Next functional, injective, same parent, predecessor-less child is First
            aff = set()
            for h in ("First", "Next", "Child"):
                for t in list(_ins(ins, h)) + list(_del(dels, h)):
                    aff.add(t[1])
                    if h == "Next":
                        aff.add(t[0])
            for (p, f) in _ins(ins, "First"):
                if len(post.lookup("First", 0, p)) != 1 or not post.has("Child", (p, f)):
                    return False
            for c in aff:
                if not post.has("Node", (c,)):
                    continue
                par = post.lookup("Child", 1, c)
                if not par:
                    if post.lookup("Next", 0, c) or post.lookup("Next", 1, c):
                        return False
                    continue
                p = par[0][0]
                pr = post.lookup("Next", 1, c)
                sc = post.lookup("Next", 0, c)
                if len(pr) > 1 or len(sc) > 1:
                    return False
                for t in pr:
                    if not post.has("Child", (p, t[0])):
                        return False
                for t in sc:
                    if not post.has("Child", (p, t[1])):
                        return False
                if post.has("First", (p, c)) != (not pr):
                    return False
            return True

        def acyc_child(pre, post, dels, ins, o ):
            new = list(_ins(ins, "Child"))
            if self.acyc == "naive":
                return naive_acyclic(post, post.scan("Child"))
            if self.acyc == "lfp":
                return naive_lfp_acyclic(post, post.scan("Child"))
            if self.acyc == "rank" or not new:
                return True  # rank: handled by rank constraint
            for (p, c) in new:
                if self.acyc == "up":
                    bad = reach(post, p, c, t_up)
                elif self.acyc == "hint":
                    bad = bool(t_down(post, c)) and reach(post, p, c, t_up)
                else:
                    bad = reach_bidir(post, c, p, t_down, t_up)
                if bad:
                    return False
            return True

        def acyc_next(pre, post, dels, ins, o ):
            new = list(_ins(ins, "Next"))
            if self.acyc == "naive":
                return naive_acyclic(post, post.scan("Next"))
            if self.acyc == "lfp":
                return naive_lfp_acyclic(post, post.scan("Next"))
            if not new:
                return True
            for (a, b) in new:
                if self.acyc == "bidir":
                    bad = reach_bidir(post, b, a, n_fwd, n_bwd)
                else:
                    bad = reach(post, a, b, n_bwd)
                if bad:
                    return False
            return True

        cons = [Constraint("tree.local", S, local), Constraint("tree.sib", S, sib),
                Constraint("tree.C5", {"Child"}, acyc_child), Constraint("tree.C7", {"Next"}, acyc_next)]

        if acyc == "rank":
            def rk(v, x):
                r = v.lookup("Rank", 0, x)
                return r[0][1] if len(r) == 1 else None

            def rank_c(pre, post, dels, ins, o):
                chk = set(_ins(ins, "Child"))
                for (x, k) in _ins(ins, "Rank"):
                    if len(post.lookup("Rank", 0, x)) != 1:
                        return False
                    for p in t_up(post, x):
                        chk.add((p, x))
                    for c in t_down(post, x):
                        chk.add((x, c))
                for (x,) in _ins(ins, "Node"):
                    if rk(post, x) is None:
                        return False
                for (p, c) in chk:
                    a, b = rk(post, p), rk(post, c)
                    if a is None or b is None or not a < b:
                        return False
                return True
            cons.append(Constraint("tree.rank", {"Child", "Rank", "Node"}, rank_c))

        def walk(pre, p, i, skip):
            """(a, b) such that the new child goes between a and b; skips node `skip`."""
            f = pre.lookup("First", 0, p)
            b = f[0][1] if f else None
            if b is not None and b == skip:
                b = pre.one("Next", 0, b, 1)
            a = None
            while i > 0 and b is not None:
                a = b
                b = pre.one("Next", 0, b, 1)
                if b is not None and b == skip:
                    b = pre.one("Next", 0, b, 1)
                i -= 1
            return a, b

        def link(db, p, x, a, b, pre):
            if a is None:
                for t in pre.lookup("First", 0, p):
                    db.dele("First", t)
                db.ins("First", (p, x))
            else:
                if b is not None:
                    db.dele("Next", (a, b))
                db.ins("Next", (a, x))
            if b is not None:
                db.ins("Next", (x, b))

        def ins_guard(pre, a, w):
            return None if pre.has("Node", (a[0],)) else "absent"

        def ins_delta(pre, a, w, mint):
            p, i, l = a
            x = mint()
            db = DB()
            db.ins("Node", (x,))
            db.ins("Label", (x, l))
            db.ins("Child", (p, x))
            aa, bb = walk(pre, p, i, None)
            link(db, p, x, aa, bb, pre)
            if acyc == "rank":
                db.ins("Rank", (x, w))
            return db.out()

        def mv_guard(pre, a, w ):
            n, p2, i = a
            if not (pre.has("Node", (n,)) and pre.has("Node", (p2,))) or pre.has("Root", (n,)):
                return "absent"
            if self.acyc != "rank" and reach(pre, p2, n, t_up):
                return "cycle"
            return None

        def mv_delta(pre, a, w, mint):
            n, p2, i = a
            db = DB()
            op = pre.lookup("Child", 1, n)[0][0]
            pr = pre.lookup("Next", 1, n)
            sc = pre.lookup("Next", 0, n)
            pred = pr[0][0] if pr else None
            succ = sc[0][1] if sc else None
            db.dele("Child", (op, n))
            if pred is not None:
                db.dele("Next", (pred, n))
            if succ is not None:
                db.dele("Next", (n, succ))
            if pred is not None and succ is not None:
                db.ins("Next", (pred, succ))
            if pred is None:
                db.dele("First", (op, n))
                if succ is not None:
                    db.ins("First", (op, succ))
            db.ins("Child", (p2, n))
            aa, bb = walk(pre, p2, i, n)
            # link with awareness of the unlink above (DB cancels opposite edits)
            if aa is None:
                f = pre.lookup("First", 0, p2)
                cur = f[0][1] if f else None
                if cur == n:
                    cur = succ
                if cur is not None:
                    db.dele("First", (p2, cur))
                db.ins("First", (p2, n))
            else:
                if bb is not None:
                    db.dele("Next", (aa, bb))
                db.ins("Next", (aa, n))
            if bb is not None:
                db.ins("Next", (n, bb))
            if acyc == "rank" and w:
                for x, (old, new) in w.items():
                    db.dele("Rank", (x, old))
                    db.ins("Rank", (x, new))
            return db.out()

        W = S
        self.ins_p = Prog("tree.insertChild", W, ins_delta, ins_guard)
        self.mv_p = Prog("tree.move", W, mv_delta, mv_guard)

        def init_delta(pre, a, w, mint):
            r = mint()
            self.root = r
            ins = [("Node", (r,)), ("Root", (r,)), ("Label", (r, "root"))]
            if acyc == "rank":
                ins.append(("Rank", (r, 0)))
            return [], ins
        core.install(schema, cons, seal_progs={"tree.insertChild", "tree.move", "tree.init"})
        assert core.invoke(Prog("tree.init", W, init_delta), ())[0]

    # -- client side (witness computation is charged to phase 'client')
    def _rank(self, x):
        r = View(self.c.store).lookup("Rank", 0, x)
        return r[0][1]

    def insert_child(self, p, i, l):
        w = None
        if self.acyc == "rank":
            self.m.phase = "client"
            w = self._rank(p) + 1
            self.max_rank = max(self.max_rank, w)
            self.m.phase = "ref"
        ok, lab = self.c.invoke(self.ins_p, (p, i, l), w)
        return self.last_id() if ok else None

    def last_id(self):
        return self.c.alloc

    def move(self, n, p2, i):
        w = None
        self.last_witness = 0
        if self.acyc == "rank":
            self.m.phase = "client"
            v = View(self.c.store)
            rp, rn = self._rank(p2), self._rank(n)
            w = {}
            if rp >= rn:
                d = rp + 1 - rn
                st = [n]
                while st:
                    x = st.pop()
                    rx = v.lookup("Rank", 0, x)[0][1]
                    w[x] = (rx, rx + d)
                    self.max_rank = max(self.max_rank, rx + d)
                    st.extend(t_down(v, x))
            self.last_witness = 2 * len(w)
            self.m.phase = "ref"
        ok, lab = self.c.invoke(self.mv_p, (n, p2, i), w)
        return ok

    def children(self, p):
        self.m.phase = "obs"
        v = View(self.c.store)
        out = []
        f = v.lookup("First", 0, p)
        x = f[0][1] if f else None
        while x is not None:
            out.append(x)
            x = v.one("Next", 0, x, 1)
        self.m.phase = "ref"
        return out


# ===================================================================== graph
def g_succ(v, x):
    return [v.one("Tgt", 0, e, 1) for (e, _) in v.lookup("Src", 1, x)]


def g_pred(v, x):
    return [v.one("Src", 0, e, 1) for (e, _) in v.lookup("Tgt", 1, x)]


class C3Graph:
    """Vtx(n), Edge(e), Src(e,n), Tgt(e,n), ELab(e,l) [+ TRank(n,k)].
    dag: None (plain multigraph), 'seeded' (forward search from v), 'bidir',
    'naive' (Kahn every commit), 'rank' (stored topological-order witness, PK client)."""

    def __init__(self, core, dag=None):
        self.c, self.m, self.dag = core, core.m, dag
        schema = {"Vtx": 1, "Edge": 1, "Src": 2, "Tgt": 2, "ELab": 2}
        if dag == "rank":
            schema["TRank"] = 2
        S = set(schema)
        self.next_rank = 0

        def local(pre, post, dels, ins, o):
            for h in ("Src", "Tgt", "ELab"):
                for (e, x) in _ins(ins, h):
                    if len(post.lookup(h, 0, e)) != 1 or not post.has("Edge", (e,)):
                        return False
                    if h != "ELab" and not post.has("Vtx", (x,)):
                        return False
            for (e,) in _ins(ins, "Edge"):
                for h in ("Src", "Tgt", "ELab"):
                    if not post.lookup(h, 0, e):
                        return False
            for (x,) in _del(dels, "Vtx"):
                if post.lookup("Src", 1, x) or post.lookup("Tgt", 1, x):
                    return False
            for (e,) in _del(dels, "Edge"):
                for h in ("Src", "Tgt", "ELab"):
                    if post.lookup(h, 0, e):
                        return False
            return True

        cons = [Constraint("g.local", S, local)]

        if dag in ("seeded", "bidir", "naive"):
            def acyc(pre, post, dels, ins, o):
                new = list(_ins(ins, "Src"))
                if dag == "naive":
                    es = [(post.one("Src", 0, e, 1), post.one("Tgt", 0, e, 1)) for (e,) in post.scan("Edge")]
                    return naive_acyclic(post, es)
                if not new:
                    return True
                for (e, u) in new:
                    v = post.one("Tgt", 0, e, 1)
                    if dag == "seeded":
                        bad = reach(post, v, u, g_succ)
                    else:
                        bad = reach_bidir(post, v, u, g_succ, g_pred)
                    if bad:
                        return False
                return True
            cons.append(Constraint("g.dag", {"Src", "Tgt"}, acyc))
        if dag == "rank":
            def rk(v, x):
                r = v.lookup("TRank", 0, x)
                return r[0][1] if len(r) == 1 else None

            def rank_c(pre, post, dels, ins, o):
                chk = []
                for (e, u) in _ins(ins, "Src"):
                    chk.append((u, post.one("Tgt", 0, e, 1)))
                for (x, k) in _ins(ins, "TRank"):
                    if len(post.lookup("TRank", 0, x)) != 1:
                        return False
                    for y in g_succ(post, x):
                        chk.append((x, y))
                    for y in g_pred(post, x):
                        chk.append((y, x))
                for (x,) in _ins(ins, "Vtx"):
                    if rk(post, x) is None:
                        return False
                for (a, b) in chk:
                    ra, rb = rk(post, a), rk(post, b)
                    if ra is None or rb is None or not ra < rb:
                        return False
                return True
            cons.append(Constraint("g.rank", {"Src", "Tgt", "TRank", "Vtx"}, rank_c))

        def an_delta(pre, a, w, mint):
            x = mint()
            ins = [("Vtx", (x,))]
            if dag == "rank":
                ins.append(("TRank", (x, w)))
            return [], ins

        def ae_guard(pre, a, w):
            return None if pre.has("Vtx", (a[0],)) and pre.has("Vtx", (a[1],)) else "absent"

        def ae_delta(pre, a, w, mint):
            u, v, l = a
            e = mint()
            dl, il = [], [("Edge", (e,)), ("Src", (e, u)), ("Tgt", (e, v)), ("ELab", (e, l))]
            if dag == "rank" and w:
                for x, (old, new) in w.items():
                    dl.append(("TRank", (x, old)))
                    il.append(("TRank", (x, new)))
            return dl, il

        def rn_delta(pre, a, w, mint):
            x = a[0]
            dl = [("Vtx", (x,))]
            for h in ("Src", "Tgt"):
                for (e, _) in pre.lookup(h, 1, x):
                    dl += [("Edge", (e,))] + [(hh, t) for hh in ("Src", "Tgt", "ELab") for t in pre.lookup(hh, 0, e)]
            if dag == "rank":
                dl += [("TRank", t) for t in pre.lookup("TRank", 0, x)]
            return dl, []

        def rn_guard(pre, a, w):
            return None if pre.has("Vtx", (a[0],)) else "absent"

        self.an_p = Prog("g.addNode", S, an_delta)
        self.ae_p = Prog("g.addEdge", S, ae_delta, ae_guard)
        self.rn_p = Prog("g.removeNode", S, rn_delta, rn_guard)
        core.install(schema, cons, seal_progs={"g.addNode", "g.addEdge", "g.removeNode"})

    def add_node(self):
        w = None
        if self.dag == "rank":
            self.next_rank += 1
            w = self.next_rank
        ok, _ = self.c.invoke(self.an_p, (), w)
        return self.c.alloc

    def add_edge(self, u, v, l=0):
        w = None
        self.last_witness = 0
        if self.dag == "rank":
            self.m.phase = "client"
            pre = View(self.c.store)
            ok, new = pk_reorder(u, v, lambda x: g_succ(pre, x), lambda x: g_pred(pre, x),
                                 lambda x: pre.lookup("TRank", 0, x)[0][1], self.m.probe)
            w = {x: (pre.lookup("TRank", 0, x)[0][1], r) for x, r in new.items()} if ok else {}
            self.last_witness = 2 * len(w)
            self.m.phase = "ref"
        ok, lab = self.c.invoke(self.ae_p, (u, v, l), w)
        return ok

    def remove_node(self, x):
        return self.c.invoke(self.rn_p, (x,))[0]

    def reachable(self, a, b):
        self.m.phase = "obs"
        r = reach(View(self.c.store), a, b, g_succ)
        self.m.phase = "ref"
        return r
