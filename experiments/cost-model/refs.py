"""Specialised reference implementations R_S, metered on a word-RAM model.

Every pointer/field read is one probe; every field write is one word.
These are the 'challenger' references of C-3 section 8.1. The thin core
(C-3 beta, section 11) runs exactly these, plus a per-commit overhead
(see thin_overhead in run.py).
"""


# ---------------------------------------------------------------- hashing
class HashTab:
    """Chained hash table with doubling; nodes are (key, val, next) = 3 words."""

    MULT = 11400714819323198485

    def __init__(self, m, bits=3):
        self.m = m
        self.bits = bits
        self.B = [[] for _ in range(1 << bits)]
        self.count = 0
        m.write(1 << bits)

    def _h(self, k):
        return ((hash(k) * self.MULT) & 0xFFFFFFFFFFFFFFFF) >> (64 - self.bits)

    def _find(self, k):
        self.m.probe(1)
        ch = self.B[self._h(k)]
        for e in ch:
            self.m.probe(1)
            if e[0] == k:
                return ch, e
        return ch, None

    def get(self, k):
        _, e = self._find(k)
        return None if e is None else e[1]

    def put(self, k, v):
        ch, e = self._find(k)
        if e is not None:
            e[1] = v
            self.m.write(1)
            return False
        ch.insert(0, [k, v])
        self.m.write(3 + 1 + 1)  # node, bucket head, count
        self.count += 1
        if self.count > len(self.B):
            self._grow()
        return True

    def delete(self, k):
        ch, e = self._find(k)
        if e is None:
            return False
        ch.remove(e)
        self.count -= 1
        self.m.write(2)  # unlink pointer, count
        return True

    def _grow(self):
        old = self.B
        self.bits += 1
        self.B = [[] for _ in range(1 << self.bits)]
        self.m.write(1 << self.bits)
        for ch in old:
            for e in ch:
                self.m.probe(1)
                self.B[self._h(e[0])].insert(0, e)
                self.m.write(2)

    def space(self):
        return len(self.B) + 3 * self.count + 1


class RefKV:
    def __init__(self, m):
        self.m = m
        self.h = HashTab(m)

    def put(self, k, v):
        self.h.put(k, v)

    def get(self, k):
        return self.h.get(k)

    def remove(self, k):
        return self.h.delete(k)

    def size(self):
        self.m.probe(1)
        return self.h.count

    def space(self):
        return self.h.space()


class RefTable:
    """Rows (a, b, c) with candidate key a; hash index on a; running SUM(c)."""

    def __init__(self, m):
        self.m = m
        self.idx = HashTab(m)
        self.rows = {}
        self.nextid = 0
        self.sum = 0

    def insert(self, a, b, c):
        if self.idx.get(a) is not None:
            return False
        self.nextid += 1
        r = self.nextid
        self.rows[r] = [a, b, c]
        self.m.write(3)
        self.idx.put(a, r)
        self.sum += c
        self.m.probe(1)
        self.m.write(1)
        return True

    def update_c(self, a, c):
        r = self.idx.get(a)
        if r is None:
            return False
        self.m.probe(1)
        old = self.rows[r][2]
        self.rows[r][2] = c
        self.m.write(1)
        self.sum += c - old
        self.m.probe(1)
        self.m.write(1)
        return True

    def delete(self, a):
        r = self.idx.get(a)
        if r is None:
            return False
        self.m.probe(1)
        old = self.rows.pop(r)[2]
        self.idx.delete(a)
        self.m.write(1)  # free mark
        self.sum -= old
        self.m.probe(1)
        self.m.write(1)
        return True

    def total(self):
        self.m.probe(1)
        return self.sum

    def space(self):
        return 3 * len(self.rows) + self.idx.space() + 1


# ---------------------------------------------------------------- treap
class TN:
    __slots__ = ("l", "r", "p", "pr", "sz", "val")

    def __init__(self, val, pr):
        self.l = self.r = self.p = None
        self.pr, self.sz, self.val = pr, 1, val


class Treap:
    """Implicit treap with parent pointers (sequence with O(log n) split/merge/index)."""

    def __init__(self, m, rng):
        self.m, self.rng = m, rng

    def node(self, val):
        self.m.write(6)
        return TN(val, self.rng.random())

    @staticmethod
    def size(t):
        return t.sz if t else 0

    def _upd(self, t):
        t.sz = 1 + (t.l.sz if t.l else 0) + (t.r.sz if t.r else 0)
        self.m.write(1)

    def merge(self, a, b):
        if a is None:
            return b
        if b is None:
            return a
        self.m.probe(2)
        if a.pr > b.pr:
            a.r = self.merge(a.r, b)
            a.r.p = a
            self.m.write(2)
            self._upd(a)
            return a
        b.l = self.merge(a, b.l)
        b.l.p = b
        self.m.write(2)
        self._upd(b)
        return b

    def split(self, t, k):
        """(first k elements, rest)."""
        if t is None:
            return None, None
        self.m.probe(1)
        ls = t.l.sz if t.l else 0
        if k <= ls:
            L, R = self.split(t.l, k)
            t.l = R
            if R:
                R.p = t
            self.m.write(2)
            self._upd(t)
            if L:
                L.p = None
                self.m.write(1)
            return L, t
        L, R = self.split(t.r, k - ls - 1)
        t.r = L
        if L:
            L.p = t
        self.m.write(2)
        self._upd(t)
        if R:
            R.p = None
            self.m.write(1)
        return t, R

    def index(self, x):
        self.m.probe(1)
        i = x.l.sz if x.l else 0
        while x.p is not None:
            self.m.probe(1)
            if x is x.p.r:
                i += (x.p.l.sz if x.p.l else 0) + 1
            x = x.p
        return i

    def root_of(self, x):
        while x.p is not None:
            self.m.probe(1)
            x = x.p
        return x


# ---------------------------------------------------------------- trees
class RefTreeLinked:
    """Parent pointer + first-child + doubly linked siblings (same shape as C-3's facts)."""

    def __init__(self, m):
        self.m = m
        self.parent, self.first, self.next, self.prev, self.label = {}, {}, {}, {}, {}
        self.n = 0
        self.root = self._new(None, "root")

    def _new(self, p, l):
        self.n += 1
        x = self.n
        self.parent[x], self.label[x] = p, l
        self.first[x] = self.next[x] = self.prev[x] = None
        self.m.write(5)
        return x

    def _walk(self, p, i, skip=None):
        """Return (a, b): insert between a (None = at front) and b."""
        self.m.probe(1)
        b = self.first[p]
        if b == skip and b is not None:
            self.m.probe(1)
            b = self.next[b]
        a = None
        while i > 0 and b is not None:
            a = b
            self.m.probe(1)
            b = self.next[b]
            if b == skip and b is not None:
                self.m.probe(1)
                b = self.next[b]
            i -= 1
        return a, b

    def _link(self, x, p, a, b):
        self.parent[x], self.prev[x], self.next[x] = p, a, b
        self.m.write(3)
        if a is None:
            self.first[p] = x
        else:
            self.next[a] = x
        if b is not None:
            self.prev[b] = x
            self.m.write(1)
        self.m.write(1)

    def _unlink(self, x):
        self.m.probe(3)
        p, a, b = self.parent[x], self.prev[x], self.next[x]
        if a is None:
            self.first[p] = b
        else:
            self.next[a] = b
        if b is not None:
            self.prev[b] = a
            self.m.write(1)
        self.m.write(1)

    def insert_child(self, p, i, l):
        a, b = self._walk(p, i)
        x = self._new(p, l)
        self._link(x, p, a, b)
        return x

    def is_anc_or_self(self, n, x):
        while x is not None:
            if x == n:
                return True
            self.m.probe(1)
            x = self.parent[x]
        return False

    def move(self, n, p2, i):
        if n == self.root or self.is_anc_or_self(n, p2):
            return False
        self._unlink(n)
        a, b = self._walk(p2, i)
        self._link(n, p2, a, b)
        return True

    def space(self):
        return 5 * self.n


class RefTreeArray:
    """Parent pointer + per-node child array (dynamic array, doubling)."""

    def __init__(self, m):
        self.m = m
        self.parent, self.children, self.label = {}, {}, {}
        self.n = 0
        self.cap = {}
        self.root = self._new(None, "root")

    def _new(self, p, l):
        self.n += 1
        x = self.n
        self.parent[x], self.label[x], self.children[x], self.cap[x] = p, l, [], 0
        self.m.write(4)
        return x

    def _ins(self, p, i, x):
        ch = self.children[p]
        i = min(i, len(ch))
        if len(ch) == self.cap[p]:
            self.m.probe(len(ch))
            self.m.write(len(ch) + 1)
            self.cap[p] = max(1, 2 * self.cap[p])
        shift = len(ch) - i
        self.m.probe(shift)
        self.m.write(shift + 2)  # shifted cells, new cell, length
        ch.insert(i, x)

    def insert_child(self, p, i, l):
        x = self._new(p, l)
        self._ins(p, i, x)
        return x

    def move(self, n, p2, i):
        x = p2
        while x is not None:
            if x == n:
                return False
            self.m.probe(1)
            x = self.parent[x]
        op = self.parent[n]
        ch = self.children[op]
        j = ch.index(n)
        self.m.probe(j + 1)
        shift = len(ch) - j - 1
        self.m.probe(shift)
        self.m.write(shift + 1)
        ch.pop(j)
        self.parent[n] = p2
        self.m.write(1)
        self._ins(p2, i, n)
        return True

    def space(self):
        return 4 * self.n + sum(self.cap.values())


class RefTreeOST:
    """Per-node children kept in an implicit treap (order-statistic tree):
    positional insert in O(log deg). Positional workload only."""

    def __init__(self, m, rng):
        self.m = m
        self.t = Treap(m, rng)
        self.kids = {}
        self.parent, self.label = {}, {}
        self.n = 0
        self.root = self._new(None, "root")

    def _new(self, p, l):
        self.n += 1
        x = self.n
        self.parent[x], self.label[x], self.kids[x] = p, l, None
        self.m.write(3)
        return x

    def insert_child(self, p, i, l):
        x = self._new(p, l)
        nd = self.t.node(x)
        self.m.probe(1)
        L, R = self.t.split(self.kids[p], i)
        self.kids[p] = self.t.merge(self.t.merge(L, nd), R)
        self.m.write(1)
        return x

    def space(self):
        return 3 * self.n + 6 * (self.n - 1)


class RefTreeETT(RefTreeLinked):
    """Linked tree + Euler tour (open/close tokens) in a treap.
    Ancestor test and subtree relink in O(log n) expected; sibling walk O(i)."""

    def __init__(self, m, rng):
        self.tr = Treap(m, rng)
        self.op, self.cl = {}, {}
        self.troot = None
        super().__init__(m)
        r = self.root
        self.op[r], self.cl[r] = self.tr.node(("o", r)), self.tr.node(("c", r))
        self.troot = self.tr.merge(self.op[r], self.cl[r])

    def _tour_pos(self, p, a):
        """Tour index after which a child placed after sibling a (or first) goes."""
        if a is None:
            return self.tr.index(self.op[p]) + 1
        return self.tr.index(self.cl[a]) + 1

    def insert_child(self, p, i, l):
        a, b = self._walk(p, i)
        x = self._new(p, l)
        self._link(x, p, a, b)
        self.op[x], self.cl[x] = self.tr.node(("o", x)), self.tr.node(("c", x))
        seg = self.tr.merge(self.op[x], self.cl[x])
        k = self._tour_pos(p, a)
        L, R = self.tr.split(self.troot, k)
        self.troot = self.tr.merge(self.tr.merge(L, seg), R)
        return x

    def move(self, n, p2, i):
        if n == self.root:
            return False
        i_n, j_n = self.tr.index(self.op[n]), self.tr.index(self.cl[n])
        k = self.tr.index(self.op[p2])
        if i_n <= k <= j_n:
            return False
        A, rest = self.tr.split(self.troot, i_n)
        seg, B = self.tr.split(rest, j_n - i_n + 1)
        self.troot = self.tr.merge(A, B)
        self._unlink(n)
        a, b = self._walk(p2, i)
        self._link(n, p2, a, b)
        k = self._tour_pos(p2, a)
        L, R = self.tr.split(self.troot, k)
        self.troot = self.tr.merge(self.tr.merge(L, seg), R)
        return True

    def space(self):
        return 5 * self.n + 12 * self.n


# ---------------------------------------------------------------- graphs
def pk_reorder(u, v, succ, pred, rank, probe):
    """Pearce-Kelly dynamic topological order step for new edge u->v.
    Returns (ok, {node: new_rank}). succ/pred/rank are metered callbacks."""
    if u == v:
        return False, {}
    ru, rv = rank(u), rank(v)
    if ru < rv:
        return True, {}
    F, stack, seen = [], [v], {v}
    while stack:
        x = stack.pop()
        F.append(x)
        for y in succ(x):
            if y == u:
                return False, {}
            if y not in seen and rank(y) <= ru:
                seen.add(y)
                stack.append(y)
    B, stack, seenb = [], [u], {u}
    while stack:
        x = stack.pop()
        B.append(x)
        for y in pred(x):
            if y not in seenb and rank(y) >= rv:
                seenb.add(y)
                stack.append(y)
    rk = {x: rank(x) for x in F + B}
    F.sort(key=rk.get)
    B.sort(key=rk.get)
    pool = sorted(rk.values())
    order = B + F
    new = {x: pool[i] for i, x in enumerate(order) if pool[i] != rk[x]}
    return True, new


class RefGraph:
    """Doubly linked adjacency lists; DAG check by DFS or Pearce-Kelly order."""

    def __init__(self, m, dag=None):
        self.m = m
        self.out, self.inn = {}, {}
        self.src, self.tgt = {}, {}
        self.dag = dag
        self.ord = {}
        self.nv = self.ne = 0
        self.next_rank = 0

    def add_node(self):
        self.nv += 1
        x = self.nv
        self.out[x], self.inn[x] = [], []
        self.m.write(3)
        if self.dag == "pk":
            self.next_rank += 1
            self.ord[x] = self.next_rank
            self.m.write(1)
        return x

    def _succ(self, x):
        self.m.probe(1)
        r = [self.tgt[e] for e in self.out[x]]
        self.m.probe(len(r))
        return r

    def _pred(self, x):
        self.m.probe(1)
        r = [self.src[e] for e in self.inn[x]]
        self.m.probe(len(r))
        return r

    def _rank(self, x):
        self.m.probe(1)
        return self.ord[x]

    def add_edge(self, u, v):
        self.m.probe(2)
        if self.dag == "dfs":
            seen, st = {v}, [v]
            while st:
                x = st.pop()
                if x == u:
                    return False
                for y in self._succ(x):
                    if y not in seen:
                        seen.add(y)
                        st.append(y)
        elif self.dag == "pk":
            ok, new = pk_reorder(u, v, self._succ, self._pred, self._rank, self.m.probe)
            if not ok:
                return False
            for x, r in new.items():
                self.ord[x] = r
            self.m.write(len(new))
        self.ne += 1
        e = self.ne
        self.src[e], self.tgt[e] = u, v
        self.out[u].append(e)
        self.inn[v].append(e)
        self.m.write(11)  # 7-field edge record + 2 heads + 2 back-pointers
        return True

    def remove_node(self, x):
        es = list(self.out[x]) + list(self.inn[x])
        self.m.probe(2 + len(es))
        for e in es:
            u, v = self.src.pop(e), self.tgt.pop(e)
            if e in self.out[u]:
                self.out[u].remove(e)
            if e in self.inn[v]:
                self.inn[v].remove(e)
            self.m.write(5)
        del self.out[x], self.inn[x]
        self.m.write(1)

    def reachable(self, a, b):
        seen, st = {a}, [a]
        while st:
            x = st.pop()
            if x == b:
                return True
            for y in self._succ(x):
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return False

    def space(self):
        return 3 * len(self.out) + 7 * len(self.src) + (len(self.ord) if self.dag == "pk" else 0)
