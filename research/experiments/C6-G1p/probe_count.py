"""C6-G1': probe_B (C-6.7 Delta-K8 / Fix 108) of the presented V3-C5 `get` and `iterator` queries.

Not a proof. A direct Python transcription of the E5 recursion rows that the V3-C5 queries use
(frozen C-4.12 FS-12.7 rows (A1), (A2), (A3), (C), (D), (N), (E); frozen C-5.6 Delta10 row (LET-Sigma)),
with C-6.7 Delta-K8's replacements:
  * every constant summand, tc, cmp, cells and index charge is 0;
  * a row (A1) probe of a device head R in B charges max(1, |M|) per probe (mode "max1");
    mode "sumM" charges |M| (C-6 draft-1 row, for the U-14 sensitivity check);
  * a probe of any other relation charges 0;
  * every other row keeps its enumeration structure (Enum, gen) and charges its subformulas.
Satisfaction is FS-4.3 over the local domain D (C-4.12 R-DOM): values of the referenced heads,
constants of the query (Num literals excluded: none here), and the mentioned arguments.

The formulas are transcribed from formal/lean/Quintessence/Validation/V3/C5/Run.lean
(heads 20 = E(k, s, kind, v), 21 = RT(lo, hi, s)). The script first checks that its satisfaction
evaluator reproduces the answers that RunGet.lean / Run.lean kernel-check (sanity check of the transcription).

Usage:  python -I probe_count.py
"""
import itertools

# ---------------------------------------------------------------- syntax
# terms: ('var', i) | ('const', v) | ('arg', i);  values: ('s', str) | ('i', int)
def V(i): return ('var', i)
def C(v): return ('const', v)
def A(i): return ('arg', i)
def S(x): return ('s', x)
def I(x): return ('i', x)

SORT = {0: 'i', 1: 'i', 2: 'i', 3: 'i', 10: 'i', 11: 'i', 20: 's', 21: 'i', 22: 's', 23: 's',
        24: 'i', 25: 'i', 26: 'i', 27: 's', 28: 'i', 30: 's'}

def rel(R, ts): return ('rel', R, ts)
def eq(a, b): return ('eq', a, b)
def lt(a, b): return ('lt', a, b)
def conj(a, b): return ('conj', a, b)
def disj(a, b): return ('disj', a, b)
def neg(a): return ('neg', a)
def ex(x, a): return ('ex', x, a)
def letsum(y, xs, u, phi, psi): return ('letsum', y, xs, u, phi, psi)
def le(a, b): return disj(lt(a, b), eq(a, b))

PUT, DEL, MRG = S('put'), S('del'), S('mrg')

def base(k, p, t):
    return conj(le(t, p),
                disj(ex(20, ex(21, conj(rel(20, [k, t, V(20), V(21)]),
                                        disj(eq(V(20), C(PUT)), eq(V(20), C(DEL)))))),
                     ex(22, ex(23, conj(rel(21, [V(22), V(23), t]),
                                        conj(le(V(22), k), lt(k, V(23))))))))

def newest(k, p):
    return conj(disj(base(k, p, V(0)), conj(eq(V(0), C(I(0))), neg(ex(24, base(k, p, V(24)))))),
                neg(ex(24, conj(base(k, p, V(24)), lt(V(0), V(24))))))

def above(k, p):
    return conj(rel(20, [k, V(2), C(MRG), V(3)]), conj(lt(V(0), V(2)), le(V(2), p)))

def valbody(k, p):
    return letsum(10, [2, 3], V(3), above(k, p),
            letsum(11, [2, 3], C(I(1)), above(k, p),
              conj(newest(k, p),
                   disj(rel(20, [k, V(0), C(PUT), V(1)]),
                        conj(neg(ex(25, rel(20, [k, V(0), C(PUT), V(25)]))),
                             conj(eq(V(1), C(I(0))), lt(C(I(0)), V(11))))))))

GET_OUT = [0, 1]
GET_Q = valbody(A(0), A(1))
ITER_OUT = [30, 0, 1]
ITER_Q = conj(conj(le(A(0), V(30)), lt(V(30), A(1))),
              conj(ex(26, ex(27, ex(28, rel(20, [V(30), V(26), V(27), V(28)])))),
                   valbody(V(30), A(2))))

# ---------------------------------------------------------------- semantics
def tvars(t): return [t[1]] if t[0] == 'var' else []

def fv(f):
    tag = f[0]
    if tag == 'rel': return set(v for t in f[2] for v in tvars(t))
    if tag in ('eq', 'lt'): return set(tvars(f[1]) + tvars(f[2]))
    if tag == 'neg': return fv(f[1])
    if tag in ('conj', 'disj'): return fv(f[1]) | fv(f[2])
    if tag == 'ex': return fv(f[2]) - {f[1]}
    if tag == 'letsum':
        _, y, xs, u, phi, psi = f
        return ((fv(phi) | set(tvars(u))) - set(xs)) | (fv(psi) - {y})
    raise ValueError(tag)

class Ctx:
    def __init__(self, st, args, consts, B):
        self.st, self.args, self.B = st, args, B
        vals = set()
        for R in (20, 21):
            for tup in st.get(R, []):
                vals.update(tup)
        vals.update(consts)
        vals.update(args)
        self.D = {'s': sorted(v for v in vals if v[0] == 's'), 'i': sorted(v for v in vals if v[0] == 'i')}
        self.mode = 'max1'

    def val(self, t, b):
        if t[0] == 'var': return b.get(t[1])
        if t[0] == 'const': return t[1]
        return self.args[t[1]]

    def sat(self, f, b):
        tag = f[0]
        if tag == 'rel':
            vs = tuple(self.val(t, b) for t in f[2])
            return None not in vs and vs in self.st.get(f[1], set())
        if tag == 'eq':
            x, y = self.val(f[1], b), self.val(f[2], b)
            return x is not None and x == y
        if tag == 'lt':
            x, y = self.val(f[1], b), self.val(f[2], b)
            return x is not None and y is not None and x[0] == y[0] and x[1] < y[1]
        if tag == 'neg': return not self.sat(f[1], b)
        if tag == 'conj': return self.sat(f[1], b) and self.sat(f[2], b)
        if tag == 'disj': return self.sat(f[1], b) or self.sat(f[2], b)
        if tag == 'ex':
            x = f[1]
            return any(self.sat(f[2], {**b, x: d}) for d in self.D[SORT[x]])
        if tag == 'letsum':
            _, y, xs, u, phi, psi = f
            return self.sat(psi, {**b, y: self.sumval(xs, u, phi, b)})
        raise ValueError(tag)

    def sumval(self, xs, u, phi, b):
        b0 = {k: v for k, v in b.items() if k not in xs}
        tot = 0
        for ext in self.exts(xs, b0):
            bb = {**b0, **ext}
            if self.sat(phi, bb):
                uv = self.val(u, bb)
                tot += uv[1] if uv is not None else 0
        return I(tot)

    def exts(self, U, b):
        U = sorted(U)
        for combo in itertools.product(*[self.D[SORT[x]] for x in U]):
            yield dict(zip(U, combo))

    def unb(self, f, b): return {x for x in fv(f) if x not in b}

    def gen(self, f, b):
        for ext in self.exts(self.unb(f, b), b):
            bb = {**b, **ext}
            if self.sat(f, bb):
                yield bb

    # probe_B(f, b), C-6.7 Delta-K8 over E5's rows
    def P(self, f, b):
        tag = f[0]
        if tag == 'rel':
            R, ts = f[1], f[2]
            # all positions here are bare variables or constants/args, so V0 = {} and there is one probe
            if R not in self.B: return 0
            ground = [(i, self.val(t, b)) for i, t in enumerate(ts)
                      if t[0] != 'var' or t[1] in b]
            M = [r for r in self.st.get(R, set()) if all(r[i] == v for i, v in ground)]
            return max(1, len(M)) if self.mode == 'max1' else len(M)
        if tag in ('eq', 'lt'): return 0
        if tag == 'conj':
            return self.P(f[1], b) + sum(self.P(f[2], bb) for bb in self.gen(f[1], b))
        if tag == 'disj':
            if self.unb(f[1], b) == self.unb(f[2], b):
                return self.P(f[1], b) + self.P(f[2], b)
            return sum(self.P(f[1], {**b, **a}) + self.P(f[2], {**b, **a})
                       for a in self.exts(self.unb(f, b), b))
        if tag == 'neg':
            return sum(self.P(f[1], {**b, **a}) for a in self.exts(self.unb(f[1], b), b))
        if tag == 'ex':
            return self.P(f[2], {k: v for k, v in b.items() if k != f[1]})
        if tag == 'letsum':
            _, y, xs, u, phi, psi = f
            b0 = {k: v for k, v in b.items() if k not in xs}
            U = ((fv(phi) | set(tvars(u))) - set(xs)) - set(b0)
            tot = 0
            for a in self.exts(U, b0):
                ba = {**b0, **a}
                tot += self.P(phi, ba) + self.P(psi, {**ba, y: self.sumval(xs, u, phi, ba)})
            return tot
        raise ValueError(tag)

    def answers(self, q, out, retterms):
        res = set()
        for bb in self.gen(q, {}):
            # let values for output: recompute v + m from the bindings (m = var 10 is let-bound inside)
            res.add(tuple(bb[o] for o in out))
        return res

CONSTS = [PUT, DEL, MRG, I(0), I(1)]

def run_get(st, k, p, B=(20, 21), mode='max1'):
    c = Ctx(st, [S(k), I(p)], CONSTS, set(B)); c.mode = mode
    return c, c.P(GET_Q, {})

def get_answer(st, k, p):
    """Value of get by the query's own semantics: output v + m over gen of the let body."""
    c = Ctx(st, [S(k), I(p)], CONSTS, {20, 21})
    out = set()
    # m (var 10) is let-bound: compute per binding of sb
    phi = above(A(0), A(1))
    for sb in c.D['i']:
        b = {0: sb}
        m = c.sumval([2, 3], V(3), phi, b)
        n = c.sumval([2, 3], C(I(1)), phi, b)
        body = GET_Q[5][5]  # conj(newest, ...)
        for v in c.D['i']:
            if c.sat(body, {0: sb, 1: v, 10: m, 11: n}):
                out.add(v[1] + m[1])
    return out

def run_iter(st, lo, hi, p, B=(20, 21), mode='max1'):
    c = Ctx(st, [S(lo), S(hi), I(p)], CONSTS, set(B)); c.mode = mode
    return c, c.P(ITER_Q, {})

# ---------------------------------------------------------------- instances (RunGet.lean)
def E(k, s, kind, v): return (S(k), I(s), kind, I(v))
def RT(lo, hi, s): return (S(lo), S(hi), I(s))
e1, e2, e4, e5, e6 = E('a', 1, PUT, 1), E('a', 2, MRG, 2), E('b', 4, PUT, 5), E('a', 5, MRG, 3), E('a', 6, PUT, 100)
rt3 = RT('a', 'c', 3)
def mk(es, rts): return {20: set(es), 21: set(rts)}
st2, st3, st4 = mk([e1, e2], []), mk([e1, e2], [rt3]), mk([e1, e2, e4], [rt3])
st5, st6, st8 = mk([e1, e2, e4, e5], [rt3]), mk([e1, e2, e4, e5, e6], [rt3]), mk([e4, e6], [])

def main():
    print("== sanity: answers equal RunGet.lean's kernel-checked ones ==")
    checks = [(st2, 'a', 2, {3}), (st3, 'a', 3, set()), (st4, 'b', 4, {5}), (st5, 'a', 5, {3}),
              (st6, 'a', 5, {3}), (st6, 'b', 5, {5}), (st6, 'a', 6, {100}), (st8, 'a', 6, {100}), (st8, 'b', 6, {5})]
    for st, k, p, want in checks:
        got = get_answer(st, k, p)
        print(f"get({k}) at p={p}: {sorted(got)} expected {sorted(want)} {'OK' if got == want else 'MISMATCH'}")

    print("\n== probe_B of get on the example states (B = {E, RT}) ==")
    for name, st, k, p in [('st2', st2, 'a', 2), ('st5', st5, 'a', 5), ('st6', st6, 'a', 6), ('st8', st8, 'b', 6)]:
        c, pm = run_get(st, k, p)
        _, ps = run_get(st, k, p, mode='sumM')
        print(f"{name}: get({k}) p={p}: |D_Int|={len(c.D['i'])} |E|={len(st[20])} |RT|={len(st[21])}  probe_B(max1)={pm}  probe_B(sumM)={ps}")

    print("\n== family F1: n distinct keys k0..k{n-1}, one Put each, no RT, all in one bottom run ==")
    print("   (#L0 + L fixed; the bound is c*(#L0+L), a constant per instance)")
    for n in (2, 4, 8, 16, 32):
        es = [E(f"k{i:03d}", i + 1, PUT, 7) for i in range(n)]
        st = mk(es, [])
        c, pm = run_get(st, 'k000', n)
        _, ps = run_get(st, 'k000', n, mode='sumM')
        print(f"n={n:3d}: |D_Int|={len(c.D['i']):3d}  get(k000): probe_B(max1)={pm:5d}  probe_B(sumM)={ps:5d}")

    print("\n== family F3: as F1, plus one Merge operand of k000 (seq n+1); no RT ==")
    for n in (2, 4, 8, 16, 32):
        es = [E(f"k{i:03d}", i + 1, PUT, 7) for i in range(n)] + [E('k000', n + 1, MRG, 1)]
        st = mk(es, [])
        c, pm = run_get(st, 'k000', n + 1)
        _, ps = run_get(st, 'k000', n + 1, mode='sumM')
        ans = get_answer(st, 'k000', n + 1)
        print(f"n={n:3d}: |D_Int|={len(c.D['i']):3d}  get(k000)={sorted(ans)}: probe_B(max1)={pm:5d}  probe_B(sumM)={ps:5d}")

    print("\n== family F2: as F1 plus r range tombstones over keys not containing k000 ==")
    n = 8
    for r in (0, 2, 4, 8):
        es = [E(f"k{i:03d}", i + 1, PUT, 7) for i in range(n)]
        rts = [RT(f"z{j:02d}", f"z{j:02d}x", n + 1 + j) for j in range(r)]
        st = mk(es, rts)
        c, pm = run_get(st, 'k000', n + r)
        print(f"n={n} r={r}: |D_Int|={len(c.D['i']):3d}  get(k000): probe_B(max1)={pm:5d}")

    print("\n== iterator on family F1, range [k000, k001) (output = 1 pair) ==")
    for n in (2, 4, 8, 16):
        es = [E(f"k{i:03d}", i + 1, PUT, 7) for i in range(n)]
        st = mk(es, [])
        c, pm = run_iter(st, 'k000', 'k001', n)
        print(f"n={n:3d}: |D_Int|={len(c.D['i']):3d}  iter: probe_B(max1)={pm:5d}")

if __name__ == '__main__':
    main()
