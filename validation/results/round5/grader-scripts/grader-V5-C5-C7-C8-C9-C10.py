"""Round-5 grader C: independent bounded checks for V5-C5, C7, C8, C9, C10.
Written by the grader; shares no code with the builder's check script."""
import itertools, random
from collections import deque

def lg(n):
    return 0 if n <= 1 else (n - 1).bit_length()

# ---------------- C5 ----------------
def c5():
    # (1) C3 counterexample: or(a, b), a = {0} (key 0, array), b = one full run container at key 1.
    for h in range(4, 13):
        P = 1 << h; T = P // 16
        b_vals = set(range(P))            # key 1 holds every low part; run form [(0, P-1)], r = 1
        res = b_vals                      # unmatched key 1 in the result of or
        kind = 'A' if len(res) <= T else 'B'
        assert kind == 'B'
        out_bytes = P // 8                # canonical bitmap must be produced
        # matched keys: none (a has key 0 only, b key 1 only); K1 + K2 = 2
        print(f"C5 C3 cex h={h}: matched keys 0, K1+K2=2, result container key 1 is bitmap of {out_bytes} bytes ({P} bits)")
    # (2) C1 run term: with one comparison of x against one constant (3-way), membership of an
    #     interval [s,e] with 0<s<e<U-1 cannot be decided; at most lg(r+1)=1 comparison allowed for r=1.
    U = 8; s, e = 2, 4
    ok_one = False
    for c in range(U):
        cls = {}
        good = True
        for x in range(U):
            out = (x > c) - (x < c)
            mem = s <= x <= e
            if cls.setdefault(out, mem) != mem: good = False
        ok_one |= good
    print("C5 C1 run r=1: one 3-way value comparison decides membership in [2,4] over 0..7:", ok_one)
    # two comparisons suffice
    ok_two = all(((x >= s) and (x <= e)) == (s <= x <= e) for x in range(U))
    print("C5 C1 run r=1: two comparisons suffice:", ok_two)

# ---------------- C7 ----------------
def c7(W=4, b=2, NK=12, DEPTH=4, seed=7):
    rnd = random.Random(seed)
    # random hash with at most b keys per full hash value
    while True:
        hv = {k: rnd.randrange(1 << W) for k in range(NK)}
        cnt = {}
        for v in hv.values(): cnt[v] = cnt.get(v, 0) + 1
        if max(cnt.values()) <= b: break
    def bit(k, j): return (hv[k] >> j) & 1
    # step-by-step reference over buckets {(l,pi): set}
    def ref_insert(st, k):
        d, B = st
        B = {kk: set(v) for kk, v in B.items()}
        def home(d):
            for (l, pi), ks in B.items():
                if hv[k] % (1 << l) == pi: return (l, pi)
        hb = home(d)
        if k in B[hb]: return (d, B), 0, 0
        s = 0
        while True:
            hb = home(d); l, pi = hb
            if len(B[hb]) < b:
                B[hb].add(k); return (d, B), s, None
            if l == d: d += 1
            ks = B.pop(hb); s += 1
            B[(l + 1, pi)] = {x for x in ks if not bit(x, l)}
            B[(l + 1, pi | (1 << l))] = {x for x in ks if bit(x, l)}
    def ref_delete(st, k):
        d, B = st
        B = {kk: set(v) for kk, v in B.items()}
        hb = next(kk for kk in B if hv[k] % (1 << kk[0]) == kk[1])
        if k not in B[hb]: return (d, B), 0, 1
        B[hb].discard(k); mu = 0; reads = 1
        while True:
            l, pi = hb
            if l == 0: break
            bud = (l, pi ^ (1 << (l - 1)))
            if bud not in B: break
            reads += 1
            if len(B[hb]) + len(B[bud]) > b: break
            ks = B.pop(hb) | B.pop(bud); hb = (l - 1, pi % (1 << (l - 1))); B[hb] = ks; mu += 1
        while d > 0 and all(l < d for (l, _) in B): d -= 1
        return (d, B), mu, reads
    # one-shot template formulas
    def shot_insert(st, k):
        d, B = st
        hb = next(kk for kk in B if hv[k] % (1 << kk[0]) == kk[1]); l, pi = hb
        if k in B[hb]: return st, 0, 0
        if len(B[hb]) < b:
            B2 = {kk: set(v) for kk, v in B.items()}; B2[hb].add(k); return (d, B2), 0, 1
        Kp = B[hb] | {k}
        js = [j for j in range(l, W) if any(bit(x, j) != bit(k, j) for x in Kp)]
        js_ = js[0]; s = js_ - l + 1
        assert s <= W - l
        B2 = {kk: set(v) for kk, v in B.items() if kk != hb}
        for t in range(l, js_):
            pt = (hv[k] % (1 << t)) + (1 - bit(k, t)) * (1 << t)
            B2[(t + 1, pt)] = set()
        b0 = hv[k] % (1 << js_)
        B2[(js_ + 1, b0)] = {x for x in Kp if not bit(x, js_)}
        B2[(js_ + 1, b0 + (1 << js_))] = {x for x in Kp if bit(x, js_)}
        writes = (s - 1) + 2
        return (max(d, js_ + 1), B2), s, writes
    def frz(st):
        d, B = st
        return (d, tuple(sorted((kk, tuple(sorted(v))) for kk, v in B.items())))
    start = (0, {(0, 0): set()})
    seen = {frz(start)}; fr = [start]; trans = 0
    for _ in range(DEPTH):
        nxt = []
        for st in fr:
            for k in range(NK):
                r, s, _ = ref_insert(st, k)
                o, s2, wr = shot_insert(st, k)
                assert frz(r) == frz(o), (st, k)
                if s2: assert wr <= 2 * s2 + 1
                r2, mu, reads = ref_delete(st, k)
                assert reads <= 2 + mu
                trans += 2
                for x in (r, r2):
                    if frz(x) not in seen: seen.add(frz(x)); nxt.append(x)
        fr = nxt
    print(f"C7: W={W} b={b} keys={NK} depth={DEPTH}: {trans} transitions, {len(seen)} states; one-shot insert = step-by-step; writes<=2s+1; delete reads<=2+mu")

# ---------------- C8 ----------------
def c8(trials=4000, seed=8):
    rnd = random.Random(seed)
    worst = {}
    for _ in range(trials):
        sigma = rnd.randint(2, 70); n = rnd.randint(1, 40)
        S = [rnd.randrange(sigma) for _ in range(n)]
        # build: node (lo,hi) -> bits
        nodes = {}
        def build(lo, hi, seq):
            if hi - lo == 1: nodes[(lo, hi)] = None; return
            mid = (lo + hi) // 2
            bits = [1 if c >= mid else 0 for c in seq]
            nodes[(lo, hi)] = bits
            build(lo, mid, [c for c in seq if c < mid]); build(mid, hi, [c for c in seq if c >= mid])
        build(0, sigma, S)
        def rk(v, k): return sum(nodes[v][:k])
        D = lg(sigma)
        for _q in range(20):
            i = rnd.randint(0, n); j = rnd.randint(0, n); x = rnd.randrange(sigma); y = rnd.randrange(sigma)
            if i >= j or x > y: continue
            probes = 0; total = 0
            st = deque([((0, sigma), i, j)])
            while st:
                (lo, hi), a, bb = st.popleft()
                if hi <= x or y < lo or a >= bb: continue
                if x <= lo and hi - 1 <= y: total += bb - a; continue
                # partial internal node: 2 rank probes
                probes += 2
                mid = (lo + hi) // 2; ra, rb = rk((lo, hi), a), rk((lo, hi), bb)
                st.append(((lo, mid), a - ra, bb - rb)); st.append(((mid, hi), ra, rb))
            assert total == sum(1 for p in range(i, j) if x <= S[p] <= y)
            assert probes <= 4 * D, (sigma, probes, D)
            worst[sigma] = max(worst.get(sigma, 0), probes)
    print("C8: range_count rank probes <= 4*lg(sigma) for sigma in 2..70, n<=40 (random):", "max ratio", max(v / (4 * lg(s)) for s, v in worst.items()))

# ---------------- C9 ----------------
def c9(NS=(1, 2, 3, 4), DEPTH=5):
    total = 0
    for n in NS:
        def mk():
            nodes = {}; rc = {}; nid = [0]
            def new(lo, hi):
                x = nid[0]; nid[0] += 1
                if hi - lo == 1: nodes[x] = ('L', 0)
                else:
                    m = (lo + hi) // 2; l = new(lo, m); r = new(m, hi); nodes[x] = ('I', lo, hi, m, l, r)
                    rc[l] = rc.get(l, 0) + 1; rc[r] = rc.get(r, 0) + 1
                rc.setdefault(x, 0); return x
            root = new(0, n); rc[root] += 1
            return {'nodes': nodes, 'rc': rc, 'nid': nid[0], 'ver': {0: root}, 'nv': 1}
        def clone(st):
            return {'nodes': dict(st['nodes']), 'rc': dict(st['rc']), 'nid': st['nid'], 'ver': dict(st['ver']), 'nv': st['nv']}
        def setop(st, v, i, val):
            st = clone(st); x = st['ver'][v]; lo, hi = 0, n
            path = []
            while True:
                path.append(x)
                nd = st['nodes'][x]
                if nd[0] == 'L': break
                _, lo, hi, m, l, r = nd
                x = l if i < m else r
            # copy bottom-up
            new = None
            for x in reversed(path):
                nd = st['nodes'][x]; y = st['nid']; st['nid'] += 1
                if nd[0] == 'L': st['nodes'][y] = ('L', val)
                else:
                    _, lo, hi, m, l, r = nd
                    if i < m: st['nodes'][y] = ('I', lo, hi, m, new, r); st['rc'][r] += 1
                    else: st['nodes'][y] = ('I', lo, hi, m, l, new); st['rc'][l] += 1
                st['rc'][y] = 1 if new is None or True else 0
                if new is not None: pass
                new = y
            # fix rc of newly made nodes: each new child has rc 1 from its new parent; root rc 1 from version
            vid = st['nv']; st['nv'] += 1; st['ver'][vid] = new
            return st, vid, len(path)
        def reach(st):
            seen = set(); stack = list(st['ver'].values())
            while stack:
                x = stack.pop()
                if x in seen: continue
                seen.add(x); nd = st['nodes'][x]
                if nd[0] == 'I': stack += [nd[4], nd[5]]
            return seen
        def release(st, v):
            st = clone(st); rho = st['ver'].pop(v)
            # template rule: Fr = rho (rc 1) plus TC over kids with rc 1
            fr = set()
            if st['rc'][rho] == 1:
                stack = [rho]
                while stack:
                    x = stack.pop(); fr.add(x); nd = st['nodes'][x]
                    if nd[0] == 'I':
                        for y in (nd[4], nd[5]):
                            if st['rc'][y] == 1: stack.append(y)
            for x in fr:
                nd = st['nodes'][x]
                if nd[0] == 'I':
                    for y in (nd[4], nd[5]):
                        if y not in fr: st['rc'][y] -= 1
            for x in fr: del st['nodes'][x]; del st['rc'][x]
            return st, fr
        def check_rc(st):
            cnt = {x: 0 for x in st['nodes']}
            for x, nd in st['nodes'].items():
                if nd[0] == 'I': cnt[nd[4]] += 1; cnt[nd[5]] += 1
            for r in st['ver'].values(): cnt[r] += 1
            assert cnt == st['rc'], 'RC invariant'
        def arr(st, v):
            out = []
            def go(x):
                nd = st['nodes'][x]
                if nd[0] == 'L': out.append(nd[1])
                else: go(nd[4]); go(nd[5])
            go(st['ver'][v]); return tuple(out)
        st0 = mk(); hist = {0: tuple([0] * n)}
        fr = [(st0, hist)]
        for _ in range(DEPTH):
            nxt = []
            for st, hs in fr:
                for v in list(st['ver']):
                    for i in range(n):
                        for val in (0, 1):
                            before = reach(st)
                            s2, vid, plen = setop(st, v, i, val)
                            assert plen == lg(n) + 1 or plen <= lg(n) + 1
                            assert len(reach(s2) - before) == plen      # G3
                            h2 = dict(hs); a = list(hs[v]); a[i] = val; h2[vid] = tuple(a)
                            check_rc(s2)
                            for w in s2['ver']: assert arr(s2, w) == h2[w]   # G1
                            nxt.append((s2, h2)); total += 1
                    s3, freed = release(st, v)
                    gc = set(st['nodes']) - reach(s3)
                    assert freed == gc, 'G4 freed set'
                    assert set(s3['nodes']) == reach(s3)
                    check_rc(s3)
                    h3 = dict(hs); del h3[v]
                    for w in s3['ver']: assert arr(s3, w) == h3[w]
                    if s3['ver']: nxt.append((s3, h3))
                    total += 1
            # cap frontier growth
            fr = nxt if len(nxt) < 3000 else random.Random(9).sample(nxt, 3000)
    print(f"C9: n in {NS}, depth {DEPTH} (frontier capped at 3000): {total} transitions; Rc-path release = reachability GC; RC invariant; G1, G3")

# ---------------- C10 ----------------
def c10(NMAX=300):
    worst = 0; first_strict_miss = None
    for n in range(1, NMAX + 1):
        rng = {}
        def mk(p, lo, hi):
            rng[p] = (lo, hi)
            if hi - lo > 1:
                m = (lo + hi) // 2; mk(2 * p, lo, m); mk(2 * p + 1, m, hi)
        mk(1, 0, n)
        B = 4 * lg(n) + 1
        assert max(rng) <= 2 ** (lg(n) + 1) - 1          # C2 heap positions
        assert len(rng) == 2 * n - 1
        for i in range(n):
            for j in range(i + 1, n + 1):
                V = []
                def go(p):
                    V.append(p); lo, hi = rng[p]
                    if hi <= i or j <= lo or (i <= lo and hi <= j): return
                    go(2 * p); go(2 * p + 1)
                go(1)
                assert len(V) <= B, (n, i, j, len(V))
                worst = max(worst, len(V) - B)
                # strict-reading count of node-content reads in the presented add:
                # guards w_scope, w_match read each WIT tuple once (2|V|), w_complete 0,
                # A(p) enumerates WIT for each p in V (|V|^2), delta reads WIT twice (2|V|)
                strict = 2 * len(V) + len(V) ** 2 + 2 * len(V)
                if strict > B and first_strict_miss is None:
                    first_strict_miss = (n, i, j, len(V), strict, B)
    print(f"C10: n=1..{NMAX}, every range: |V(i,j)| <= 4*lg n + 1 (max slack {worst}); 2n-1 nodes, heap index < 2^(lg n+1)")
    print("C10: first case where witness-content reads of the presented add exceed 4*lg n+1:", first_strict_miss)


# ---------------- witness caps (C-4.12 FS-7 step 3; Fix 2-4) ----------------
def cells64(z):
    return 1 + (abs(z).bit_length() // 64)
def cap_checks():
    # V5-C9 new(n): witness WIT_1(lo,hi,mid), 2n-1 tuples; cap beta=(0,c,0): c*||args||, ||args|| = cells64((n)) = 1 + cells64(n)
    for c in (8, 64, 1024):
        first = None
        for n in range(1, 10**6):
            w = 0
            # ranges of the tree over [0,n): 2n-1 tuples (lo,hi,mid)
            w = (2 * n - 1) * 1 + (2 * n - 1) * 3      # tuple: 1 + three 1-cell Ints (n < 2^64)
            if w > c * (1 + cells64(n)):
                first = n; break
        print(f"C9 new(n), cap (0,{c},0): first n with ||w|| > cap (tooLarge, A3(a) fails): n = {first}")
    # V5-C10 add: honest witness = pre-state Node tuples of V; cap beta=(c0,0,0), c0 = 4*(4*lg n+1)*c_cell
    for c_cell in (1, 4, 16):
        n = 1; c0 = 4 * (4 * lg(n) + 1) * c_cell
        X = 1 << (64 * 4 * c_cell)            # one add with this x
        s = m = z = X                          # leaf root after add(0,1,X): sum, min, lazy (covered node)
        w = 1 + cells64(1) + cells64(s) + cells64(m) + cells64(z)
        print(f"C10 n=1, c_cell={c_cell}: c0={c0}; after add(0,1,2^{64*4*c_cell}) next add's honest witness = {w} cells -> tooLarge: {w > c0}")

if __name__ == '__main__':
    c5(); c7(); c8(); c9(); c10(); cap_checks()
    print("GRADER-C CHECKS DONE")
