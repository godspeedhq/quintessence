"""Builder C, round 5: Python checks of the one-shot (single-formula) algorithms
used in the V5-C5, C7, C8, C9, C10 templates, against step-by-step references.
Builder's evidence only. Not Lean, not a P3 bounded check of the F7 machine."""
import itertools, random, sys
from collections import Counter

def lg(n):  # ceil(log2 n), lg 1 = 0
    return 0 if n <= 1 else (n - 1).bit_length()

# ---------------------------------------------------------------- C7 extendible hashing
def eh_check(W=3, b=2, KEYS=tuple(range(10)), NOPS=5):
    H = lambda k: (k * 5) % (1 << W)
    # reference (iterative, as challenge text / sealed model)
    def ref_insert(st, k):
        d, dirr, bk = st
        bid = dirr[H(k) & ((1 << d) - 1)]
        if k in bk[bid][2]: return st
        dirr = list(dirr); bk = dict(bk); nxt = max(bk) + 1
        while True:
            l, pat, keys = bk[bid]
            if len(keys) < b:
                bk[bid] = (l, pat, keys | {k}); break
            if l == d: dirr = dirr + dirr; d += 1
            k0 = frozenset(x for x in keys if not (H(x) >> l) & 1)
            k1 = frozenset(x for x in keys if (H(x) >> l) & 1)
            bk[bid] = (l + 1, pat, k0); bk[nxt] = (l + 1, pat | (1 << l), k1)
            for i in range(1 << d):
                if dirr[i] == bid and (i >> l) & 1: dirr[i] = nxt
            nxt += 1
            bid = dirr[H(k) & ((1 << d) - 1)]
        return (d, tuple(dirr), bk)
    def ref_delete(st, k):
        d, dirr, bk = st
        bid = dirr[H(k) & ((1 << d) - 1)]
        l, pat, keys = bk[bid]
        if k not in keys: return st
        dirr = list(dirr); bk = dict(bk); bk[bid] = (l, pat, keys - {k})
        while True:
            l, pat, keys = bk[bid]
            if l == 0: break
            bp = pat ^ (1 << (l - 1))
            bud = [x for x, (l2, p2, _) in bk.items() if x != bid and l2 == l and p2 == bp]
            if not bud or len(keys) + len(bk[bud[0]][2]) > b: break
            bud = bud[0]
            bk[bid] = (l - 1, pat & ((1 << (l - 1)) - 1), keys | bk[bud][2]); del bk[bud]
            dirr = [bid if x == bud else x for x in dirr]
        while d > 0 and all(l < d for l, _, _ in bk.values()):
            dirr = dirr[: 1 << (d - 1)]; d -= 1
        return (d, tuple(dirr), bk)
    # one-shot template semantics: state = (d, Ix = {(l,pat): keys})
    def shot_insert(S, k):
        d, ix = S
        hv = H(k)
        match = [(l, p) for (l, p) in ix if l <= d and (hv % (1 << l)) == p]
        assert len(match) == 1
        l0, p0 = match[0]; keys = ix[(l0, p0)]
        reads = 1  # the one guarded Bkt probe (witness check)
        if k in keys: return S, reads, 0, 0
        if len(keys) < b:
            ix = dict(ix); ix[(l0, p0)] = keys | {k}; return (d, ix), reads, 1, 0
        allk = keys | {k}
        j = next(j for j in range(l0, W) if len({(H(x) >> j) & 1 for x in allk}) == 2)
        s = j - l0 + 1
        assert s <= W - l0
        ix = dict(ix); del ix[(l0, p0)]
        for t in range(l0, j):  # empty sibling buckets at depth t+1
            side = (hv >> t) & 1
            ix[((t + 1), (hv % (1 << t)) | ((1 - side) << t))] = frozenset()
        base = hv % (1 << j)
        ix[(j + 1, base)] = frozenset(x for x in allk if not (H(x) >> j) & 1)
        ix[(j + 1, base | (1 << j))] = frozenset(x for x in allk if (H(x) >> j) & 1)
        writes = (j - l0) + 2  # s-1 empty + 2 final, one of which reuses the old id
        writes_ids = s + 1
        assert writes_ids <= 2 * s + 1
        return (max(d, j + 1), ix), reads, writes_ids, s
    def shot_delete(S, k):
        d, ix = S; hv = H(k)
        (l0, p0), = [(l, p) for (l, p) in ix if l <= d and (hv % (1 << l)) == p]
        keys = ix[(l0, p0)]
        if k not in keys: return S, 1, 0, 0
        cnt = len(keys) - 1; l, p = l0, p0; merged = [(l0, p0)]; reads = 1; mu = 0
        while l > 0:
            bp = (p ^ (1 << (l - 1)))
            if (l, bp) not in ix: break          # Ix (memory) says no buddy at depth l
            reads += 1                            # buddy read (witness-checked probe)
            if cnt + len(ix[(l, bp)]) > b: break
            cnt += len(ix[(l, bp)]); merged.append((l, bp)); l -= 1; p = p % (1 << l); mu += 1
        newkeys = frozenset().union(*[ix[m] for m in merged]) - {k}
        ix = dict(ix)
        for m in merged: del ix[m]
        ix[(l, p)] = newkeys
        dd = max(ll for (ll, _) in ix)
        assert mu <= l0 and reads <= 2 + mu
        writes = 1 + mu  # merged bucket rewritten + mu buddy tuples deleted
        return (dd, ix), reads, writes, mu
    def canon_ref(st):
        d, dirr, bk = st
        return d, frozenset((l, p, ks) for (l, p, ks) in bk.values())
    def canon_shot(S):
        d, ix = S
        return d, frozenset((l, p, ks) for (l, p), ks in ix.items())
    def ix_dir_ok(S):  # I1 via implicit directory: each i in [0,2^d) matched by exactly one bucket
        d, ix = S
        for i in range(1 << d):
            if len([1 for (l, p) in ix if l <= d and i % (1 << l) == p]) != 1: return False
        return True
    n = 0
    st0 = (0, (0,), {0: (0, 0, frozenset())}); S0 = (0, {(0, 0): frozenset()})
    frontier = [(st0, S0)]
    seen = set()
    for depth in range(NOPS):
        nxt = []
        for st, S in frontier:
            for k in KEYS:
                for op in ('i', 'd'):
                    if op == 'i': st2 = ref_insert(st, k); S2, *_ = shot_insert(S, k)
                    else: st2 = ref_delete(st, k); S2, *_ = shot_delete(S, k)
                    assert canon_ref(st2) == canon_shot(S2), (depth, k, op)
                    assert ix_dir_ok(S2)
                    key = canon_shot(S2)
                    n += 1
                    if key not in seen:
                        seen.add(key); nxt.append((st2, S2))
        frontier = nxt
    # example run
    S = S0
    for k in (0, 2, 4): S, r, w, s = shot_insert(S, k)
    assert s == 2 and canon_shot(S) == (2, frozenset({(2, 0, frozenset({0, 4})), (1, 1, frozenset()), (2, 2, frozenset({2}))}))
    S, r, w, mu = shot_delete(S, 2)
    assert mu == 2 and canon_shot(S) == (0, frozenset({(0, 0, frozenset({0, 4}))}))
    return f"C7: {n} transitions compared, {len(seen)} distinct states; example OK"

# ---------------------------------------------------------------- C10 lazy segment tree
class Seg:
    def __init__(s, n):
        s.n = n; s.sum = {}; s.mn = {}; s.lz = {}; s.rng = {}
        def build(p, lo, hi):
            s.sum[p] = 0; s.mn[p] = 0; s.lz[p] = 0; s.rng[p] = (lo, hi)
            if hi - lo > 1:
                m = (lo + hi) // 2; build(2 * p, lo, m); build(2 * p + 1, m, hi)
        build(1, 0, n)
    def kids(s, p): return (2 * p, 2 * p + 1) if s.rng[p][1] - s.rng[p][0] > 1 else ()
    def push(s, p):
        for c in s.kids(p):
            z = s.lz[p]; lo, hi = s.rng[c]
            s.lz[c] += z; s.sum[c] += z * (hi - lo); s.mn[c] += z
        s.lz[p] = 0
    def add(s, i, j, x, p=1, vis=None):
        vis.add(p); lo, hi = s.rng[p]
        if hi <= i or j <= lo: return
        if i <= lo and hi <= j:
            s.lz[p] += x; s.sum[p] += x * (hi - lo); s.mn[p] += x; return
        s.push(p); l, r = s.kids(p)
        s.add(i, j, x, l, vis); s.add(i, j, x, r, vis)
        s.sum[p] = s.sum[l] + s.sum[r]; s.mn[p] = min(s.mn[l], s.mn[r])

def calltree(T, i, j):
    """static call tree V(i,j) with classes (from Seg ranges and args only)"""
    V = {}
    def go(p):
        lo, hi = T.rng[p]
        if hi <= i or j <= lo: V[p] = 'disj'; return
        if i <= lo and hi <= j: V[p] = 'cov'; return
        V[p] = 'part'
        for c in T.kids(p): go(c)
    go(1); return V

def shot_add(T, i, j, x):
    """compute every visited node's post fields from the PRE fields of visited nodes only"""
    V = calltree(T, i, j)
    par = {c: p for p in V for c in T.kids(p) if c in V}
    def A(p):  # sum of lazies of strict ancestors (all partial)
        a = 0
        while p in par: p = par[p]; a += T.lz[p]
        return a
    post = {}
    def ov(p):
        lo, hi = T.rng[p]; return max(0, min(hi, j) - max(lo, i))
    for p, cls in V.items():
        lo, hi = T.rng[p]; L = hi - lo
        if cls == 'disj': post[p] = [T.sum[p] + A(p) * L, T.mn[p] + A(p), T.lz[p] + A(p)]
        elif cls == 'cov': post[p] = [T.sum[p] + (A(p) + x) * L, T.mn[p] + A(p) + x, T.lz[p] + A(p) + x]
        else: post[p] = [T.sum[p] + A(p) * L + x * ov(p), None, 0]
    def pmin(p):  # bottom-up min over the call tree (unrolled per level in the template)
        if V[p] != 'part': return post[p][1]
        return min(pmin(c) for c in T.kids(p))
    for p, cls in V.items():
        if cls == 'part': post[p][1] = pmin(p)
    return V, post

def shot_sum(T, i, j):
    V = calltree(T, i, j); reads = set(); tot = 0
    for p, cls in V.items():
        lo, hi = T.rng[p]
        if cls == 'cov': tot += T.sum[p]; reads.add(p)
        elif cls == 'part': tot += T.lz[p] * (min(hi, j) - max(lo, i)); reads.add(p)
    return tot, V, reads

def shot_min(T, i, j):
    V = calltree(T, i, j); reads = set()
    def M(p):
        if V[p] == 'cov': reads.add(p); return T.mn[p]
        if V[p] == 'disj': return None
        reads.add(p)
        ms = [m for m in (M(c) for c in T.kids(p)) if m is not None]
        return T.lz[p] + min(ms)
    return M(1), V, reads

def seg_check(NS=range(1, 10), OPS=6, TRIALS=300, seed=1):
    rnd = random.Random(seed); cnt = 0
    for n in NS:
        bound = 4 * lg(n) + 1
        for _ in range(TRIALS):
            T = Seg(n); a = [0] * n
            for _ in range(OPS):
                i = rnd.randrange(n); j = rnd.randrange(i + 1, n + 1); x = rnd.choice([-3, -1, 2, 5])
                V, post = shot_add(T, i, j, x)
                vis = set(); T.add(i, j, x, 1, vis)
                assert set(V) == vis and len(V) <= bound
                for p, (s_, m_, z_) in post.items():
                    assert (T.sum[p], T.mn[p], T.lz[p]) == (s_, m_, z_), (n, p)
                for q in range(i, j): a[q] += x
                for qi in range(n):
                    for qj in range(qi + 1, n + 1):
                        s_, V1, r1 = shot_sum(T, qi, qj); m_, V2, r2 = shot_min(T, qi, qj)
                        assert s_ == sum(a[qi:qj]) and m_ == min(a[qi:qj])
                        assert len(V1) <= bound and r1 <= set(V1) and r2 <= set(V2)
                        cnt += 1
    # example
    T = Seg(5); T.add(1, 4, 2, 1, set()); T.add(0, 2, -1, 1, set())
    assert shot_sum(T, 0, 5)[0] == 4 and shot_min(T, 1, 5)[0] == 0 and shot_sum(T, 2, 3)[0] == 2
    return f"C10: n=1..9, {TRIALS} random runs each, {cnt} query checks; post-state of add equal node-for-node; example OK"

# ---------------------------------------------------------------- C9 persistent array
def pa_check(NS=range(1, 7), TRIALS=400, OPS=8, seed=2):
    rnd = random.Random(seed); checks = 0
    for n in NS:
        for _ in range(TRIALS):
            nodes = {}; nid = [0]
            def mk(v): nid[0] += 1; nodes[nid[0]] = v; return nid[0]
            def build(lo, hi):
                if hi - lo == 1: return mk(('L', 0))
                m = (lo + hi) // 2; return mk(('I', build(lo, m), build(m, hi)))
            ver = {0: build(0, n)}; arr = {0: [0] * n}; nv = 1
            def rc():
                c = Counter(ver.values())
                for x, v in nodes.items():
                    if v[0] == 'I': c[v[1]] += 1; c[v[2]] += 1
                return c
            for _ in range(OPS):
                live = list(ver)
                if live and rnd.random() < 0.6:
                    v = rnd.choice(live); i = rnd.randrange(n); x = rnd.randrange(3)
                    before = set(nodes)
                    def st(x0, lo, hi):
                        if hi - lo == 1: return mk(('L', x))
                        m = (lo + hi) // 2; _, l, r = nodes[x0]
                        return mk(('I', st(l, lo, m), r)) if i < m else mk(('I', l, st(r, m, hi)))
                    ver[nv] = st(ver[v], 0, n); a = list(arr[v]); a[i] = x; arr[nv] = a; nv += 1
                    # depth(i)+1 allocations
                    d = 0; lo, hi = 0, n
                    while hi - lo > 1:
                        m = (lo + hi) // 2; d += 1
                        lo, hi = (lo, m) if i < m else (m, hi)
                    assert len(set(nodes) - before) == d + 1 and d <= lg(n)
                elif live:
                    v = rnd.choice(live); c = rc(); r0 = ver[v]
                    # template: freed = nodes reachable from root_v along a path where every node has rc==1
                    freed = set(); stack = [r0] if c[r0] == 1 else []
                    while stack:
                        x = stack.pop(); freed.add(x)
                        if nodes[x][0] == 'I':
                            for ch in nodes[x][1:]:
                                if c[ch] == 1: stack.append(ch)
                    del ver[v]; del arr[v]
                    # reference GC: reachable from remaining live versions
                    reach = set(); stack = list(ver.values())
                    while stack:
                        x = stack.pop()
                        if x in reach: continue
                        reach.add(x)
                        if nodes[x][0] == 'I': stack += list(nodes[x][1:])
                    assert set(nodes) - reach == freed, (n,)
                    for x in freed: del nodes[x]
                # G1
                for v, a in arr.items():
                    for i in range(n):
                        x = ver[v]; lo, hi = 0, n; vis = 1
                        while hi - lo > 1:
                            m = (lo + hi) // 2; _, l, r = nodes[x]
                            x, lo, hi = (l, lo, m) if i < m else (r, m, hi); vis += 1
                        assert nodes[x][1] == a[i] and vis <= lg(n) + 1
                        checks += 1
    return f"C9: n=1..6, {TRIALS} random runs each; release-by-rc-path equals reachability GC; {checks} get checks"

# ---------------------------------------------------------------- C8 wavelet tree
def wt_build(S, sigma):
    """returns nodes {(lo,hi): dict(bits, Rk, Sel0, Sel1, tuples)}; tuples=(v,i,p,b,r) witness"""
    nodes = {}; wit = []
    def go(lo, hi, pos):  # pos = original positions in order
        if hi - lo == 1: nodes[(lo, hi)] = {'len': len(pos)}; return
        m = (lo + hi) // 2
        bits = [1 if S[p] >= m else 0 for p in pos]
        Rk = [0]
        for bb in bits: Rk.append(Rk[-1] + bb)
        Sel = {0: {}, 1: {}}
        for i, bb in enumerate(bits):
            r = Rk[i]
            wit.append(((lo, hi), i, pos[i], bb, r))
            if bb: Sel[1][r + 1] = i
            else: Sel[0][i - r + 1] = i
        nodes[(lo, hi)] = {'bits': bits, 'Rk': Rk, 'Sel': Sel, 'len': len(pos)}
        go(lo, m, [p for p in pos if S[p] < m]); go(m, hi, [p for p in pos if S[p] >= m])
    go(0, sigma, list(range(len(S))))
    return nodes, wit

def wt_verify(S, sigma, wit):
    """the build guard: local O(1)-per-tuple checks over the witness"""
    T = {(v, i): (p, b, r) for (v, i, p, b, r) in wit}
    if len(T) != len(wit): return False
    root = (0, sigma)
    if sigma > 1:
        for p in range(len(S)):
            if (root, p) not in T or T[(root, p)][0] != p: return False
    for (v, i), (p, b, r) in T.items():
        lo, hi = v; m = (lo + hi) // 2
        if not (lo <= S[p] < hi) or b != (1 if S[p] >= m else 0): return False
        if i == 0 and r != 0: return False
        if i > 0:
            if (v, i - 1) not in T: return False
            p0, b0, r0 = T[(v, i - 1)]
            if r != r0 + b0 or not p0 < p: return False
        ch = (m, hi) if b else (lo, m); ci = r if b else i - r
        if ch[1] - ch[0] > 1:
            if (ch, ci) not in T or T[(ch, ci)][0] != p: return False
    for (v, i), (p, b, r) in T.items():  # every non-root tuple has its parent tuple
        if v == root: continue
        lo, hi = v
        # parent: the static node whose child is v
        def parent(v):
            L, Hh = 0, sigma
            while True:
                m = (L + Hh) // 2
                if (L, m) == v or (m, Hh) == v: return (L, Hh)
                L, Hh = (L, m) if v[1] <= m else (m, Hh)
        u = parent(v)
        if not any(T.get((u, k), (None,))[0] == p for k in range(len(S))): return False
    return True

def wt_check(NMAX=5, SIG=range(1, 6)):
    cnt = 0
    for sigma in SIG:
        for n in range(NMAX + 1):
            for S in itertools.product(range(sigma), repeat=n):
                nodes, wit = wt_build(S, sigma)
                assert wt_verify(S, sigma, wit)
                if wit:  # a mutated witness is rejected
                    w2 = list(wit); v, i, p, b, r = w2[-1]; w2[-1] = (v, i, p, b, r + 1)
                    assert not wt_verify(S, sigma, w2)
                root = (0, sigma); D = lg(sigma)
                for i in range(n):  # access
                    v = root; ii = i; rk = 0
                    while v[1] - v[0] > 1:
                        nd = nodes[v]; bb = nd['bits'][ii]; r = nd['Rk'][ii]; rk += 1
                        m = (v[0] + v[1]) // 2
                        v, ii = ((m, v[1]), r) if bb else ((v[0], m), ii - r)
                    assert v[0] == S[i] and rk <= D
                for c in range(sigma):
                    for i in range(n + 1):  # rank
                        v = root; ii = i; rk = 0
                        while v[1] - v[0] > 1 and ii > 0:
                            nd = nodes[v]; r = nd['Rk'][ii]; rk += 1; m = (v[0] + v[1]) // 2
                            v, ii = ((m, v[1]), r) if c >= m else ((v[0], m), ii - r)
                        assert ii == sum(1 for q in range(i) if S[q] == c) and rk <= D
                    occ = [q for q in range(n) if S[q] == c]
                    for j in range(1, n + 2):  # select (bottom-up)
                        path = []; v = root
                        while v[1] - v[0] > 1:
                            m = (v[0] + v[1]) // 2; path.append((v, 1 if c >= m else 0))
                            v = (m, v[1]) if c >= m else (v[0], m)
                        if j > nodes[v]['len'] if v in nodes else True:
                            assert j > len(occ); continue
                        jj = j; sel = 0
                        for (u, bb) in reversed(path):
                            jj = nodes[u]['Sel'][bb][jj] + 1; sel += 1
                        assert jj - 1 == occ[j - 1] and sel <= D
                for i in range(n + 1):  # range_count
                    for j in range(i, n + 1):
                        for x in range(sigma):
                            for y in range(x, sigma):
                                tot = 0; rk = 0; stack = [(root, i, j)]
                                while stack:
                                    v, a, bq = stack.pop()
                                    lo, hi = v
                                    if hi - 1 < x or lo > y: continue
                                    if x <= lo and hi - 1 <= y: tot += bq - a; continue
                                    nd = nodes[v]; ra = nd['Rk'][a]; rb = nd['Rk'][bq]; rk += 2
                                    m = (lo + hi) // 2
                                    stack += [((lo, m), a - ra, bq - rb), ((m, hi), ra, rb)]
                                assert tot == sum(1 for p in range(i, j) if x <= S[p] <= y)
                                assert rk <= 4 * D
                                cnt += 1
    S = [2, 0, 3, 1, 2]; nodes, _ = wt_build(S, 4)
    assert nodes[(0, 4)]['bits'] == [1, 0, 1, 0, 1] and nodes[(0, 2)]['bits'] == [0, 1] and nodes[(2, 4)]['bits'] == [0, 1, 0]
    return f"C8: sigma=1..5, every S with n<=5: queries and probe counts OK, honest witness accepted, mutated witness rejected; {cnt} range_count checks; example OK"

# ---------------------------------------------------------------- C5 container search
def roaring_search_check(h=4, KMAX=40, seed=3):
    rnd = random.Random(seed); P = 1 << h; worst = 0
    for K in range(0, KMAX + 1):
        for _ in range(50):
            keys = sorted(rnd.sample(range(4 * KMAX), K))
            for x in range(0, 4 * KMAX * P, 3):
                lo, hi, steps, found = 0, K, 0, None   # binary search over positions with Half
                while lo < hi:
                    mid = lo + (hi - lo) // 2; steps += 1; k = keys[mid]
                    if k * P <= x < k * P + P: found = k; break
                    if x < k * P: hi = mid
                    else: lo = mid + 1
                assert steps <= lg(K + 1)
                assert (found is not None) == ((x // P) in keys)
                worst = max(worst, steps)
    return f"C5: container search by k*2^h <= x < k*2^h+2^h: steps <= lg(K+1) for K<=40 (max {worst})"

if __name__ == '__main__':
    for f in (eh_check, seg_check, pa_check, wt_check, roaring_search_check):
        print(f(), flush=True)
    print("ALL PASS")
