# Builder D, round 5: executable check of the V5-I1 template's local formulas (sentinel removability rule,
# move guard and Nx' formula, affected-set update of Wd, local rewrite of the gap-length list Gl)
# against brute force. Python, not Lean; it checks no FS-14 A-clause on the C-7 machine; not a P3 bounded run.
# Run: python -I V5-I1-check.py
import itertools, sys

def cov(P, L, r):
    if not P: return False
    s = sorted(P)
    if s[0] > r or s[-1] < L - r: return False
    return all(b - a <= 2*r for a, b in zip(s, s[1:]))

def nx(P, L, r):
    s = [-r] + sorted(P) + [L + r]
    return set(zip(s, s[1:]))

def wide_set(N):
    pred = {b: a for a, b in N}; succ = {a: b for a, b in N}
    return pred, succ

def red_brute(P, L, r):
    return sum(1 for x in P if cov(P - {x}, L, r))

def red_tpl(P, L, r):
    N = nx(P, L, r); pred, succ = wide_set(N)
    k = sum(1 for x in P if succ[x] - pred[x] <= 2*r)
    return k if len(P) >= 2 else 0

def gaps(P):
    s = sorted(P); return [b - a for a, b in zip(s, s[1:])]

def maxgap(P):
    g = gaps(P); return max(g) if g else 0

# template's move: witness c = pred of y in P\{x} (tag form), d = succ
def move_tpl(P, L, r, x, y):
    N = nx(P, L, r); pred, succ = wide_set(N)
    a, b = pred[x], succ[x]
    Q = sorted((P - {x}) | {-r, L + r})
    c = max(q for q in Q if q < y); d = min(q for q in Q if q > y)
    # guard checks of the template
    consec = ((c, d) in N and c != x and d != x) or ((c, x) in N and (x, d) in N)
    assert consec and c < y < d
    ok = ((c, d) == (a, b) or b - a <= 2*r) and y - c <= 2*r and d - y <= 2*r
    # Nx' formula
    def nxp(u, v):
        return (((u, v) in N and u != x and v != x and not (u == c and v == d))
                or (u == a and v == b and not (c == a and d == b))
                or (u == c and v == y) or (u == y and v == d))
    universe = (P | {y, -r, L + r})
    Np = {(u, v) for u in universe for v in universe if nxp(u, v)}
    return ok, Np, (a, b, c, d)

def check(Lmax=7, rmax=3):
    n = 0
    for L in range(0, Lmax + 1):
        for r in range(1, rmax + 1):
            pts = list(range(0, L + 1))
            for m in range(1, len(pts) + 1):
                for P in itertools.combinations(pts, m):
                    P = set(P)
                    if not cov(P, L, r): continue
                    assert red_brute(P, L, r) == red_tpl(P, L, r), (P, L, r)
                    # removability rule
                    N = nx(P, L, r); pred, succ = wide_set(N)
                    for x in P:
                        rule = len(P) >= 2 and succ[x] - pred[x] <= 2*r
                        assert rule == cov(P - {x}, L, r)
                    # move
                    for x in P:
                        for y in pts:
                            if y in P: continue
                            ok, Np, (a, b, c, d) = move_tpl(P, L, r, x, y)
                            P2 = (P - {x}) | {y}
                            assert ok == cov(P2, L, r), (P, x, y)
                            assert Np == nx(P2, L, r), (P, x, y)
                            if ok:
                                # red update via affected set
                                pr2, su2 = wide_set(Np)
                                aff = {p for p in (a, b, c, d, x, y) if p in P or p in P2}
                                k_old = sum(1 for p in P if succ[p] - pred[p] <= 2*r)
                                k_new = (k_old
                                         - sum(1 for p in aff if p in P and succ[p] - pred[p] <= 2*r)
                                         + sum(1 for p in aff if p in P2 and su2[p] - pr2[p] <= 2*r))
                                k_true = sum(1 for p in P2 if su2[p] - pr2[p] <= 2*r)
                                assert k_new == k_true, (P, x, y)
                                n += 1
                    # add: affected set {c, d, x}
                    for x in pts:
                        if x in P: continue
                        c = max(q for q in P | {-r} if q < x); d = min(q for q in P | {L + r} if q > x)
                        P2 = P | {x}
                        assert cov(P2, L, r)  # PO-7
                        N2 = nx(P2, L, r); pr2, su2 = wide_set(N2)
                        aff = {p for p in (c, d, x) if p in P or p in P2}
                        k_old = sum(1 for p in P if succ[p] - pred[p] <= 2*r)
                        k_new = (k_old - sum(1 for p in aff if p in P and succ[p] - pred[p] <= 2*r)
                                 + sum(1 for p in aff if p in P2 and su2[p] - pr2[p] <= 2*r))
                        assert k_new == sum(1 for p in P2 if su2[p] - pr2[p] <= 2*r)
                        n += 1
    return n

def gap_list_check(trials=20000):
    # local rewrite of the sorted list of distinct gap lengths (template's Succ')
    import random
    random.seed(1)
    n = 0
    for _ in range(trials):
        top = random.randint(3, 12)
        pre = set(random.sample(range(1, top), random.randint(0, top - 1)))
        X = set(random.sample(sorted(pre), min(len(pre), random.randint(0, 3)))) if pre else set()
        cand = [g for g in range(1, top) if g not in pre]
        Y = set(random.sample(cand, min(len(cand), random.randint(0, 3)))) if cand else set()
        post = (pre - X) | Y
        lst = [0] + sorted(pre) + [top]
        Gl = set(zip(lst, lst[1:]))
        succ = {a: b for a, b in Gl}
        pred = {b: a for a, b in Gl}
        # witness: for each y in Y, its pre-list predecessor
        py = {y: max(g for g in [0] + sorted(pre) if g < y) for y in Y}
        for y in Y:
            q = succ[py[y]]; assert py[y] < y < q
        def skipX(u):  # first non-X element after u in pre list (bounded walk, <= |X|+1 steps)
            v = succ[u]; steps = 1
            while v in X: v = succ[v]; steps += 1
            assert steps <= len(X) + 1
            return v
        def succ_post(u):
            # u in Y: start from the witnessed pre-predecessor py[u]; its pre-successor is > u
            base = skipX(py[u]) if u in Y else skipX(u)
            cands = [base] + [y for y in Y if y > u]
            return min(cands)
        T = set(Y) | {u for (u, v) in Gl if v in X and u not in X} | {py[y] for y in Y if py[y] not in X}
        # for py in X, the touched node is its nearest non-X predecessor; covered by the Gl(u, v in X) clause
        dels = {(u, v) for (u, v) in Gl if u in T or u in X}
        ins = {(u, succ_post(u)) for u in T}
        Gl2 = (Gl - dels) | ins
        lst2 = [0] + sorted(post) + [top]
        assert Gl2 == set(zip(lst2, lst2[1:])), (pre, X, Y)
        n += 1
    return n

if __name__ == "__main__":
    print("local rules:", check(), "cases OK")
    print("gap list:", gap_list_check(), "cases OK")
