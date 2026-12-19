# Builder B, round 5: executable check of the V5-C3 (ClickHouse MergeTree) template's index logic,
# query result, probe counts, and crash-collapse lemma, against brute force.
# Python, not Lean. It checks no FS-14 A-clause on the C-7 machine; it is NOT a P3 bounded run.
# It models the template's formulas at S level (lists of keys), not the L5 evaluator.
# Run: python -I V5-C3-check.py
import itertools
from collections import Counter

def granules(rows, G):
    return [rows[i:i + G] for i in range(0, len(rows), G)]

def bst(l, r, out, parent=None):
    # implicit balanced BST over indices l..r; node = (l+r)//2; returns root, fills kids
    if l > r: return None
    m = (l + r) // 2
    out[m] = (bst(l, m - 1, out), bst(m + 1, r, out))
    return m

def depth(root, kids):
    if root is None: return 0
    L, R = kids[root]
    return 1 + max(depth(L, kids), depth(R, kids))

def start_a(first, v, root, kids):
    # Kid edge taken: left iff cond(i) where cond(i) := i == g-1 or first[i+1] >= v
    g = len(first); path = []; i = root; cmps = 0
    while i is not None:
        path.append(i)
        c = (i == g - 1) or (first[i + 1] >= v); cmps += 1
        i = kids[i][0] if c else kids[i][1]
    # a := the path node with cond(a) and (a == 0 or not cond(a-1)); not cond(a-1) <=> first[a] < v
    hits = [i for i in path if ((i == g - 1) or first[i + 1] >= v) and (i == 0 or first[i] < v)]
    return hits, path, cmps

def end_b(first, w, root, kids):
    # b := max i with first[i] <= w; edge right iff first[i] <= w
    g = len(first); path = []; i = root
    while i is not None:
        path.append(i)
        i = kids[i][1] if first[i] <= w else kids[i][0]
    hits = [i for i in path if first[i] <= w and (i == g - 1 or first[i + 1] > w)]
    return hits, path

def cand_challenge(first, lo, hi):
    g = len(first)
    return [i for i in range(g) if first[i] <= hi and (i == g - 1 or first[i + 1] >= lo)]

def cand_template(first, lo, hi, root, kids):
    ha, pa, _ = start_a(first, lo, root, kids)
    assert len(ha) == 1, ('a not unique on path', first, lo)
    a = ha[0]
    hb, pb = end_b(first, hi, root, kids)
    if not hb:                      # first[0] > hi: no b
        assert first[0] > hi
        return []
    assert len(hb) == 1
    b = hb[0]
    return list(range(a, b + 1))    # chain walk a -> a+1 -> ... while i < b

def query_template(parts, G, lo, hi):
    """parts: list of sorted row lists. Returns (result Counter as dict, probes phase1, probes phase2)."""
    info = []
    for rows in parts:
        gr = granules(rows, G); first = [q[0] for q in gr]
        kids = {}; root = bst(0, len(first) - 1, kids)
        info.append((gr, first, root, kids))
    X = set(); p1 = 0
    for gr, first, root, kids in info:
        for i in cand_template(first, lo, hi, root, kids):
            p1 += 1                                  # one Gr probe, (P,i) ground, |M| = 1
            X |= {k for k in gr[i] if lo <= k <= hi}
    res = {}; p2 = 0
    for x in sorted(X):                              # CNT once per distinct x (gen of phase 1)
        c = 0
        for gr, first, root, kids in info:
            for i in cand_template(first, x, x, root, kids):
                p2 += 1
                c += sum(1 for k in gr[i] if k == x)
        res[x] = c
    return res, p1, p2

def check_index(maxg=9, keys=range(4)):
    n = 0
    for g in range(1, maxg + 1):
        for first in itertools.combinations_with_replacement(keys, g):
            first = list(first)
            kids = {}; root = bst(0, g - 1, kids)
            d = depth(root, kids)
            for lo in range(-1, 5):
                for hi in range(lo, 5):
                    ct = cand_template(first, lo, hi, root, kids)
                    assert ct == cand_challenge(first, lo, hi), (first, lo, hi)
                    _, _, cmps = start_a(first, lo, root, kids)
                    assert cmps <= d
                    n += 1
            assert d == (g).bit_length() if g else True   # depth = ceil(lg(g+1))
    return n

def check_query(G_vals=(1, 2, 3), keys=(0, 1, 2), maxrows=5, maxparts=2):
    n = 0; worst = {}
    rowsets = [list(r) for k in range(1, maxrows + 1) for r in itertools.combinations_with_replacement(keys, k)]
    for G in G_vals:
        for np_ in range(1, maxparts + 1):
            for parts in itertools.product(rowsets, repeat=np_):
                for lo in keys:
                    for hi in keys:
                        if lo > hi: continue
                        res, p1, p2 = query_template(list(parts), G, lo, hi)
                        exp = Counter(k for rows in parts for k in rows if lo <= k <= hi)
                        assert Counter(res) == exp, (parts, lo, hi)
                        bound = sum(-(-sum(1 for k in rows if lo <= k <= hi) // G) + 2 for rows in parts)
                        assert p1 <= bound, ('C1 phase 1', parts, lo, hi)
                        n += 1
    return n

def ratio_examples():
    out = []
    # one part, all keys distinct: phase-2 probes ~ r, bound ~ r/G + 2
    for G in (2, 8, 32):
        rows = list(range(4 * G))
        res, p1, p2 = query_template([rows], G, 0, 4 * G - 1)
        bound = -(-len(rows) // G) + 2
        out.append(('one part, distinct keys', G, len(rows), p1, p2, bound, round((p1 + p2) / bound, 2)))
    # P parts with interleaved keys, G = 1
    for P in (2, 4, 8):
        parts = [list(range(p, 8 * P, P)) for p in range(P)]
        res, p1, p2 = query_template(parts, 1, 0, 8 * P - 1)
        bound = sum(len(r) + 2 for r in parts)
        out.append(('interleaved parts, G=1', P, 8 * P, p1, p2, bound, round((p1 + p2) / bound, 2)))
    return out

# ---- crash-collapse lemma: crash after k directory steps of the in-flight op, then load(),
# ---- gives the durable part set of either "op not applied" or "op applied".
def covers(q, p):
    return q != p and q[0] <= p[0] and p[1] <= q[1]

def load(disk):
    finals = {q for (s, q) in disk if s == 'final'}
    act = {q for q in finals if not any(covers(r, q) for r in finals)}
    nxt = 1 + max([q[1] for q in finals], default=0)
    return frozenset(act), nxt

def steps_insert(n, rows):
    p = (n, n, 0, tuple(sorted(rows)))
    return p, [('add', ('tmp', p)), ('rename', p)]

def steps_merge(src):
    rows = tuple(sorted(itertools.chain.from_iterable(q[3] for q in src)))
    p = (src[0][0], src[-1][1], max(q[2] for q in src) + 1, rows)
    return p, [('add', ('tmp', p)), ('rename', p)] + [('rm', q) for q in src]

def run(disk, st):
    disk = set(disk)
    for s in st:
        if s[0] == 'add': disk.add(s[1])
        elif s[0] == 'rename': disk.discard(('tmp', s[1])); disk.add(('final', s[1]))
        else: disk.discard(('final', s[1]))
    return frozenset(disk)

def check_crash(keys=(0, 1), maxparts=4):
    n = 0
    batches = [b for k in (1, 2) for b in itertools.product(keys, repeat=k)]
    # boundary states: disjoint consecutive single-block or merged parts, all final, none covered
    for P in range(0, maxparts + 1):
        for bs in itertools.product(batches, repeat=P):
            parts = [(i + 1, i + 1, 0, tuple(sorted(b))) for i, b in enumerate(bs)]
            disk0 = frozenset(('final', q) for q in parts)
            pre = load(disk0)[0]
            # in-flight insert with block n = P+1
            for b in batches:
                p, st = steps_insert(P + 1, b)
                post = load(run(disk0, st))[0]
                for k in range(len(st) + 1):
                    a, nxt = load(run(disk0, st[:k]))
                    assert a == (post if k >= 2 else pre)
                    assert nxt == 1 + max([q[1] for q in a], default=0)
                    n += 1
            # in-flight merge of every contiguous run of >= 2 parts
            for i in range(P):
                for j in range(i + 2, P + 1):
                    p, st = steps_merge(parts[i:j])
                    post = load(run(disk0, st))[0]
                    for k in range(len(st) + 1):
                        a, _ = load(run(disk0, st[:k]))
                        assert a == (post if k >= 2 else pre)
                        # G3: every row visible exactly once
                        assert Counter(x for q in a for x in q[3]) == Counter(x for q in parts for x in q[3])
                        n += 1
    return n

if __name__ == '__main__':
    print('index cases', check_index())
    print('query cases', check_query())
    print('crash cases', check_crash())
    for e in ratio_examples(): print('ratio', e)
    print('ALL PASS')
