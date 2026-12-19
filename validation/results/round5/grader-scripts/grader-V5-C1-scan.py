"""Grader check for V5-C1 (builder A's K_jbd): does the presented recovery guard
Phi_scan (builder file section 2.5) exclude a witness whose final-copy table WF names a
REVOKED copy?  Encoding of the builder's prose, clause by clause, by the grader.
Run: python -I grader-V5-C1-scan.py <path to challenges-v5-model.py>
"""
import sys, importlib.util

J = 9
# Device journal after T1, T2, T3 of the challenge example (challenge lines 131-137);
# builder's tuple layout Jr(s, k, tid, x, y, z, tg, r...) reduced to what OK reads.
jr = {
    0: ('D', 1, dict(i=1, m=1, nr=0)),
    1: ('C', 1, dict(b=0, v='A')),
    2: ('K', 1, {}),
    3: ('D', 2, dict(i=1, m=1, nr=1)),
    4: ('R', 2, dict(entries=[0])),
    5: ('C', 2, dict(b=1, v='B')),
    6: ('K', 2, {}),
    7: ('D', 3, dict(i=1, m=0, nr=0)),
    8: ('K', 3, {}),
}
SB = (0, 1)
home0 = {0: 'D', 1: -2}   # home after T3's in-place data write, no checkpoint

def node_of(WN, s):
    for (i, pos, tid, used, m, nr, nd) in WN:
        need = nd + nr + m + 1
        off = (s - pos) % J
        if off < need and used + need <= J:
            return (i, pos, tid, used, m, nr, nd, need, off)
    return None

def phi_scan(W):
    WS, WN, WE, WF, WR = W['WS'], W['WN'], W['WE'], W['WF'], W['WR']
    # first conjunct: WS = SB
    if WS != SB: return False, 'WS'
    # CHAIN (reads WIT only)
    if WN[0][1] != WS[0] or WN[0][2] != WS[1]: return False, 'chain start'
    for a, b in zip(WN, WN[1:]):
        need = a[6] + a[5] + a[4] + 1
        if b[1] != (a[1] + need) % J or b[2] != a[2] + 1 or b[3] != a[3] + need or b[3] > J:
            return False, 'chain step'
    last = WN[-1]; needl = last[6] + last[5] + last[4] + 1
    if WE['pos'] != (last[1] + needl) % J or WE['tid'] != last[2] + 1 or WE['used'] != last[3] + needl:
        return False, 'WE follows'
    if len({b for (b, v, s) in WF}) != len(WF) or len({b for (b, t, s) in WR}) != len(WR):
        return False, 'functional'
    for (_, _, s) in list(WF) + list(WR):
        if node_of(WN, s) is None: return False, 'slot not in a node'
    # OK(s, record) for every one of the J slots (one Jr probe, all columns unbound)
    for s in range(J):
        k, tid, f = jr[s]
        nd_ = node_of(WN, s)
        if nd_ is not None:
            (i, pos, ntid, used, m, nr, nd, need, off) = nd_
            if tid != ntid: return False, ('tid', s)
            if off < nd:
                if k != 'D' or f['i'] != off + 1: return False, ('desc', s)
                if off == 0 and (f['m'] != m or f['nr'] != nr): return False, ('desc mn', s)
            elif off < nd + nr:
                if k != 'R': return False, ('rev', s)
            elif off < need - 1:
                if k != 'C': return False, ('copy', s)
            else:
                if k != 'K': return False, ('commit', s)
            if k == 'C':
                b, v = f['b'], f['v']
                revoked = any(bb == b and tid <= tt for (bb, tt, ss) in WR)
                if not revoked:
                    ok = any(bb == b and ((ss == s and vv == v) or
                                          (node_of(WN, ss) and node_of(WN, ss)[2] > tid))
                             for (bb, vv, ss) in WF)
                    if not ok: return False, ('unrevoked copy lacks WF', s)
            if k == 'R':
                for b in f['entries']:
                    if not any(bb == b and tid <= tt for (bb, tt, ss) in WR):
                        return False, ('revoke entry lacks WR', s)
        # "A WF or WR entry pointing at s matches the record there"
        for (b, v, ss) in WF:
            if ss == s and not (k == 'C' and f['b'] == b and f['v'] == v): return False, ('WF match', s)
        for (b, t, ss) in WR:
            if ss == s and not (k == 'R' and tid == t and b in f['entries']): return False, ('WR match', s)
    # stop condition at pos_e with f = -1: used_e = J (one of the listed disjuncts)
    if WE['f'] == -1 and not (WE['used'] == J): return False, 'stop'
    return True, 'holds'

def effects(W):
    h = dict(home0)
    for (b, v, s) in W['WF']: h[b] = v
    return h

honest = dict(WS=(0, 1),
              WN=[(0, 0, 1, 0, 1, 0, 1), (1, 3, 2, 3, 1, 1, 1), (2, 7, 3, 7, 0, 0, 1)],
              WE=dict(pos=0, tid=4, used=9, f=-1),
              WF={(1, 'B', 5)}, WR={(0, 2, 4)})
forged = dict(honest, WF={(1, 'B', 5), (0, 'A', 1)})

# Reference: the challenge's own model, script mode, for the expected recovery result.
spec = importlib.util.spec_from_file_location('cm', sys.argv[1]); cm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cm)
ex = cm.examples()
print('challenge model examples():', ex[1])

for name, W in (('honest', honest), ('forged', forged)):
    ok, why = phi_scan(W)
    print(f'{name:7s} witness: Phi_scan {ok} ({why}); post-recover home = {effects(W)}')
print('challenge line 141 expects home = {0: D, 1: B}; line 142: home(0) = A violates G2/G5')
