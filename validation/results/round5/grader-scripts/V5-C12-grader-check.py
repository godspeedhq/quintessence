# Round 5 GRADER (batch B), not the builder. # Grader's bounded model of builder B's V5-C12 construction (S level, Python; not Lean; no FS-14 A-clause).
# Differences from the challenge's m12, taken from the builder's driver table (V5-C12 §2.4, R12-4..R12-6):
#  - the orchestrator driver may re-send current(s) at ANY time (not only when nothing about s is in flight);
#  - a participant/orchestrator step may be cut after its commit and before its put (= extra loss);
# Budgets: DUP duplications, DROP losses (incl. cut steps), RS extra re-sends. stock0/bal0 vary.
import sys
from collections import deque
from itertools import product

def run(SAGAS=(1,2), STOCK=1, BAL=1, DUP=1, DROP=1, RS=2):
    def fz(d): return tuple(sorted(d.items()))
    s0 = ((STOCK, frozenset(), (), frozenset()), (BAL, frozenset(), ()), tuple('R' for _ in SAGAS),
          tuple(sorted(('reserve', s) for s in SAGAS)), DUP, DROP, RS)
    def handle(state, msg, cut=False):
        inv, pay, orch, net, dup, drop, rs = state
        stock, res, invdone, marker = inv; invdone = dict(invdone)
        bal, charges, paydone = pay; paydone = dict(paydone)
        orch = list(orch); net = list(net); net.remove(msg)
        k, s = msg[0], msg[1]; i = SAGAS.index(s); put = []
        if k == 'reserve':
            if s in invdone: r = invdone[s]
            elif s in marker: r = 'aborted'; invdone[s] = r
            elif stock >= 1: stock -= 1; res = res | {s}; r = 'ok'; invdone[s] = r
            else: r = 'fail'; invdone[s] = r
            put.append(('r_res', s, r))
        elif k == 'release':
            if s in res: stock += 1; res = res - {s}
            marker = marker | {s}; put.append(('r_rel', s))
        elif k == 'charge':
            if s in paydone: r = paydone[s]
            elif bal >= 1: bal -= 1; charges = charges | {s}; r = 'ok'; paydone[s] = r
            else: r = 'fail'; paydone[s] = r
            put.append(('r_chg', s, r))
        elif k == 'r_res':
            if orch[i] == 'R':
                if msg[2] == 'ok': orch[i] = 'C'; put.append(('charge', s))
                else: orch[i] = 'COMP'
        elif k == 'r_chg':
            if orch[i] == 'C':
                if msg[2] == 'ok': orch[i] = 'OK'
                else: orch[i] = 'X'; put.append(('release', s))
        elif k == 'r_rel':
            if orch[i] == 'X': orch[i] = 'COMP'
        if cut:
            if not put: return None
            drop -= 1; put = []
        return ((stock, res, fz(invdone), marker), (bal, charges, fz(paydone)), tuple(orch),
                tuple(sorted(net + put)), dup, drop, rs)
    def succ(state, faults=True):
        inv, pay, orch, net, dup, drop, rs = state
        out = []
        for m in sorted(set(net)):
            out.append(handle(state, m))
            if faults and drop > 0:
                t = handle(state, m, cut=True)
                if t: out.append(t)
            if faults and dup > 0:
                out.append((inv, pay, orch, tuple(sorted(net + (m,))), dup - 1, drop, rs))
            if faults and drop > 0:
                n2 = list(net); n2.remove(m)
                out.append((inv, pay, orch, tuple(n2), dup, drop - 1, rs))
        for i, s in enumerate(SAGAS):
            st = orch[i]
            req = {'R': 'reserve', 'C': 'charge', 'X': 'release'}.get(st)
            if req:
                inflight = any(m[1] == s for m in net)
                if not inflight:
                    out.append((inv, pay, orch, tuple(sorted(net + ((req, s),))), dup, drop, rs))
                elif faults and rs > 0:   # builder's extra re-send while something is in flight
                    out.append((inv, pay, orch, tuple(sorted(net + ((req, s),))), dup, drop, rs - 1))
            if st == 'R' and faults:
                o2 = list(orch); o2[i] = 'X'
                out.append((inv, pay, tuple(o2), tuple(sorted(net + (('release', s),))), dup, drop, rs))
                if drop > 0:  # timeout committed, send cut
                    out.append((inv, pay, tuple(o2), net, dup, drop - 1, rs))
        return out
    seen = {s0}; q = deque([s0]); edges = {}
    while q:
        state = q.popleft()
        (stock, res, invdone, marker), (bal, charges, paydone), orch, net, dup, drop, rs = state
        assert stock + len(res) == STOCK and stock >= 0, ('G1 inv', state)
        assert bal + len(charges) == BAL and bal >= 0, ('G1 pay', state)
        for i, s in enumerate(SAGAS):
            if orch[i] == 'OK': assert s in res and s in charges, ('G2', state)
            if orch[i] == 'COMP': assert s not in res and s not in charges, ('G3', state)
            if s in charges: assert s in res, ('G5', state)
        nx = succ(state); edges[state] = nx
        for t in nx:
            if t not in seen: seen.add(t); q.append(t)
    done = {s for s in seen if all(o in ('OK', 'COMP') for o in s[2])}
    rev = {}
    for s, ts in edges.items():
        for t in ts: rev.setdefault(t, []).append(s)
    can = set(done); q = deque(done)
    while q:
        t = q.popleft()
        for s in rev.get(t, []):
            if s not in can: can.add(s); q.append(s)
    assert can == seen, 'G4'
    # G6: from every terminal state, any sequence of fault-free deliveries changes neither res nor charges
    for s in done:
        stack = [s]; vis = {s}
        while stack:
            u = stack.pop()
            for t in succ(u, faults=False):
                assert t[0][1] == s[0][1] and t[1][1] == s[1][1], ('G6', s, t)
                if t not in vis: vis.add(t); stack.append(t)
    return len(seen), len(done)

def faultless_counts(SAGAS=(1,2,3), STOCK=2, BAL=1):
    # C1: enumerate all fault-free schedules without timeout or re-send; count per-saga requests, replies, log writes.
    # state carries counters per saga: (fwd, comp, replies, writes)
    def go(state, cnt, worst):
        inv, pay, orch, net = state
        if not net:
            for i in range(len(SAGAS)):
                f, c, r, w = cnt[i]
                assert f <= 2 and c <= 1 and r <= 3 and w <= 3, (cnt[i])
                worst[0] = max(worst[0], w)
            return
        for m in sorted(set(net)):
            stock, res, invdone, marker = inv; invdone = dict(invdone)
            bal, charges, paydone = pay; paydone = dict(paydone)
            o = list(orch); n = list(net); n.remove(m); c2 = [list(x) for x in cnt]
            k, s = m[0], m[1]; i = SAGAS.index(s)
            if k == 'reserve':
                if stock >= 1: stock -= 1; res = res | {s}; r = 'ok'
                else: r = 'fail'
                invdone[s] = r; n.append(('r_res', s, r)); c2[i][2] += 1
            elif k == 'charge':
                if bal >= 1: bal -= 1; charges = charges | {s}; r = 'ok'
                else: r = 'fail'
                paydone[s] = r; n.append(('r_chg', s, r)); c2[i][2] += 1
            elif k == 'release':
                if s in res: stock += 1; res = res - {s}
                marker = marker | {s}; n.append(('r_rel', s)); c2[i][2] += 1
            elif k == 'r_res':
                c2[i][3] += 1
                if m[2] == 'ok': o[i] = 'C'; n.append(('charge', s)); c2[i][0] += 1
                else: o[i] = 'COMP'
            elif k == 'r_chg':
                c2[i][3] += 1
                if m[2] == 'ok': o[i] = 'OK'
                else: o[i] = 'X'; n.append(('release', s)); c2[i][1] += 1
            elif k == 'r_rel':
                c2[i][3] += 1; o[i] = 'COMP'
            go(((stock, res, tuple(sorted(invdone.items())), marker), (bal, charges, tuple(sorted(paydone.items()))),
                tuple(o), tuple(sorted(n))), [tuple(x) for x in c2], worst)
    s0 = ((STOCK, frozenset(), (), frozenset()), (BAL, frozenset(), ()), tuple('R' for _ in SAGAS),
          tuple(sorted(('reserve', s) for s in SAGAS)))
    worst = [0]
    go(s0, [(1, 0, 0, 0) for _ in SAGAS], worst)   # initial reserve counts as 1 forward request; start is not a write (R12-2)
    return worst[0]

if __name__ == '__main__':
    for cfg in [dict(), dict(DUP=1, DROP=2, RS=2), dict(STOCK=2, BAL=1, DUP=1, DROP=1, RS=1),
                dict(STOCK=1, BAL=2, DUP=1, DROP=1, RS=1), dict(SAGAS=(1,2,3), STOCK=1, BAL=1, DUP=0, DROP=1, RS=1)]:
        print(cfg, 'states/terminal', run(**cfg), 'PASS')
    print('C1 faultless worst log writes per saga:', faultless_counts(), 'PASS')
    print('C1 faultless (stock=1,bal=1):', faultless_counts(SAGAS=(1,2), STOCK=1, BAL=1), 'PASS')
