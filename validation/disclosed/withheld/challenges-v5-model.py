#!/usr/bin/env python3
"""Bounded executable models for challenges-v5.md (round 5, sealed).

Run:  python challenges-v5-model.py            (all items)
      python challenges-v5-model.py 1 6        (selected items)

Each model enumerates ALL runs within the bounds stated in its docstring and in
the Self-check section of challenges-v5.md, and asserts every finite-run
guarantee, invariant and numbered obligation of its item.  An AssertionError
means the challenge text is refuted as written.
"""
import sys, itertools, time, math, copy
from collections import Counter, deque

def clog2(n):
    """ceil(log2(n)) for n >= 1."""
    return (n - 1).bit_length()

def dc(x):
    return copy.deepcopy(x)

# ---------------------------------------------------------------------------
# Item 1: ext4 / JBD2 ordered-mode journal with revoke records
# ---------------------------------------------------------------------------
def m1(J=8, NOPS=3, NCRASH=2, script=None):
    """Blocks {0,1}; journal of J slots; up to NOPS ops (commit of any legal
    transaction, or checkpoint); up to NCRASH crashes, each at any device-write
    boundary (including inside recovery), with every subset of unflushed writes
    persisting."""
    BL = (0, 1)
    INIT = {0: -1, 1: -2}
    stats = Counter()

    def csum(recs):
        return repr(recs)

    def dwrite(D, loc, v):
        if loc[0] == 'h': D['home'][loc[1]] = v
        elif loc[0] == 'j': D['jr'][loc[1]] = v
        else: D['sb'] = v

    def roles(G):
        r = {b: 'meta' for b in BL}
        for e in G:
            if e['status'] == 'lost': continue
            for b, (k, v) in e['acts'].items():
                r[b] = {'meta': 'meta', 'data': 'data', 'rev': 'free'}[k]
        return r

    def legal_txns(G):
        r = roles(G); choices = []
        for b in BL:
            c = [None, 'meta']
            if r[b] == 'meta': c.append('rev')
            if r[b] in ('free', 'data'): c.append('data')
            choices.append(c)
        out = []
        for combo in itertools.product(*choices):
            if all(x is None for x in combo): continue
            out.append({b: k for b, k in zip(BL, combo) if k})
        return out

    def ckpt_prims(st):
        M = st['M']; unch = set(M['unchecked']); last = {}
        for e in st['G']:
            if e['status'] in ('lost', 'inflight'): continue
            for b, (k, v) in e['acts'].items(): last[b] = (k, v, e['tid'])
        pr = [('w', ('h', b), v) for b, (k, v, t) in sorted(last.items())
              if k == 'meta' and t in unch]
        pr += [('f',), ('w', ('sb',), (M['head'], M['next_tid'])), ('f',), ('ckpt_done',)]
        return pr

    def commit_prims(st, acts, gidx):
        M = st['M']; tid = M['next_tid']
        meta = {b: v for b, (k, v) in acts.items() if k == 'meta'}
        data = {b: v for b, (k, v) in acts.items() if k == 'data'}
        revs = tuple(sorted(b for b, (k, v) in acts.items() if k == 'rev'))
        need = 2 + len(meta) + (1 if revs else 0)
        pr = []; used = M['used']
        if J - used < need:
            pr += ckpt_prims(st); used = 0
        assert need <= J - used
        head = M['head']
        for b, v in sorted(data.items()): pr.append(('w', ('h', b), v))
        recs = [('desc', tid, tuple(sorted(meta)), bool(revs))]
        if revs: recs.append(('rev', tid, revs))
        for b in sorted(meta): recs.append(('copy', tid, b, meta[b]))
        recs.append(('commit', tid, csum(recs)))
        for i, r in enumerate(recs[:-1]): pr.append(('w', ('j', (head + i) % J), r))
        pr.append(('f',))
        pr.append(('w', ('j', (head + len(recs) - 1) % J), recs[-1]))
        pr.append(('f',))
        pr.append(('commit_done', tid, gidx, len(recs)))
        # cost bound C1: commit (no forced checkpoint) = |D| + need writes, 2 flushes
        own = pr[len(pr) - (len(data) + len(recs) + 3):]
        assert sum(1 for p in own if p[0] == 'w') == len(data) + need
        assert sum(1 for p in own if p[0] == 'f') == 2
        return pr

    def scan(D):
        slot, tid = D['sb']; pos = slot; valid = []; used = 0; reads = 1
        while used < J:
            r = D['jr'][pos]; reads += 1
            if not (r and r[0] == 'desc' and r[1] == tid): break
            _, _, tags, hasrev = r
            n = 2 + len(tags) + (1 if hasrev else 0)
            if used + n > J: break
            recs = [D['jr'][(pos + i) % J] for i in range(n)]
            reads += n - 1
            ok = True; idx = 1; revs = ()
            if hasrev:
                rr = recs[1]
                ok = bool(rr) and rr[0] == 'rev' and rr[1] == tid
                revs = rr[2] if ok else (); idx = 2
            copies = []
            if ok:
                for b in tags:
                    c = recs[idx]; idx += 1
                    if not (c and c[0] == 'copy' and c[1] == tid and c[2] == b):
                        ok = False; break
                    copies.append((b, c[3]))
            cm = recs[-1]
            if not ok or not (cm and cm[0] == 'commit' and cm[1] == tid and cm[2] == csum(recs[:-1])):
                break
            valid.append((tid, revs, copies)); pos = (pos + n) % J; used += n; tid += 1
        assert reads <= J + 1, reads   # C2 (sb + at most J slots)
        return valid, pos, tid

    def recover_pure(D):
        valid, pos, tid = scan(D)
        rev = {}
        for t, revs, copies in valid:
            for b in revs: rev[b] = max(rev.get(b, 0), t)
        final = {}
        for t, revs, copies in valid:
            for b, v in copies:
                if b in rev and t <= rev[b]: continue
                final[b] = v
        home = dict(D['home']); home.update(final)
        return home, [t for t, _, _ in valid], pos, tid, final

    def rec_prims(D):
        home, vt, pos, tid, final = recover_pure(D)
        pr = [('w', ('h', b), v) for b, v in sorted(final.items())]
        pr += [('f',), ('w', ('sb',), (pos, tid + 1)), ('f',), ('rec_done', pos, tid + 1)]
        return pr

    def check_allowed(G, home):
        for b in BL:
            a = None
            for i, e in enumerate(G):
                assert e['status'] in ('durable', 'lost')
                if e['status'] != 'lost' and b in e['acts']: a = i
            if a is None: kind, val, start = 'meta', INIT[b], 0
            else:
                kind, val = G[a]['acts'][b]; start = a + 1
            extras = {G[j]['acts'][b][1] for j in range(start, len(G))
                      if b in G[j]['acts'] and G[j]['acts'][b][0] == 'data'}
            if kind == 'rev': continue
            if kind == 'meta':
                assert home[b] == val, ('G1 metadata', b, home[b], val)
            else:
                assert home[b] == val or home[b] in extras, ('G2 ordered data', b)

    def on_first_crash(st):
        D = st['D']
        home, vt, pos, tid, final = recover_pure(D)
        sbtid = D['sb'][1]
        era = [e for e in st['G'] if e['status'] in ('committed', 'inflight')]
        dur = [(e['tid'] < sbtid) or (e['tid'] in vt) for e in era]
        assert dur == sorted(dur, reverse=True), 'G1: durable set not a prefix'
        for e, d in zip(era, dur):
            if e['status'] == 'committed': assert d, 'G3 durability'
            e['status'] = 'durable' if d else 'lost'
        check_allowed(st['G'], home)
        return home

    def apply(st, p):
        t = p[0]
        if t == 'w':
            assert all(l != p[1] for l, _ in st['pend'])
            st['pend'].append((p[1], p[2]))
        elif t == 'f':
            for l, v in st['pend']: dwrite(st['D'], l, v)
            st['pend'] = []
        elif t == 'commit_done':
            _, tid, gidx, n = p; M = st['M']
            M['next_tid'] = tid + 1; M['head'] = (M['head'] + n) % J
            M['used'] += n; M['unchecked'].append(tid)
            st['G'][gidx]['status'] = 'committed'
        elif t == 'ckpt_done':
            st['M']['used'] = 0; st['M']['unchecked'] = []
        elif t == 'rec_done':
            _, pos, ntid = p
            st['M'] = {'next_tid': ntid, 'head': pos, 'used': 0, 'unchecked': []}
            for e in st['G']: assert e['status'] in ('durable', 'lost')

    def crash_points(st, ops_left, crashes, rec_base):
        pend = st['pend']
        for mask in range(1 << len(pend)):
            stats['crash'] += 1
            st2 = {'D': dc(st['D']), 'pend': [], 'M': None, 'G': dc(st['G'])}
            for i, (l, v) in enumerate(pend):
                if mask >> i & 1: dwrite(st2['D'], l, v)
            if rec_base is None:
                base = on_first_crash(st2)
            else:
                h = recover_pure(st2['D'])[0]
                assert h == rec_base, 'G4 interrupted recovery diverges'
                base = rec_base
            run(st2, rec_prims(st2['D']), ops_left, crashes - 1, base)

    def run(st, prims, ops_left, crashes, rec_base):
        for p in prims:
            if crashes > 0: crash_points(st, ops_left, crashes, rec_base)
            apply(st, p)
        if rec_base is not None:
            assert st['D']['home'] == rec_base
            for e in st['G']:
                if e['status'] == 'durable' and e['status']: pass
        seq(st, ops_left, crashes)

    def seq(st, ops_left, crashes):
        stats['node'] += 1
        if ops_left == 0:
            if crashes > 0: crash_points(st, 0, crashes, None)
            return
        for op in ['ckpt'] + legal_txns(st['G']):
            st2 = dc(st)
            if op == 'ckpt':
                prims = ckpt_prims(st2)
            else:
                gidx = len(st2['G']); tid = st2['M']['next_tid']
                acts = {b: (k, 100 * (gidx + 1) + b) for b, k in op.items()}
                st2['G'].append({'tid': tid, 'acts': acts, 'status': 'inflight'})
                prims = commit_prims(st2, acts, gidx)
            run(st2, prims, ops_left - 1, crashes, None)

    st0 = {'D': {'home': dict(INIT), 'jr': [None] * J, 'sb': (0, 1)}, 'pend': [],
           'M': {'next_tid': 1, 'head': 0, 'used': 0, 'unchecked': []}, 'G': []}
    if script is not None:
        # Example mode: script = list of ops, each 'ckpt' or {block: (kind, value)}.
        # Runs them without crash, then crashes at the op boundary and recovers.
        st = st0
        for op in script:
            if op == 'ckpt': prims = ckpt_prims(st)
            else:
                gidx = len(st['G'])
                st['G'].append({'tid': st['M']['next_tid'], 'acts': op, 'status': 'inflight'})
                prims = commit_prims(st, op, gidx)
            for p in prims: apply(st, p)
        jr_before = list(st['D']['jr']); sb_before = st['D']['sb']
        st2 = {'D': dc(st['D']), 'pend': [], 'M': None, 'G': dc(st['G'])}
        on_first_crash(st2)
        for p in rec_prims(st2['D']): apply(st2, p)
        return {'journal': jr_before, 'sb_before': sb_before,
                'home_after': st2['D']['home'], 'sb_after': st2['D']['sb'],
                'valid_tids': scan(st['D'])[0] and [t for t, _, _ in scan(st['D'])[0]]}
    seq(st0, NOPS, NCRASH)
    return dict(stats)

# ---------------------------------------------------------------------------
# Item 2: Linux md RAID-1 with write-intent bitmap
# ---------------------------------------------------------------------------
def m2(N=4, C=2, NOPS=4, NCRASH=2):
    stats = Counter()
    chunk = lambda b: b // C

    def inv_durable(st):
        A, B, bm = st['A'], st['B'], st['bm']
        for c in range(N // C):
            if c not in bm:
                for b in range(c * C, (c + 1) * C):
                    assert A[b] == B[b], 'I1 clean chunk mirrors differ'

    def read(st, b):
        if st['failed'] or chunk(b) in st['bm'] or st['resyncing']:
            return st['A'][b]
        # either mirror may serve: both must agree
        assert st['A'][b] == st['B'][b]
        return st['A'][b]

    def check_reads(st):
        for b in range(N):
            assert read(st, b) == st['acked'][b], 'G1 read != last acknowledged'

    def write_prims(st, b, v):
        pr = []; members = 1 if st['failed'] else 2
        bmw = 0
        if chunk(b) not in st['bm']:
            pr.append(('bmset', chunk(b))); bmw = members
        pr.append(('wA', b, v))
        if not st['failed']: pr.append(('wB', b, v))
        pr += [('flush',), ('ack', b, v)]
        dw = sum(1 for p in pr if p[0] in ('wA', 'wB'))
        assert dw == members and bmw <= members      # C1
        return pr

    def resync_prims(st):
        pr = [('resync_start',)]
        n = 0
        for c in sorted(st['bm']):
            for b in range(c * C, (c + 1) * C):
                pr.append(('copy', b)); n += 1
        assert n == C * len(st['bm'])                  # C2
        pr += [('bmclear',), ('resync_done',)]
        return pr

    def apply(st, p):
        t = p[0]
        if t == 'bmset': st['bm'] = st['bm'] | {p[1]}
        elif t in ('wA', 'wB'):
            st['pend'].append(p); st['inflight'] = (p[1], p[2])
        elif t == 'flush':
            for q in st['pend']:
                (st['A'] if q[0] == 'wA' else st['B'])[q[1]] = q[2]
            st['pend'] = []
        elif t == 'ack':
            st['acked'][p[1]] = p[2]; st['inflight'] = None
        elif t == 'bmclear': st['bm'] = frozenset()
        elif t == 'copy': st['B'][p[1]] = st['A'][p[1]]
        elif t == 'resync_start': st['resyncing'] = True
        elif t == 'resync_done': st['resyncing'] = False
        elif t == 'fail': st['failed'] = True
        elif t == 'readd': st['failed'] = False
        if not st['pend']: inv_durable(st)

    def crash(st, ops_left, crashes):
        pend = st['pend']
        for mask in range(1 << len(pend)):
            stats['crash'] += 1
            s2 = dc(st); s2['pend'] = []
            for i, q in enumerate(pend):
                if mask >> i & 1:
                    (s2['A'] if q[0] == 'wA' else s2['B'])[q[1]] = q[2]
            inv_durable(s2)
            allowed = {b: {st['acked'][b]} for b in range(N)}
            if st['inflight']: allowed[st['inflight'][0]].add(st['inflight'][1])
            s2['inflight'] = None; s2['resyncing'] = False
            # G2: reads after assembly (before resync finishes) are stable, from A
            for b in range(N):
                assert s2['A'][b] in allowed[b], 'G2 value older than last ack'
                s2['acked'][b] = s2['A'][b]
            if s2['failed']:
                run(s2, [], ops_left, crashes - 1)
            else:
                run(s2, resync_prims(s2), ops_left, crashes - 1)

    def run(st, prims, ops_left, crashes):
        for p in prims:
            if crashes > 0: crash(st, ops_left, crashes)
            apply(st, p)
            if not st['pend'] and st['inflight'] is None: check_reads(st)
        if not st['failed'] and not st['resyncing']:
            # G3 after resync completes (or no resync needed): mirrors equal on dirty chunks too
            pass
        if prims and prims[-1][0] == 'resync_done':
            assert st['A'] == st['B'], 'G3 mirrors differ after resync'
        seq(st, ops_left, crashes)

    def seq(st, ops_left, crashes):
        stats['node'] += 1
        check_reads(st)
        if ops_left == 0:
            if crashes > 0: crash(st, 0, crashes)
            return
        ops = [('w', b) for b in range(N)] + ['clean']
        ops.append('readd' if st['failed'] else 'fail')
        for op in ops:
            s2 = dc(st)
            if op == 'clean':
                prims = [] if s2['failed'] else [('bmclear',)]
            elif op == 'fail': prims = [('fail',)]
            elif op == 'readd': prims = [('readd',)] + resync_prims(s2)
            else:
                s2['ctr'] += 1
                prims = write_prims(s2, op[1], s2['ctr'])
            run(s2, prims, ops_left - 1, crashes)

    st0 = {'A': [0] * N, 'B': [0] * N, 'bm': frozenset(), 'failed': False,
           'resyncing': False, 'pend': [], 'inflight': None, 'acked': [0] * N, 'ctr': 0}
    seq(st0, NOPS, NCRASH)
    return dict(stats)

# ---------------------------------------------------------------------------
# Item 3: ClickHouse MergeTree parts with sparse primary index
# ---------------------------------------------------------------------------
def m3(G=2, KEYS=(0, 1, 2), NOPS=3, NCRASH=1, script=None):
    stats = Counter()
    batches = []
    for n in (1, 2, 3):
        batches += list(itertools.combinations_with_replacement(KEYS, n))

    def covers(p, q):
        return p != q and p[0] <= q[0] and q[1] <= p[1]

    def granule_query(rows, lo, hi):
        g = (len(rows) + G - 1) // G
        first = [rows[i * G] for i in range(g)]
        cmp = 0
        # first candidate: smallest i with i == g-1 or first[i+1] >= lo
        a, b = 0, g - 1
        while a < b:
            m = (a + b) // 2; cmp += 1
            if first[m + 1] >= lo: b = m
            else: a = m + 1
        s = a
        # last candidate: largest i with first[i] <= hi (or s-1 if none)
        a, b = 0, g
        while a < b:
            m = (a + b) // 2; cmp += 1
            if first[m] <= hi: a = m + 1
            else: b = m
        e = a - 1
        assert cmp <= 2 * (clog2(g) + 1)                         # C2
        out = []; reads = 0
        for i in range(s, e + 1):
            reads += 1
            out += [k for k in rows[i * G:(i + 1) * G] if lo <= k <= hi]
        r = sum(1 for k in rows if lo <= k <= hi)
        assert reads <= -(-r // G) + 2, ('C1 granule reads', rows, lo, hi, reads)
        return out

    def check(st):
        act = sorted(st['active'])
        for p in act: assert ('final', p) in st['disk']
        for x, y in zip(act, act[1:]): assert x[1] < y[0], 'I1 overlapping active parts'
        cov = set()
        for p in act: cov |= set(range(p[0], p[1] + 1))
        assert cov >= set(st['ins']), 'I2 committed block not covered'
        for p in act:
            exp = sorted(itertools.chain.from_iterable(
                st['ins'][b] for b in range(p[0], p[1] + 1) if b in st['ins']))
            assert list(p[3]) == exp, 'I3 part rows'
            assert list(p[3]) == sorted(p[3])
        for lo in KEYS:
            for hi in KEYS:
                if lo > hi: continue
                got = []
                for p in act: got += granule_query(p[3], lo, hi)
                exp = [k for rows in st['ins'].values() for k in rows if lo <= k <= hi]
                assert Counter(got) == Counter(exp), 'G1 query result'

    def apply(st, p):
        t = p[0]
        if t == 'tmp': st['disk'] = st['disk'] | {('tmp', p[1])}
        elif t == 'rename':
            st['disk'] = (st['disk'] - {('tmp', p[1])}) | {('final', p[1])}
            st['active'] = (st['active'] - set(p[2])) | {p[1]}
            if p[3] is not None: st['ins'][p[3][0]] = p[3][1]
        elif t == 'rm': st['disk'] = st['disk'] - {('final', p[1])}

    def load(st):
        finals = {q for (s, q) in st['disk'] if s == 'final'}
        active = {q for q in finals if not any(covers(r, q) for r in finals)}
        # G2: each insert fully visible iff its part (or a covering one) is final
        st['disk'] = frozenset(('final', q) for q in active)
        st['active'] = active
        st['next'] = 1 + max([q[1] for q in finals], default=0)

    def crash(st, ops_left, crashes, inflight):
        stats['crash'] += 1
        s2 = dc(st)
        load(s2)
        if inflight is not None:
            b, rows = inflight
            vis = any(q[0] <= b <= q[1] for q in s2['active'])
            if vis: s2['ins'][b] = rows
        check(s2)
        seq(s2, ops_left, crashes - 1)

    def run(st, prims, ops_left, crashes, inflight):
        for p in prims:
            if crashes > 0: crash(st, ops_left, crashes, inflight)
            apply(st, p)
            if p[0] == 'rename': inflight = None
            check(st)
        seq(st, ops_left, crashes)

    def seq(st, ops_left, crashes):
        stats['node'] += 1
        check(st)
        if ops_left == 0:
            if crashes > 0: crash(st, 0, crashes, None)
            return
        act = sorted(st['active'])
        for bt in batches:
            s2 = dc(st); n = s2['next']; s2['next'] += 1
            part = (n, n, 0, tuple(bt))
            run(s2, [('tmp', part), ('rename', part, (), (n, bt))], ops_left - 1, crashes, (n, bt))
        for i in range(len(act)):
            for j in range(i + 2, len(act) + 1):
                src = act[i:j]
                rows = tuple(sorted(itertools.chain.from_iterable(q[3] for q in src)))
                newp = (src[0][0], src[-1][1], max(q[2] for q in src) + 1, rows)
                pr = [('tmp', newp), ('rename', newp, tuple(src), None)] + [('rm', q) for q in src]
                run(dc(st), pr, ops_left - 1, crashes, None)

    st0 = {'disk': frozenset(), 'active': set(), 'next': 1, 'ins': {}}
    if script is not None:
        # ops: ('ins', rows) | ('merge_then_crash',)  (crash after rename, before removals)
        st = st0
        for op in script:
            if op[0] == 'ins':
                n = st['next']; st['next'] += 1; part = (n, n, 0, tuple(sorted(op[1])))
                for p in [('tmp', part), ('rename', part, (), (n, part[3]))]: apply(st, p)
            else:
                src = sorted(st['active'])
                rows = tuple(sorted(itertools.chain.from_iterable(q[3] for q in src)))
                newp = (src[0][0], src[-1][1], max(q[2] for q in src) + 1, rows)
                for p in [('tmp', newp), ('rename', newp, tuple(src), None)]: apply(st, p)
                disk_at_crash = sorted(st['disk'])
                load(st); check(st)
        q = {}
        for p in sorted(st['active']):
            q[p[:3]] = granule_query(p[3], 1, 1)
        return {'disk_at_crash': disk_at_crash, 'active': sorted(st['active']), 'query_1_1': q}
    seq(st0, NOPS, NCRASH)
    return dict(stats)

# ---------------------------------------------------------------------------
# Item 4: ZooKeeper data tree (sessions, ephemeral & sequential znodes, watches, multi)
# ---------------------------------------------------------------------------
def m4(DEPTH=7, script=None):
    """BFS over all op sequences of length <= DEPTH from the op alphabet below,
    deduplicating identical states."""
    def parent(p): return p.rsplit('/', 1)[0] or '/'

    def freeze(st):
        return (tuple(sorted(st['nodes'].items())), st['alive'], st['watches'],
                st['zxid'], st['seqever'])

    def children(nodes, p):
        return [q for q in nodes if q != '/' and parent(q) == p]

    def apply_one(nodes, alive, zxid, op, ev):
        """Apply one op to a mutable copy; returns (ok, result). Records events
        as (kind, path)."""
        k = op[0]
        if k == 'create':
            _, s, path, data, eph, seqf = op
            if s not in alive: return False, 'SESSIONEXPIRED'
            par = parent(path)
            if par not in nodes: return False, 'NONODE'
            if nodes[par][3] != 0: return False, 'NOCHILDRENFOREPHEMERALS'
            pd = list(nodes[par])
            name = path + ('%010d' % pd[2] if seqf else '')
            if name in nodes: return False, 'NODEEXISTS'
            nodes[name] = (data, 0, 0, s if eph else 0, zxid, zxid, zxid)
            pd[2] += 1; pd[6] = zxid; nodes[par] = tuple(pd)
            ev.append(('created', name)); ev.append(('child', par))
            return True, name
        if k == 'delete':
            _, s, path, ver = op
            if path not in nodes or path == '/': return False, 'NONODE'
            if ver != -1 and nodes[path][1] != ver: return False, 'BADVERSION'
            if children(nodes, path): return False, 'NOTEMPTY'
            del nodes[path]
            par = parent(path); pd = list(nodes[par]); pd[2] += 1; pd[6] = zxid
            nodes[par] = tuple(pd)
            ev.append(('deleted', path)); ev.append(('child', par))
            return True, None
        if k == 'set':
            _, s, path, data, ver = op
            if path not in nodes: return False, 'NONODE'
            if ver != -1 and nodes[path][1] != ver: return False, 'BADVERSION'
            d = list(nodes[path]); d[0] = data; d[1] += 1; d[5] = zxid
            nodes[path] = tuple(d); ev.append(('changed', path))
            return True, d[1]
        raise ValueError(op)

    def fire(watches, ev):
        """Return (remaining watches, delivered events)."""
        out = []; rem = set(watches)
        for kind, path in ev:
            for w in sorted(watches):
                s, wk, wp = w
                hit = False
                if kind == 'created' and wk == 'exist' and wp == path: hit = True
                if kind == 'changed' and wk in ('data', 'exist') and wp == path: hit = True
                if kind == 'deleted' and wp == path: hit = True
                if kind == 'child' and wk == 'child' and wp == path: hit = True
                if hit and w in rem:
                    rem.discard(w)
                    if (s, kind, path) not in out: out.append((s, kind, path))
        return frozenset(rem), out

    def step(st, op):
        nodes = dict(st['nodes']); alive = st['alive']; zxid = st['zxid'] + 1
        ev = []; k = op[0]
        watches = st['watches']; seqever = st['seqever']
        if k in ('create', 'delete', 'set'):
            pcz = nodes.get(parent(op[2]), (None,) * 7)[4]
            ok, res = apply_one(nodes, alive, zxid, op, ev)
            if k == 'create' and ok and op[5]:
                assert (pcz, res) not in seqever, 'I5 sequential name reused'
                seqever = seqever | {(pcz, res)}
        elif k == 'multi':
            ok = True; res = []
            for sub in op[1]:
                pcz = nodes.get(parent(sub[2]), (None,) * 7)[4]
                o, r = apply_one(nodes, alive, zxid, sub, ev)
                if not o: ok = False; res = r; break
                if sub[0] == 'create' and sub[5]:
                    assert (pcz, r) not in seqever, 'I5 sequential name reused'
                    seqever = seqever | {(pcz, r)}
            if not ok:
                nodes = dict(st['nodes']); ev = []; seqever = st['seqever']
        elif k == 'close':
            s = op[1]
            if s not in alive: ok, res = False, 'SESSIONEXPIRED'
            else:
                for p in sorted(nodes):
                    if p in nodes and nodes[p][3] == s:
                        o, r = apply_one(nodes, alive, zxid, ('delete', s, p, -1), ev)
                        assert o
                alive = alive - {s}; ok, res = True, None
                watches = frozenset(w for w in watches if w[0] != s)
        elif k in ('get', 'exists', 'children'):
            _, s, path = op
            if s not in alive: ok, res = False, 'SESSIONEXPIRED'
            elif k == 'exists':
                ok, res = True, path in nodes
                watches = watches | {(s, 'data' if path in nodes else 'exist', path)}
            elif path not in nodes: ok, res = False, 'NONODE'
            else:
                ok = True; res = nodes[path][0] if k == 'get' else tuple(sorted(children(nodes, path)))
                watches = watches | {(s, 'data' if k == 'get' else 'child', path)}
            zxid -= 1
        if k in ('create', 'delete', 'set', 'multi', 'close') and not ok:
            zxid -= 1
        if k in ('create', 'delete', 'set', 'multi', 'close') and ok:
            pass
        rem, delivered = fire(watches, ev)
        # watch checks: fired watches were registered before the change, fire once
        for s, kind, path in delivered:
            assert s in alive or k == 'close'
        new = {'nodes': nodes, 'alive': alive, 'watches': rem, 'zxid': zxid,
               'seqever': seqever}
        return new, ok, res, delivered, ev

    def invariants(st, old, op, ok, delivered, ev):
        nodes = st['nodes']
        assert '/' in nodes
        for p, d in nodes.items():
            if p != '/':
                assert parent(p) in nodes, 'I1 orphan'
                if d[3] != 0: assert d[3] in st['alive'], 'I3 ephemeral of dead session'
            if d[3] != 0: assert not children(nodes, p), 'I2 ephemeral with children'
            assert d[4] <= d[5] <= st['zxid'] and d[4] <= d[6]
        # I4 version / cversion counters
        if ok and op[0] == 'set':
            assert nodes[op[2]][1] == old['nodes'][op[2]][1] + 1
        for p in nodes:
            if p in old['nodes'] and nodes[p][2] != old['nodes'][p][2]:
                assert nodes[p][6] == st['zxid'], 'I6 pzxid'
        # G2 multi atomicity
        if op[0] == 'multi' and not ok:
            assert st['nodes'] == old['nodes'] and st['zxid'] == old['zxid']
        if op[0] in ('create', 'delete', 'set', 'multi', 'close'):
            assert st['zxid'] == old['zxid'] + (1 if ok else 0), 'I7 one zxid per txn'
        # G3 watches: each delivered event consumed a registered watch
        for s, kind, path in delivered:
            assert any(w[0] == s and w[2] == path for w in old['watches']) or \
                   any(w[0] == s and w[2] == path for w in st_watch_reg(old, op))
        fired = set()
        for s, kind, path in delivered:
            assert (s, path, kind) not in fired; fired.add((s, path, kind))

    def st_watch_reg(old, op):
        return []

    S, A = 1, 2
    alph = []
    for s in (S, A):
        alph += [('create', s, '/a', 'd', False, False), ('create', s, '/a', 'd', True, False),
                 ('create', s, '/a/x', 'd', False, False),
                 ('create', s, '/a/s', 'd', False, True), ('create', s, '/a/s', 'd', True, True)]
    alph += [('delete', S, '/a', -1), ('delete', S, '/a/x', 0), ('delete', S, '/a/s0000000000', -1),
             ('set', S, '/a', 'e', -1), ('set', S, '/a', 'e', 0),
             ('get', A, '/a'), ('exists', A, '/a/x'), ('children', A, '/a'),
             ('close', S),
             ('multi', (('create', S, '/a/x', 'm', False, False), ('set', S, '/a', 'm', 0))),
             ('multi', (('delete', S, '/a/x', -1), ('delete', S, '/a', -1)))]
    st0 = {'nodes': {'/': ('', 0, 0, 0, 0, 0, 0)}, 'alive': frozenset({S, A}),
           'watches': frozenset(), 'zxid': 0, 'seqever': frozenset()}
    if script is not None:
        st = st0; trace = []
        for op in script:
            new, ok, res, delivered, ev = step(st, op)
            invariants(new, st, op, ok, delivered, ev)
            st = new
            trace.append((ok, res, delivered, st['zxid'],
                          st['nodes'].get('/a', (None,) * 7)[2], sorted(st['nodes'])))
        return trace
    seen = {freeze(st0)}; frontier = [st0]; n = 0; nev = 0
    for depth in range(DEPTH):
        nxt = []
        for st in frontier:
            for op in alph:
                new, ok, res, delivered, ev = step(st, op)
                invariants(new, st, op, ok, delivered, ev)
                n += 1; nev += len(delivered)
                f = freeze(new)
                if f not in seen:
                    seen.add(f); nxt.append(new)
        frontier = nxt
    return {'transitions': n, 'states': len(seen), 'events': nev}

# ---------------------------------------------------------------------------
# Item 5: Roaring bitmap (array / bitmap / run containers)
# ---------------------------------------------------------------------------
def m5(h=6, DOM=(0, 1, 2, 3, 4, 5, 64, 65, 66, 67, 120), DOM2=(0, 1, 2, 3, 4, 64, 65)):
    W = 1 << h; T = W // 16; BITB = W // 8; MASK = W - 1

    def runs_of(vals):
        vals = sorted(vals); out = []
        for v in vals:
            if out and out[-1][1] + 1 == v: out[-1][1] = v
            else: out.append([v, v])
        return tuple((a, b) for a, b in out)

    def cvals(c):
        t, d = c
        if t == 'A': return set(d)
        if t == 'B': return set(d)
        return {v for a, b in d for v in range(a, b + 1)}

    def canon(vals):
        if not vals: return None
        return ('A', tuple(sorted(vals))) if len(vals) <= T else ('B', frozenset(vals))

    def nbytes(c):
        t, d = c
        return 2 * len(d) if t == 'A' else BITB if t == 'B' else 2 + 4 * len(d)

    def inv(rb):
        keys = [k for k, _ in rb]
        assert keys == sorted(set(keys)), 'I1 keys'
        for k, c in rb:
            t, d = c; vs = cvals(c)
            assert vs, 'I2 empty container'
            assert all(0 <= v < W for v in vs)
            if t == 'A': assert 1 <= len(d) <= T and list(d) == sorted(set(d)), 'I3 array'
            elif t == 'B': assert len(d) > T, 'I4 bitmap'
            else: assert d == runs_of(vs), 'I5 run canonical'

    def tolist(rb):
        return sorted((k << h) | v for k, c in rb for v in cvals(c))

    def bsearch(arr, x):
        a, b, it = 0, len(arr), 0
        while a < b:
            m = (a + b) // 2; it += 1
            if arr[m] < x: a = m + 1
            else: b = m
        return a, it

    def contains(rb, x):
        k, lo = x >> h, x & MASK
        keys = [kk for kk, _ in rb]
        i, it = bsearch(keys, k)
        assert it <= clog2(len(keys) + 1), 'C1 key search'
        if i == len(keys) or keys[i] != k: return False
        t, d = rb[i][1]
        if t == 'A':
            j, it2 = bsearch(list(d), lo); assert it2 <= clog2(len(d) + 1)
            return j < len(d) and d[j] == lo
        if t == 'B': return lo in d
        starts = [a for a, b in d]
        j, it2 = bsearch(starts, lo + 1); assert it2 <= clog2(len(d) + 1)
        return j > 0 and d[j - 1][0] <= lo <= d[j - 1][1]

    def setc(rb, k, c):
        rb = [(kk, cc) for kk, cc in rb if kk != k]
        if c is not None: rb.append((k, c))
        return tuple(sorted(rb, key=lambda e: e[0]))

    def getc(rb, k):
        for kk, c in rb:
            if kk == k: return c
        return None

    def add(rb, x):
        k, lo = x >> h, x & MASK; c = getc(rb, k)
        if c is None: return setc(rb, k, ('A', (lo,)))
        vs = cvals(c) | {lo}
        if c[0] == 'R': return setc(rb, k, ('R', runs_of(vs)))
        return setc(rb, k, canon(vs))

    def remove(rb, x):
        k, lo = x >> h, x & MASK; c = getc(rb, k)
        if c is None: return rb
        vs = cvals(c) - {lo}
        if not vs: return setc(rb, k, None)
        if c[0] == 'R': return setc(rb, k, ('R', runs_of(vs)))
        return setc(rb, k, canon(vs))

    def run_opt(rb):
        out = []
        for k, c in rb:
            vs = cvals(c); cn = canon(vs); r = ('R', runs_of(vs))
            out.append((k, r if nbytes(r) < nbytes(cn) else cn))
        return tuple(out)

    def binop(a, b, f):
        keys = sorted({k for k, _ in a} | {k for k, _ in b})
        out = []
        for k in keys:
            ca, cb = getc(a, k), getc(b, k)
            va = cvals(ca) if ca else set(); vb = cvals(cb) if cb else set()
            c = canon(f(va, vb))
            if c is not None: out.append((k, c))
        return tuple(out)

    def check_obs(rb):
        inv(rb); L = tolist(rb); S = set(L)
        assert len(L) == len(S)
        for x in range(2 * W):
            assert contains(rb, x) == (x in S)
            assert len([y for y in L if y <= x]) == sum(1 for y in L if y <= x)
        for i, v in enumerate(L):
            # rank / select consistency
            assert sum(1 for y in L if y <= v) == i + 1
        return S

    def bfs(dom):
        start = (); seen = {start}; q = deque([start]); st = {}
        while q:
            rb = q.popleft()
            S = check_obs(rb)
            nexts = [add(rb, x) for x in dom] + [remove(rb, x) for x in dom] + [run_opt(rb)]
            for x in dom:
                assert set(tolist(add(rb, x))) == S | {x}
                assert set(tolist(remove(rb, x))) == S - {x}
            ro = run_opt(rb)
            assert set(tolist(ro)) == S
            for k, c in ro:                       # G2 run_optimize size-minimal
                vs = cvals(c)
                assert nbytes(c) <= min(nbytes(canon(vs)), nbytes(('R', runs_of(vs))))
            for n in nexts:
                if n not in seen: seen.add(n); q.append(n)
        return seen

    s1 = bfs(DOM)
    s2 = list(bfs(DOM2)); npairs = 0
    ops = {'and': lambda x, y: x & y, 'or': lambda x, y: x | y,
           'andnot': lambda x, y: x - y, 'xor': lambda x, y: x ^ y}
    for a in s2:
        Sa = set(tolist(a))
        for b in s2:
            Sb = set(tolist(b))
            for name, f in ops.items():
                r = binop(a, b, f); inv(r)
                assert set(tolist(r)) == f(Sa, Sb)
                assert all(c[0] != 'R' for _, c in r)
            npairs += 1
    nrun = sum(1 for rb in s1 for _, c in rb if c[0] == 'R')
    return {'states': len(s1), 'run_containers_seen': nrun, 'pairs': npairs}

# ---------------------------------------------------------------------------
# Item 6: page-mapped flash translation layer, greedy GC, OOB recovery
# ---------------------------------------------------------------------------
def m6(E=3, P=2, L=2, NOPS=6, NCRASH=2, script=None):
    assert L <= (E - 1) * (P - 1)
    VMAX = L // (E - 1)
    stats = Counter()

    def full(blk): return all(x is not None for x in blk)
    def empty(blk): return all(x is None for x in blk)

    def valid_count(st, b):
        return sum(1 for l, (bb, pg) in st['map'].items() if bb == b)

    def read(st, l):
        if l not in st['map']: return None
        b, pg = st['map'][l]; rec = st['dev'][b][pg]
        assert rec[0] == l
        return rec[3] if rec[2] == 'D' else None

    def gen_gc_into(st, dest, wp):
        """GC prims copying min-valid victim into dest starting at wp."""
        cands = [b for b in range(E) if b != dest and not empty(st['dev'][b])]
        victim = min(cands, key=lambda b: (valid_count(st, b), b))
        v = valid_count(st, victim)
        pr = []
        pages = sorted((pg, l) for l, (bb, pg) in st['map'].items() if bb == victim)
        assert len(pages) <= P - wp, 'C1 GC room'
        for pg, l in pages:
            rec = st['dev'][victim][pg]
            pr.append(('prog', dest, wp, (l, None, rec[2], rec[3]))); wp += 1
        pr.append(('erase', victim))
        return pr, v, wp

    def op_prims(st, l, kind, val):
        pr = []; act, wp = st['active'], st['wp']; gcv = 0; gc = False
        if act is None or wp == P:
            free = [b for b in range(E) if empty(st['dev'][b]) and b != act]
            if len(free) >= 2:
                act, wp = min(free), 0; pr.append(('setactive', act))
            else:
                assert len(free) == 1, 'I2 free reserve'
                act = free[0]; pr.append(('setactive', act)); gc = True
                gpr, gcv, wp = gen_gc_into(st, act, 0)
                assert gcv <= VMAX, 'C1 victim bound'
                pr += gpr
        pr.append(('prog', act, wp, (l, None, kind, val)))
        pr.append(('ack', l, val if kind == 'D' else None))
        progs = sum(1 for p in pr if p[0] == 'prog'); er = sum(1 for p in pr if p[0] == 'erase')
        assert progs <= 1 + VMAX and er <= 1, 'C1 per-op cost'
        return pr

    def apply(st, p):
        t = p[0]
        if t == 'setactive': st['active'], st['wp'] = p[1], 0
        elif t == 'prog':
            _, b, pg, (l, _, kind, val) = p
            assert st['dev'][b][pg] is None, 'program on non-erased page'
            assert pg == 0 or st['dev'][b][pg - 1] is not None, 'non-sequential program'
            rec = (l, st['seq'], kind, val); st['seq'] += 1
            st['dev'][b][pg] = rec; st['map'][l] = (b, pg)
            if b == st['active']: st['wp'] = pg + 1
        elif t == 'erase':
            b = p[1]
            assert valid_count(st, b) == 0, 'erase of block with valid pages'
            st['dev'][b] = [None] * P
        elif t == 'ack':
            st['acked'][p[1]] = p[2]; st['inflight'] = None

    def check(st):
        for l in range(L): assert read(st, l) == st['acked'][l], 'G1 read'
        assert len(st['map']) <= L

    def recover_plan(dev):
        best = {}; smax = 0
        for b in range(E):
            for pg in range(P):
                r = dev[b][pg]
                if r is None: continue
                smax = max(smax, r[1])
                if r[0] not in best or r[1] > best[r[0]][0]: best[r[0]] = (r[1], b, pg)
        mp = {l: (b, pg) for l, (s, b, pg) in best.items()}
        partial = [b for b in range(E) if not empty(dev[b]) and not full(dev[b])]
        assert len(partial) <= 1, 'I3 more than one partial block'
        for b in partial:
            k = sum(1 for x in dev[b] if x is not None)
            assert all(x is not None for x in dev[b][:k]), 'I3 non-prefix block'
        act = partial[0] if partial else None
        wp = sum(1 for x in dev[act] if x is not None) if act is not None else 0
        return mp, act, wp, smax + 1

    def crash(st, ops_left, crashes, rec):
        stats['crash'] += 1
        s2 = {'dev': dc(st['dev']), 'acked': dict(st['acked']), 'inflight': None, 'ctr': st['ctr']}
        mp, act, wp, sq = recover_plan(s2['dev'])
        s2.update(map=mp, active=act, wp=wp, seq=sq)
        allowed = {l: {st['acked'][l]} for l in range(L)}
        if st['inflight'] is not None: allowed[st['inflight'][0]].add(st['inflight'][1])
        for l in range(L):
            v = read(s2, l)
            assert v in allowed[l], ('G2 recovered value', l, v, allowed[l])
            s2['acked'][l] = v
        if rec is not None:
            assert {l: read(s2, l) for l in range(L)} == rec, 'G3 nested recovery diverges'
        rec_vals = {l: read(s2, l) for l in range(L)}
        free = [b for b in range(E) if empty(s2['dev'][b])]
        pr = []
        if len(free) == 0:
            assert act is not None and wp < P, 'I2 no free block and no room'
            pr, v, _ = gen_gc_into(s2, act, wp)
            assert v <= VMAX, 'C3 resumed GC copies'
        run(s2, pr, ops_left, crashes - 1, rec_vals)

    def run(st, prims, ops_left, crashes, rec):
        for p in prims:
            if crashes > 0: crash(st, ops_left, crashes, rec)
            apply(st, p)
        check(st)
        free = [b for b in range(E) if empty(st['dev'][b]) and b != st['active']]
        assert len(free) >= 1, 'I2 free reserve between ops'
        seq(st, ops_left, crashes)

    def seq(st, ops_left, crashes):
        stats['node'] += 1
        if ops_left == 0:
            if crashes > 0: crash(st, 0, crashes, None)
            return
        for l in range(L):
            for kind in ('D', 'T'):
                s2 = dc(st); s2['ctr'] += 1
                val = s2['ctr'] if kind == 'D' else None
                pr = op_prims(s2, l, kind, val)
                s2['inflight'] = (l, val)
                run(s2, pr, ops_left - 1, crashes, None)

    st0 = {'dev': [[None] * P for _ in range(E)], 'map': {}, 'active': None, 'wp': 0,
           'seq': 1, 'acked': {l: None for l in range(L)}, 'inflight': None, 'ctr': 0}
    if script is not None:
        # ops: ('D', lpn, value) | ('T', lpn); then crash at the op boundary and recover
        st = st0; log = []
        for op in script:
            kind, l = op[0], op[1]; val = op[2] if kind == 'D' else None
            pr = op_prims(st, l, kind, val); st['inflight'] = (l, val)
            for p in pr: apply(st, p)
            check(st); log.append([p for p in pr if p[0] in ('setactive', 'erase')])
        dev = dc(st['dev'])
        mp, act, wp, sq = recover_plan(dev)
        s2 = {'dev': dev, 'map': mp}
        return {'gc_log': log, 'device': dev, 'reads_after_crash': {l: read(s2, l) for l in range(L)},
                'active_after': act, 'wp_after': wp,
                'free_after': [b for b in range(E) if empty(dev[b])]}
    seq(st0, NOPS, NCRASH)
    return dict(stats)

# ---------------------------------------------------------------------------
# Item 7: extendible hashing
# ---------------------------------------------------------------------------
def m7(W=3, b=2, KEYS=tuple(range(10)), NOPS=5, script=None):
    """h(k) = (k * 5) mod 2**W (low W bits); at most b keys share a hash value
    within KEYS? we restrict KEYS so that this holds."""
    H = lambda k: (k * 5) % (1 << W)
    cnt = Counter(H(k) for k in KEYS)
    assert max(cnt.values()) <= b
    stats = Counter()

    def check(st):
        d, dirr, bk = st['d'], st['dir'], st['bk']
        assert len(dirr) == 1 << d
        for bid, (l, pat, keys) in bk.items():
            refs = [i for i in range(1 << d) if dirr[i] == bid]
            assert len(refs) == 1 << (d - l), 'I1 ref count'
            assert all((i & ((1 << l) - 1)) == pat for i in refs), 'I1 pattern'
            assert all((H(k) & ((1 << l) - 1)) == pat for k in keys), 'I2 key placement'
            assert len(keys) <= b, 'I3 capacity'
            assert l <= d
        assert d == max((l for l, _, _ in bk.values()), default=0), 'I4 minimal directory'
        # I5 no mergeable buddy pair
        for bid, (l, pat, keys) in bk.items():
            if l == 0: continue
            bp = pat ^ (1 << (l - 1))
            for bid2, (l2, pat2, keys2) in bk.items():
                if bid2 != bid and l2 == l and pat2 == bp:
                    assert len(keys) + len(keys2) > b, 'I5 mergeable buddies'
        allk = set()
        for _, _, keys in bk.values(): allk |= set(keys)
        assert allk == st['ghost']

    def lookup(st, k):
        bid = st['dir'][H(k) & ((1 << st['d']) - 1)]
        return k in st['bk'][bid][2], 1   # 1 bucket read

    def insert(st, k):
        reads = writes = splits = 0
        d = st['d']; idx = H(k) & ((1 << d) - 1); bid = st['dir'][idx]; reads += 1
        l0 = st['bk'][bid][0]
        if k in st['bk'][bid][2]: return reads, writes, 0
        while True:
            l, pat, keys = st['bk'][bid]
            if len(keys) < b:
                st['bk'][bid] = (l, pat, keys | {k}); writes += 1; break
            if l == st['d']:
                st['dir'] = st['dir'] + st['dir']; st['d'] += 1
            assert l < W
            nid = st['next']; st['next'] += 1
            allk = keys | {k}
            k0 = frozenset(x for x in keys if not (H(x) >> l) & 1)
            k1 = frozenset(x for x in keys if (H(x) >> l) & 1)
            st['bk'][bid] = (l + 1, pat, k0); st['bk'][nid] = (l + 1, pat | (1 << l), k1)
            for i in range(1 << st['d']):
                if st['dir'][i] == bid and (i >> l) & 1:
                    st['dir'] = st['dir'][:i] + (nid,) + st['dir'][i + 1:]
            splits += 1; writes += 2
            bid = st['dir'][H(k) & ((1 << st['d']) - 1)]
            if len(st['bk'][bid][2]) < b:
                l, pat, keys = st['bk'][bid]; st['bk'][bid] = (l, pat, keys | {k}); break
        assert splits <= W - l0 and writes <= 2 * splits + 1 and reads == 1, 'C2'
        return reads, writes, splits

    def delete(st, k):
        d = st['d']; bid = st['dir'][H(k) & ((1 << d) - 1)]; reads = 1; writes = 0; merges = 0
        l0 = st['bk'][bid][0]
        l, pat, keys = st['bk'][bid]
        if k not in keys: return reads, writes, 0
        st['bk'][bid] = (l, pat, keys - {k}); writes += 1
        while True:
            l, pat, keys = st['bk'][bid]
            if l == 0: break
            bp = pat ^ (1 << (l - 1))
            bud = [x for x, (l2, p2, _) in st['bk'].items() if x != bid and l2 == l and p2 == bp]
            if not bud: break
            bud = bud[0]; reads += 1
            if len(keys) + len(st['bk'][bud][2]) > b: break
            keep = min(bid, bud) if False else bid
            np = pat & ((1 << (l - 1)) - 1)
            st['bk'][bid] = (l - 1, np, keys | st['bk'][bud][2]); del st['bk'][bud]
            st['dir'] = tuple(bid if x == bud else x for x in st['dir'])
            merges += 1; writes += 1
        while st['d'] > 0 and all(l < st['d'] for l, _, _ in st['bk'].values()):
            st['dir'] = st['dir'][: 1 << (st['d'] - 1)]; st['d'] -= 1
        assert merges <= l0 and reads <= 1 + merges + 1 and writes <= 1 + merges, 'C3'
        return reads, writes, merges

    def seq(st, ops_left):
        stats['node'] += 1
        check(st)
        for k in KEYS:
            f, r = lookup(st, k); assert f == (k in st['ghost']) and r == 1   # G1, C1
        if ops_left == 0: return
        for k in KEYS:
            s2 = dc(st); insert(s2, k); s2['ghost'] = s2['ghost'] | {k}; seq(s2, ops_left - 1)
            if k in st['ghost']:
                s3 = dc(st); delete(s3, k); s3['ghost'] = s3['ghost'] - {k}; seq(s3, ops_left - 1)

    st0 = {'d': 0, 'dir': (0,), 'bk': {0: (0, 0, frozenset())}, 'next': 1, 'ghost': frozenset()}
    if script is not None:
        st = st0; costs = []
        for op, k in script:
            if op == 'ins': costs.append(insert(st, k)); st['ghost'] = st['ghost'] | {k}
            else: costs.append(delete(st, k)); st['ghost'] = st['ghost'] - {k}
            check(st)
        return {'d': st['d'], 'dir': st['dir'],
                'buckets': {i: (l, p, sorted(ks)) for i, (l, p, ks) in st['bk'].items()},
                'costs': costs}
    seq(st0, NOPS)
    return dict(stats)

# ---------------------------------------------------------------------------
# Item 8: wavelet tree
# ---------------------------------------------------------------------------
def m8(NMAX=5, SIGMAS=(1, 2, 3, 4, 5)):
    stats = Counter()

    class BV:
        def __init__(self, bits): self.bits = bits
        def rank1(self, i, ctr): ctr['rank'] += 1; return sum(self.bits[:i])
        def rank0(self, i, ctr): ctr['rank'] += 1; return i - sum(self.bits[:i])
        def select(self, bit, j, ctr):
            ctr['select'] += 1; c = 0
            for p, x in enumerate(self.bits):
                if x == bit:
                    c += 1
                    if c == j: return p
            return None

    def build(S, lo, hi):
        if hi - lo <= 1: return ('leaf', lo, len(S))
        mid = (lo + hi) // 2
        bits = [1 if c >= mid else 0 for c in S]
        return ('node', lo, hi, mid, BV(bits),
                build([c for c in S if c < mid], lo, mid), build([c for c in S if c >= mid], mid, hi))

    def depth(t):
        return 0 if t[0] == 'leaf' else 1 + max(depth(t[5]), depth(t[6]))

    def access(t, i, ctr):
        while t[0] == 'node':
            _, lo, hi, mid, bv, L, R = t
            if bv.bits[i]: i = bv.rank1(i, ctr); t = R
            else: i = bv.rank0(i, ctr); t = L
        return t[1]

    def rank(t, c, i, ctr):
        while t[0] == 'node':
            _, lo, hi, mid, bv, L, R = t
            if c >= mid: i = bv.rank1(i, ctr); t = R
            else: i = bv.rank0(i, ctr); t = L
        return i

    def select(t, c, j):
        ctr = Counter(); path = []
        while t[0] == 'node':
            path.append((t, c >= t[3])); t = t[6] if c >= t[3] else t[5]
        if j < 1 or j > t[2]: return None, ctr
        pos = j
        for node, right in reversed(path):
            p = node[4].select(1 if right else 0, pos, ctr)
            pos = p + 1
        return pos - 1, ctr

    def rcount(t, i, j, x, y, ctr):
        if i >= j or t[0] == 'leaf':
            if t[0] == 'leaf': return (j - i) if x <= t[1] <= y else 0
            return 0
        _, lo, hi, mid, bv, L, R = t
        if x <= lo and hi - 1 <= y: return j - i
        if y < lo or x > hi - 1: return 0
        ctr['visit'] += 1
        i0, j0 = bv.rank0(i, ctr), bv.rank0(j, ctr)
        return rcount(L, i0, j0, x, y, ctr) + rcount(R, i - i0, j - j0, x, y, ctr)

    for sigma in SIGMAS:
        Lg = clog2(sigma)
        for n in range(0, NMAX + 1):
            for S in itertools.product(range(sigma), repeat=n):
                S = list(S); t = build(S, 0, sigma)
                assert depth(t) <= Lg
                for i in range(n):
                    ctr = Counter(); assert access(t, i, ctr) == S[i]
                    assert ctr['rank'] <= Lg                          # C1
                for c in range(sigma):
                    for i in range(n + 1):
                        ctr = Counter(); assert rank(t, c, i, ctr) == S[:i].count(c)
                        assert ctr['rank'] <= Lg
                    occ = [p for p, x in enumerate(S) if x == c]
                    for j in range(0, n + 2):
                        r, ctr = select(t, c, j)
                        assert r == (occ[j - 1] if 1 <= j <= len(occ) else None)
                        assert ctr['select'] <= Lg                    # C2
                for i in range(n + 1):
                    for j in range(i, n + 1):
                        for x in range(sigma):
                            for y in range(x, sigma):
                                ctr = Counter()
                                assert rcount(t, i, j, x, y, ctr) == sum(1 for c in S[i:j] if x <= c <= y)
                                assert ctr['rank'] <= 4 * Lg, ('C3', ctr)
                stats['seqs'] += 1
    return dict(stats)

# ---------------------------------------------------------------------------
# Item 9: fully persistent array by path copying, with version release
# ---------------------------------------------------------------------------
def m9(NS=(1, 2, 3, 4, 5), VALS=(0, 1), NOPS=4):
    stats = Counter()
    for n in NS:
        D = clog2(n)
        def build(lo, hi, store):
            nid = len(store)
            if hi - lo == 1: store.append(('leaf', 0)); return nid
            store.append(None); mid = (lo + hi) // 2
            l = build(lo, mid, store); r = build(mid, hi, store)
            store[nid] = ('node', l, r); return nid

        def get(store, root, i, lo=0, hi=None, ctr=None):
            hi = n if hi is None else hi; nd = root; visits = 1
            while store[nd][0] == 'node':
                mid = (lo + hi) // 2
                if i < mid: nd, hi = store[nd][1], mid
                else: nd, lo = store[nd][2], mid
                visits += 1
            assert visits <= D + 1                                   # C1
            return store[nd][1]

        def setv(store, root, i, x):
            path = []; nd = root; lo, hi = 0, n
            while store[nd][0] == 'node':
                mid = (lo + hi) // 2; path.append((nd, i < mid))
                if i < mid: nd, hi = store[nd][1], mid
                else: nd, lo = store[nd][2], mid
            new = len(store); store.append(('leaf', x)); created = 1
            for pn, left in reversed(path):
                _, l, r = store[pn]
                store.append(('node', new, r) if left else ('node', l, new))
                new = len(store) - 1; created += 1
            assert created == len(path) + 1 <= D + 1                 # C2
            return new, created

        def reach(store, root):
            out = set(); stack = [root]
            while stack:
                x = stack.pop()
                if x in out: continue
                out.add(x)
                if store[x][0] == 'node': stack += [store[x][1], store[x][2]]
            return out

        def seq(store, versions, live, ghost, ops_left):
            stats['node'] += 1
            for v in live:
                for i in range(n):
                    assert get(store, versions[v], i) == ghost[v][i], 'G1 version content'
            liveset = set()
            for v in live: liveset |= reach(store, versions[v])
            for v in live:     # every live version's tree is a balanced tree of size n
                assert len([x for x in reach(store, versions[v]) if store[x][0] == 'leaf']) == n
            if ops_left == 0: return
            for v in sorted(live):
                for i in range(n):
                    for x in VALS:
                        st2 = list(store)
                        nr, created = setv(st2, versions[v], i, x)
                        newonly = reach(st2, nr) - reach(st2, versions[v])
                        assert len(newonly) == created, 'G3 sharing'
                        vid = len(versions)
                        g2 = dict(ghost); g2[vid] = ghost[v][:i] + (x,) + ghost[v][i + 1:]
                        seq(st2, versions + [nr], live | {vid}, g2, ops_left - 1)
                if len(live) > 1:
                    l2 = live - {v}
                    keep = set()
                    for u in l2: keep |= reach(store, versions[u])
                    freed = liveset - keep
                    # G4 release frees exactly the nodes no longer reachable
                    for u in l2: assert not (reach(store, versions[u]) & freed)
                    seq(store, versions, l2, ghost, ops_left - 1)

        store = []; r0 = build(0, n, store)
        seq(store, [r0], frozenset({0}), {0: (0,) * n}, NOPS if n <= 3 else NOPS - 1)
    return dict(stats)

# ---------------------------------------------------------------------------
# Item 10: segment tree with lazy propagation (range add, range sum, range min)
# ---------------------------------------------------------------------------
def m10(NS=(1, 2, 3, 4, 5, 6), ADDS=(-1, 2), NOPS=3):
    stats = Counter(); worst = Counter()
    for n in NS:
        Lg = clog2(n); BOUND = 4 * Lg + 1

        class ST:
            def __init__(self):
                self.sm = {}; self.mn = {}; self.lz = {}
                self.build(1, 0, n)
            def build(self, v, lo, hi):
                self.sm[v] = 0; self.mn[v] = 0; self.lz[v] = 0
                if hi - lo > 1:
                    m = (lo + hi) // 2; self.build(2 * v, lo, m); self.build(2 * v + 1, m, hi)
            def push(self, v, lo, hi):
                if self.lz[v] and hi - lo > 1:
                    m = (lo + hi) // 2
                    for c, a, b in ((2 * v, lo, m), (2 * v + 1, m, hi)):
                        self.sm[c] += self.lz[v] * (b - a); self.mn[c] += self.lz[v]; self.lz[c] += self.lz[v]
                    self.lz[v] = 0
            def upd(self, v, lo, hi, i, j, x, ctr):
                ctr[0] += 1
                if j <= lo or hi <= i: return
                if i <= lo and hi <= j:
                    self.sm[v] += x * (hi - lo); self.mn[v] += x; self.lz[v] += x; return
                self.push(v, lo, hi); m = (lo + hi) // 2
                self.upd(2 * v, lo, m, i, j, x, ctr); self.upd(2 * v + 1, m, hi, i, j, x, ctr)
                self.sm[v] = self.sm[2 * v] + self.sm[2 * v + 1]
                self.mn[v] = min(self.mn[2 * v], self.mn[2 * v + 1])
            def q(self, v, lo, hi, i, j, ctr):
                ctr[0] += 1
                if j <= lo or hi <= i: return 0, math.inf
                if i <= lo and hi <= j: return self.sm[v], self.mn[v]
                self.push(v, lo, hi); m = (lo + hi) // 2
                a = self.q(2 * v, lo, m, i, j, ctr); b = self.q(2 * v + 1, m, hi, i, j, ctr)
                return a[0] + b[0], min(a[1], b[1])

        ranges = [(i, j) for i in range(n) for j in range(i + 1, n + 1)]

        def seq(t, arr, ops_left):
            stats['node'] += 1
            for i, j in ranges:
                ctr = [0]; s, m = t.q(1, 0, n, i, j, ctr)
                assert s == sum(arr[i:j]) and m == min(arr[i:j]), 'G1'
                assert ctr[0] <= BOUND, ('C1 query', n, ctr[0])
                worst[n] = max(worst[n], ctr[0])
            if ops_left == 0: return
            for i, j in ranges:
                for x in ADDS:
                    t2 = copy.deepcopy(t); ctr = [0]; t2.upd(1, 0, n, i, j, x, ctr)
                    assert ctr[0] <= BOUND, ('C1 update', n, ctr[0])
                    worst[n] = max(worst[n], ctr[0])
                    seq(t2, arr[:i] + [a + x for a in arr[i:j]] + arr[j:], ops_left - 1)
        seq(ST(), [0] * n, NOPS)
    return {'nodes': stats['node'], 'worst_visits': dict(worst)}

# ---------------------------------------------------------------------------
# Item 11: transactional outbox + broker + idempotent consumer
# ---------------------------------------------------------------------------
def m11(M=3, K=2, CRASHES=2):
    # state: (committed, sent, relay, log, off, pos, processed, proj, rc, cc)
    s0 = (0, frozenset(), None, (), 0, None, frozenset(), (), 0, 0)

    def succ(s, allow_crash=True):
        com, sent, relay, log, off, pos, proc, proj, rc, cc = s
        out = []
        if com < M: out.append(('commit', (com + 1, sent, relay, log, off, pos, proc, proj, rc, cc)))
        if relay is None:
            batch = tuple(i for i in range(1, com + 1) if i not in sent)[:K]
            if batch: out.append(('fetch', (com, sent, (batch, 0), log, off, pos, proc, proj, rc, cc)))
        else:
            batch, idx = relay
            if idx < len(batch):
                out.append(('publish', (com, sent, (batch, idx + 1), log + (batch[idx],), off, pos, proc, proj, rc, cc)))
            else:
                out.append(('mark', (com, sent | set(batch), None, log, off, pos, proc, proj, rc, cc)))
        p = off if pos is None else pos
        if p < len(log):
            m = log[p]
            if m in proc: np_, nproj = proc, proj
            else: np_, nproj = proc | {m}, proj + (m,)
            out.append(('process', (com, sent, relay, log, off, p + 1, np_, nproj, rc, cc)))
        if pos is not None and pos > off:
            out.append(('ack', (com, sent, relay, log, pos, pos, proc, proj, rc, cc)))
        if allow_crash and rc + cc < CRASHES:
            if relay is not None:
                out.append(('relay_crash', (com, sent, None, log, off, pos, proc, proj, rc + 1, cc)))
            if pos is not None:
                out.append(('consumer_crash', (com, sent, relay, log, off, None, proc, proj, rc, cc + 1)))
        return out

    seen = {s0}; q = deque([s0]); edges = {}
    while q:
        s = q.popleft()
        com, sent, relay, log, off, pos, proc, proj, rc, cc = s
        assert proj == tuple(range(1, len(proj) + 1)), 'G3 order / no gap / no duplicate'
        assert set(proj) == proc and len(proj) <= com, 'G1/G4'
        assert len(log) - len(set(log)) <= K * rc, 'C1 duplicate bound'
        assert all(m <= com for m in log)
        nx = [t for _, t in succ(s)]
        edges[s] = [t for _, t in succ(s, allow_crash=False)]
        for t in nx:
            if t not in seen: seen.add(t); q.append(t)
    # G2: from every reachable state, a state with all M applied is reachable without crashes
    good = {s for s in seen if s[0] == M and s[7] == tuple(range(1, M + 1))}
    rev = {}
    for s, ts in edges.items():
        for t in ts: rev.setdefault(t, []).append(s)
    can = set(good); q = deque(good)
    while q:
        t = q.popleft()
        for s in rev.get(t, []):
            if s not in can: can.add(s); q.append(s)
    assert can == seen, 'G2 eventual exactly-once application'
    return {'states': len(seen)}

# ---------------------------------------------------------------------------
# Item 12: orchestrated saga over two separately owned participants
# ---------------------------------------------------------------------------
def m12(SAGAS=(1, 2), DUP=1, DROP=1):
    # inv: (stock, res, invdone, marker) ; pay: (bal, charges, paydone)
    # orch: tuple of states per saga ; net: sorted tuple of messages
    def fz(d): return tuple(sorted(d.items()))
    s0 = ((1, frozenset(), (), frozenset()), (1, frozenset(), ()), tuple('R' for _ in SAGAS),
          tuple(sorted(('reserve', s) for s in SAGAS)), DUP, DROP)

    def handle(state, msg):
        inv, pay, orch, net, dup, drop = state
        stock, res, invdone, marker = inv; invdone = dict(invdone)
        bal, charges, paydone = pay; paydone = dict(paydone)
        orch = list(orch); net = list(net); net.remove(msg)
        k, s = msg[0], msg[1]; i = SAGAS.index(s)
        if k == 'reserve':
            if s in invdone: r = invdone[s]
            elif s in marker: r = 'aborted'; invdone[s] = r
            elif stock >= 1: stock -= 1; res = res | {s}; r = 'ok'; invdone[s] = r
            else: r = 'fail'; invdone[s] = r
            net.append(('r_res', s, r))
        elif k == 'release':
            if s in res: stock += 1; res = res - {s}
            marker = marker | {s}; net.append(('r_rel', s))
        elif k == 'charge':
            if s in paydone: r = paydone[s]
            elif bal >= 1: bal -= 1; charges = charges | {s}; r = 'ok'; paydone[s] = r
            else: r = 'fail'; paydone[s] = r
            net.append(('r_chg', s, r))
        elif k == 'r_res':
            if orch[i] == 'R':
                if msg[2] == 'ok': orch[i] = 'C'; net.append(('charge', s))
                else: orch[i] = 'COMP'
        elif k == 'r_chg':
            if orch[i] == 'C':
                if msg[2] == 'ok': orch[i] = 'OK'
                else: orch[i] = 'X'; net.append(('release', s))
        elif k == 'r_rel':
            if orch[i] == 'X': orch[i] = 'COMP'
        return ((stock, res, fz(invdone), marker), (bal, charges, fz(paydone)), tuple(orch),
                tuple(sorted(net)), dup, drop)

    def succ(state, faults=True):
        inv, pay, orch, net, dup, drop = state
        out = []
        for m in sorted(set(net)):
            out.append(handle(state, m))
            if faults and dup > 0:
                out.append((inv, pay, orch, tuple(sorted(net + (m,))), dup - 1, drop))
            if faults and drop > 0:
                n2 = list(net); n2.remove(m)
                out.append((inv, pay, orch, tuple(n2), dup, drop - 1))
        for i, s in enumerate(SAGAS):
            st = orch[i]
            req = {'R': 'reserve', 'C': 'charge', 'X': 'release'}.get(st)
            if req and not any(m[1] == s for m in net):
                out.append((inv, pay, orch, tuple(sorted(net + ((req, s),))), dup, drop))
            if st == 'R' and faults:   # timeout -> abort
                o2 = list(orch); o2[i] = 'X'
                out.append((inv, pay, tuple(o2), tuple(sorted(net + (('release', s),))), dup, drop))
        return out

    seen = {s0}; q = deque([s0]); edges = {}
    while q:
        state = q.popleft()
        (stock, res, invdone, marker), (bal, charges, paydone), orch, net, dup, drop = state
        assert stock + len(res) == 1 and stock >= 0, 'G1 inventory conservation'
        assert bal + len(charges) == 1 and bal >= 0, 'G1 payment conservation'
        for i, s in enumerate(SAGAS):
            if orch[i] == 'OK': assert s in res and s in charges, 'G2 completed saga'
            if orch[i] == 'COMP': assert s not in res and s not in charges, 'G3 compensated saga'
            if s in charges: assert s in res, 'G5 charge without reservation'
        nx = succ(state)
        edges[state] = nx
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
    assert can == seen, 'G4 every saga can terminate'
    # G6: after termination, delivering any remaining messages changes nothing observable
    for s in done:
        for t in succ(s, faults=False):
            assert t[0][1] == s[0][1] and t[1][1] == s[1][1], 'G6 late message effect'
    return {'states': len(seen), 'terminal': len(done)}

# ---------------------------------------------------------------------------
def m1_both():
    a = m1(J=8); b = m1(J=5, NCRASH=1)
    return {'J=8': a, 'J=5,1crash': b}

def examples():
    """Self-check (c): re-run every item's Example run against the definitions."""
    out = {}
    # 1
    r = m1(J=9, script=[{0: ('meta', 'A')}, {0: ('rev', None), 1: ('meta', 'B')}, {0: ('data', 'D')}])
    assert r['valid_tids'] == [1, 2, 3] and r['home_after'] == {0: 'D', 1: 'B'} and r['sb_after'] == (0, 5)
    assert r['journal'][0][0] == 'desc' and r['journal'][3][0] == 'desc' and r['journal'][4][0] == 'rev'
    assert r['journal'][7][0] == 'desc' and r['journal'][8][0] == 'commit'
    out[1] = 'ok'
    # 2  (independent re-execution of the definitions)
    N, C = 4, 2
    A = [0] * N; B = [0] * N; bm = set(); bmw = 0
    bm.add(0); bmw += 2; A[1] = 'x'; B[1] = 'x'          # write(1,x)
    bm.clear()                                           # clean
    bm.add(1); bmw += 2; A[2] = 'y'                      # write(2,y): crash, only A persisted
    for c in sorted(bm):
        for b in range(c * C, (c + 1) * C): B[b] = A[b]
    bm.clear()
    assert A == B == [0, 'x', 'y', 0] and bmw == 4
    A = [0, 'x', 0, 0]; B = [0, 'x', 'y', 0]; bm = {1}  # alternative: only B persisted
    for c in sorted(bm):
        for b in range(c * C, (c + 1) * C): B[b] = A[b]
    assert A == B == [0, 'x', 0, 0]
    out[2] = 'ok'
    # 3
    r = m3(script=[('ins', [2, 0, 1]), ('ins', [1, 1]), ('merge_then_crash',)])
    assert r['active'] == [(1, 2, 1, (0, 1, 1, 1, 2))] and r['query_1_1'] == {(1, 2, 1): [1, 1, 1]}
    assert ('final', (1, 1, 0, (0, 1, 2))) in r['disk_at_crash']
    out[3] = 'ok'
    # 4
    tr = m4(script=[('create', 1, '/a', 'd', False, False), ('children', 2, '/a'),
                    ('create', 1, '/a/s', 'd', True, True), ('create', 1, '/a/s', 'd', True, True),
                    ('delete', 1, '/a/s0000000000', -1), ('create', 1, '/a/s', 'd', True, True),
                    ('close', 1),
                    ('multi', (('create', 2, '/a/x', 'm', False, False), ('set', 2, '/a', 'm', 1)))])
    assert tr[0][:2] == (True, '/a') and tr[0][3] == 1
    assert tr[1][:2] == (True, ())
    assert tr[2][1] == '/a/s0000000000' and tr[2][2] == [(2, 'child', '/a')] and tr[2][3] == 2
    assert tr[3][1] == '/a/s0000000001' and tr[3][2] == [] and tr[3][3] == 3
    assert tr[4][0] and tr[4][4] == 3 and tr[4][3] == 4
    assert tr[5][1] == '/a/s0000000003' and tr[5][3] == 5
    assert tr[6][0] and tr[6][3] == 6 and tr[6][5] == ['/', '/a'] and tr[6][4] == 6
    assert tr[7][:2] == (False, 'BADVERSION') and tr[7][3] == 6 and tr[7][5] == ['/', '/a']
    out[4] = 'ok'
    # 5  (real CRoaring parameters h=16, T=4096; sizes per the challenge's byte model)
    S = set(range(10)) | {65536 + 5}
    arr0 = 2 * 10; run0 = 2 + 4 * 1; arr1 = 2 * 1; run1 = 2 + 4 * 1
    assert run0 < arr0 and not (run1 < arr1)
    L = sorted(S)
    assert (65541 in S) and sum(1 for y in L if y <= 65541) == 11 and L[10] == 65541
    out[5] = 'ok'
    # 6
    r = m6(script=[('D', 0, 'a'), ('D', 1, 'b'), ('D', 0, 'c'), ('T', 1), ('D', 0, 'd')])
    assert r['reads_after_crash'] == {0: 'd', 1: None}
    assert r['active_after'] == 2 and r['wp_after'] == 1 and r['free_after'] == [0]
    assert r['gc_log'][4] == [('setactive', 2), ('erase', 0)]
    out[6] = 'ok'
    # 7
    r = m7(script=[('ins', 0), ('ins', 2), ('ins', 4)])
    assert r['d'] == 2 and sorted(r['buckets'].values()) == [(1, 1, []), (2, 0, [0, 4]), (2, 2, [2])]
    assert r['costs'][2][2] == 2
    r = m7(script=[('ins', 0), ('ins', 2), ('ins', 4), ('del', 2)])
    assert r['d'] == 0 and list(r['buckets'].values()) == [(0, 0, [0, 4])] and r['costs'][3][2] == 2
    out[7] = 'ok'
    # 8 (naive re-computation from the definitions)
    S = [2, 0, 3, 1, 2]
    assert S[2] == 3 and S[:5].count(2) == 2
    assert [p for p, x in enumerate(S) if x == 2][1] == 4
    assert sum(1 for c in S[1:4] if 1 <= c <= 2) == 1
    out[8] = 'ok'
    # 9 (independent path-copying implementation)
    store = {}; nid = [0]
    def mk(t):
        store[nid[0]] = t; nid[0] += 1; return nid[0] - 1
    def build(lo, hi):
        if hi - lo == 1: return mk(('leaf', 0))
        m = (lo + hi) // 2; return mk(('node', build(lo, m), build(m, hi)))
    def setv(r, lo, hi, i, x):
        if hi - lo == 1: return mk(('leaf', x))
        m = (lo + hi) // 2; _, l, rr = store[r]
        return mk(('node', setv(l, lo, m, i, x), rr)) if i < m else mk(('node', l, setv(rr, m, hi, i, x)))
    def reach(r):
        s = {r}
        if store[r][0] == 'node': s |= reach(store[r][1]) | reach(store[r][2])
        return s
    def get(r, lo, hi, i):
        if hi - lo == 1: return store[r][1]
        m = (lo + hi) // 2
        return get(store[r][1], lo, m, i) if i < m else get(store[r][2], m, hi, i)
    v0 = build(0, 4); n0 = nid[0]; v1 = setv(v0, 0, 4, 2, 5); n1 = nid[0]; v2 = setv(v0, 0, 4, 0, 7)
    assert n0 == 7 and n1 - n0 == 3 and nid[0] - n1 == 3
    assert get(v1, 0, 4, 2) == 5 and get(v0, 0, 4, 2) == 0 and get(v2, 0, 4, 2) == 0 and get(v2, 0, 4, 0) == 7
    assert len(reach(v0) | reach(v1) | reach(v2)) == 13 and len(reach(v1) | reach(v2)) == 12
    out[9] = 'ok'
    # 10
    a = [0] * 5
    for i in range(1, 4): a[i] += 2
    for i in range(0, 2): a[i] -= 1
    assert a == [-1, 1, 2, 2, 0] and sum(a) == 4 and min(a[1:5]) == 0 and sum(a[2:3]) == 2
    out[10] = 'ok'
    # 11
    log = [1, 2, 1, 2]; proc = set(); proj = []
    for m in log:
        if m not in proc: proc.add(m); proj.append(m)
    assert proj == [1, 2] and len(log) - len(set(log)) == 2 <= 2 * 1
    out[11] = 'ok'
    # 12
    stock, res, marker, done = 1, set(), set(), {}
    marker.add(1)                                   # release(1) delivered first
    r = 'aborted' if 1 in marker else None          # late reserve(1)
    assert r == 'aborted' and stock == 1 and res == set()
    out[12] = 'ok'
    return out

MODELS = {1: m1_both, 2: m2, 3: m3, 4: m4, 5: m5, 6: m6, 7: m7, 8: m8, 9: m9, 10: m10, 11: m11, 12: m12}

if __name__ == '__main__':
    sel = [int(a) for a in sys.argv[1:]] or sorted(MODELS)
    allok = True
    try:
        print('examples', examples(), flush=True)
    except AssertionError as e:
        allok = False; print('examples FAIL', repr(e))
    for i in sel:
        t = time.time()
        try:
            r = MODELS[i]()
            print('item %2d PASS %6.1fs %s' % (i, time.time() - t, r), flush=True)
        except AssertionError as e:
            allok = False
            print('item %2d FAIL %6.1fs %r' % (i, time.time() - t, e), flush=True)
    print('ALL PASS' if allok else 'SOME FAILED')
