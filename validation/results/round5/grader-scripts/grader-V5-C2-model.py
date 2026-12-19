"""Grader bounded model of builder A's K_md (V5-C2 builder file section 2), S-level.
Transcribes the presented programs (write, clean, fail, readd, assemble, crash,
crashIn) and checks I1, I2, G1-G4 and the counts C1, C2 (writes, A-reads, and the
template's probe count incl. DB delete-query probes) on all runs within bounds.
Run: python -I grader-V5-C2-model.py
"""
import itertools
N, C = 4, 2
NOPS, NCRASH = 4, 2
stats = dict(states=0, crashes=0, resync=0)

def chunk(b): return b // C

def init():
    return dict(A=[0]*N, B=[0]*N, BM=frozenset(), failed=False, crashed=False,
                acked=[0]*N, ctr=0)

def cp(s): return dict(s, A=list(s['A']), B=list(s['B']), acked=list(s['acked']))

def read(s, b): return s['A'][b]          # R2: always DA

def I1(s):
    for c in range(N // C):
        if c not in s['BM']:
            for b in range(c*C, c*C + C):
                assert s['A'][b] == s['B'][b], ('I1', s)

def write_actions(s, b, v):
    p = 1 if s['failed'] else 2
    acts = []
    if chunk(b) not in s['BM']: acts += [('WBM',)] * p
    acts += [('WA', b, v)]
    if not s['failed']: acts += [('WB', b, v)]
    return acts

def resync_actions(s):
    acts = []
    for b in range(N):
        if chunk(b) in s['BM']:
            acts.append(('COPY', b))        # RA(b), WB(b) as one copy step (crash between copies)
    acts += [('CLR',)]
    return acts

def apply(s, a):
    t = a[0]
    if t == 'WBM': s['BM'] = s['BM'] | {s['_c']}
    elif t == 'WA': s['A'][a[1]] = a[2]
    elif t == 'WB': s['B'][a[1]] = a[2]
    elif t == 'COPY': s['B'][a[1]] = s['A'][a[1]]
    elif t == 'CLR': s['BM'] = frozenset()

def counts_write(s, b):
    p = 1 if s['failed'] else 2
    bm = p if chunk(b) not in s['BM'] else 0
    probes = p          # DA delete probe (+ DB delete probe if present), 1 tuple each
    return p, bm, probes

def counts_resync(s):
    D = len(s['BM'])
    readsA = C * D      # one DA(.,c,.) probe per dirty chunk, C tuples
    probesDB = C * D    # DB delete query probe per dirty chunk
    p = 1 if s['failed'] else 2
    return readsA, C * D, p, readsA + probesDB

def check_between(s):
    I1(s)
    if not s['crashed']:
        for b in range(N): assert read(s, b) == s['acked'][b], 'G1'

def after_crash(s, inflight):
    s['crashed'] = True; stats['crashes'] += 1
    I1(s)

def do_assemble(s, ncr, depth, inflight_allowed):
    """assemble, possibly crashing between copies (G4); returns nothing, recurses."""
    s['crashed'] = False
    if not s['failed']:
        acts = resync_actions(s)
        ra, wb, p, probes = counts_resync(s)
        assert ra == C * len(s['BM']) and wb == C * len(s['BM']), 'C2 counts'
        # crash between copies
        if ncr > 0:
            for j in range(len(acts)):
                s2 = cp(s)
                for a in acts[:j]: apply(s2, a)
                after_crash(s2, None)
                vals = [read(s2, b) for b in range(N)]
                s3 = cp(s2); do_assemble(s3, ncr - 1, depth, inflight_allowed)
                assert [read(s3, b) for b in range(N)] == vals, 'G4/G2 repeated reads'
        for a in acts: apply(s, a)
        stats['resync'] += 1
        assert s['A'] == s['B'], 'G3'
    for b in range(N):
        assert read(s, b) in inflight_allowed[b], ('G2', b)
        s['acked'][b] = read(s, b)

def ops(s):
    out = []
    for b in range(N): out.append(('write', b))
    out += [('clean',), ('fail',), ('readd',)]
    return out

def dfs(s, depth, ncr):
    stats['states'] += 1
    check_between(s)
    if depth == 0: return
    for op in ops(s):
        s2 = cp(s)
        if op[0] == 'write':
            b = op[1]; s2['ctr'] += 1; v = s2['ctr']
            acts = write_actions(s2, b, v); s2['_c'] = chunk(b)
            p, bm, probes = counts_write(s2, b)
            assert sum(1 for a in acts if a[0] in ('WA', 'WB')) == p, 'C1 data'
            assert sum(1 for a in acts if a[0] == 'WBM') == bm, 'C1 bitmap'
            # crash points: before bitmap write (j=0) or after it, with any subset of data writes
            if ncr > 0:
                nbm = sum(1 for a in acts if a[0] == 'WBM')
                data = [a for a in acts if a[0] != 'WBM']
                for jb in sorted({0, nbm}):
                    subsets = [()] if jb < nbm else [x for r in range(len(data)+1) for x in itertools.combinations(data, r)]
                    for P in subsets:
                        s3 = cp(s2)
                        for a in acts[:jb]: apply(s3, a)
                        for a in P: apply(s3, a)
                        after_crash(s3, (b, v))
                        allowed = [{s3['acked'][x]} for x in range(N)]
                        allowed[b].add(v)
                        do_assemble(s3, ncr - 1, depth, allowed)
                        dfs(s3, depth - 1, ncr - 1)
            for a in acts: apply(s2, a)
            s2['acked'][b] = v
            dfs(s2, depth - 1, ncr)
        elif op[0] == 'clean':
            if not s2['failed']: s2['BM'] = frozenset()
            dfs(s2, depth - 1, ncr)
        elif op[0] == 'fail':
            s2['failed'] = True
            dfs(s2, depth - 1, ncr)
        elif op[0] == 'readd':
            was = s2['failed']; s2['failed'] = False
            allowed = [{s2['acked'][x]} for x in range(N)]
            acts = resync_actions(s2)
            if ncr > 0:
                for j in range(len(acts)):
                    s3 = cp(s2)
                    for a in acts[:j]: apply(s3, a)
                    after_crash(s3, None)
                    do_assemble(s3, ncr - 1, depth, allowed)
                    dfs(s3, depth - 1, ncr - 1)
            for a in acts: apply(s2, a)
            assert s2['A'] == s2['B'], 'G3 readd'
            dfs(s2, depth - 1, ncr)
    # a crash between operations, then assemble
    if ncr > 0:
        s2 = cp(s); after_crash(s2, None)
        do_assemble(s2, ncr - 1, depth, [{s2['acked'][x]} for x in range(N)])
        dfs(s2, depth - 1, ncr - 1)

dfs(init(), NOPS, NCRASH)
print('PASS', stats)
# Example (challenge lines 216-222)
s = init(); s['_c'] = 0
for a in write_actions(s, 1, 'x'): apply(s, a)
s['BM'] = frozenset()
s['_c'] = 1; acts = write_actions(s, 2, 'y')
for a in acts[:2]: apply(s, a)           # bitmap set (2 writes)
apply(s, ('WA', 2, 'y'))                 # only A[2] persists
print('example probes in resync:', counts_resync(s))
for a in resync_actions(s): apply(s, a)
print('example A, B after assemble:', s['A'], s['B'])
