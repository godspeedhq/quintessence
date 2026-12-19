"""Grader bounded model of builder A's K_rb(B) (V5-I2 builder file section 2).
Part 1: with the HONEST witness, the template's observable behaviour (put/get stamps,
validate of every issued stamp, epoch, durable_length) is compared with the challenge's
model REM on all runs within the self-check's operation alphabet; I/O counts of sync
and recovery are checked against the bounds.
Part 2: the post-state constraints of section 2.4 read WM / N_w / E0 (witness).  In
FS-7 step 9 constraints get parameters ([], {}, {}, p, o): the witness reads empty
(and MO5 refuses a constraint naming WIT_j; C-5.6 line 1231).  What remains is
'no Rs("bad", ...)'.  Show a forged WM that passes it.
Run: python -I grader-V5-I2-model.py <path to inventions-v5-model.py>
"""
import sys, importlib.util, math
spec = importlib.util.spec_from_file_location('im', sys.argv[1]); im = importlib.util.module_from_spec(spec)
spec.loader.exec_module(im)
B = 2

class T:
    def __init__(s):
        s.Lg = {}        # block j -> list of records (ie, seq, k, v)
        s.Fk = {}        # block j -> list of fork entries
        s.Tl = []; s.Mp = {}; s.F = []; s.e = 0; s.h = 0; s.sd = 0
        s.io = []
    def clone(s):
        c = T(); c.Lg = {j: list(r) for j, r in s.Lg.items()}; c.Fk = {j: list(r) for j, r in s.Fk.items()}
        c.Tl = list(s.Tl); c.Mp = dict(s.Mp); c.F = list(s.F); c.e, c.h, c.sd = s.e, s.h, s.sd; c.io = []
        return c
    def put(s, k, v):
        s.Tl.append((s.e, s.h + 1, k, v)); s.Mp[k] = (v, s.h + 1, s.e); s.h += 1; return (s.e, s.h)
    def get(s, k):
        return (s.Mp[k][0] if k in s.Mp else None), (s.e, s.h)
    def persist(s, j):
        m = j - s.sd
        j0, j1, o = s.sd // B, (j - 1) // B, s.sd - (s.sd // B) * B
        reads = 1 if o > 0 else 0              # badWitness guard probe of Lg(j0, ...)
        writes = 0
        recs = {r[1]: r for r in s.Tl}
        for jj in range(j0, j1 + 1):
            old = s.Lg.get(jj, []) if jj == j0 and o > 0 else []
            new = old + [recs[q] for q in range(jj * B + 1 + len(old), min((jj + 1) * B, j) + 1)]
            s.Lg[jj] = new; writes += 1
        s.Tl = [r for r in s.Tl if r[1] > j]; s.sd = j
        assert writes <= math.ceil(m / B) + 1, 'sync write bound'
        s.io.append(('sync', writes, reads))
    def sync(s): s.persist(s.h)
    def flush(s, j):
        if s.sd < j <= s.h: s.persist(j)
    def crash(s):
        # honest witness from the device; scans: one probe each over Lg, Fk
        N = sum(len(r) for r in s.Lg.values()); E0 = sum(len(r) for r in s.Fk.values())
        lr, fr = max(1, len(s.Lg)), max(1, len(s.Fk))
        assert lr <= math.ceil(N / B) + 1 and fr <= math.ceil(E0 / B) + 1, 'recovery read bounds'
        WM = {}
        for j in sorted(s.Lg):
            for (ie, q, k, v) in s.Lg[j]: WM[k] = (v, q, ie)
        WF = [x for j in sorted(s.Fk) for x in s.Fk[j]]
        assert len(WF) == E0 == s.e
        s.Mp = WM; s.Tl = []; s.F = WF + [N]; s.e = E0 + 1; s.h = s.sd = N
        jf = E0 // B
        s.Fk[jf] = (s.Fk.get(jf, []) if E0 % B else []) + [N]   # one block write
        s.io.append(('recover', lr, fr, 1))
    def validate(s, st):
        e2, q = st
        if e2 > s.e or (e2 == s.e and q > s.h) or q < 0: return 'INVALID'
        if e2 == s.e: return 'DURABLE' if q <= s.sd else 'VOLATILE'
        return 'DURABLE' if q <= s.F[e2] else 'LOST'

OPS = [('put', 'a', 0), ('put', 'a', 1), ('put', 'b', 0), ('sync',), ('crash',), ('get', 'a'), ('get', 'b')]
runs = 0; maxio = {}
def dfs(r, t, stamps, depth):
    global runs
    runs += 1
    assert r.e == t.e and r.sd == t.sd and len(r.cur) == t.h and r.F == t.F, 'scalars'
    for st in stamps: assert r.validate(st) == t.validate(st), ('validate', st)
    assert t.validate((t.e + 1, 0)) == 'INVALID'
    for k in ('a', 'b'):
        assert r.clone().get(k)[0] == t.get(k)[0], 'get'
    if depth == 0: return
    ops = list(OPS) + [('flush', j) for j in range(r.sd + 1, len(r.cur))]
    for op in ops:
        r2, t2 = r.clone(), t.clone(); st2 = list(stamps)
        if op[0] == 'put': a, b = r2.put(op[1], op[2]), t2.put(op[1], op[2]); assert a == b; st2.append(a)
        elif op[0] == 'get': a, b = r2.get(op[1]), t2.get(op[1]); assert a == b; st2.append(a[1])
        elif op[0] == 'sync': r2.sync(); t2.sync()
        elif op[0] == 'flush': r2.flush(op[1]); t2.flush(op[1])
        elif op[0] == 'crash': r2.crash(); t2.crash()
        for x in t2.io: maxio[x[0]] = max(maxio.get(x[0], ()), x[1:])
        dfs(r2, t2, st2, depth - 1)

dfs(im.REM(), T(), [], 6)
print('Part 1 PASS: runs', runs, 'max io tuples seen', maxio)

# Part 2: forged witness vs the constraint that survives FS-7 step 9 ('no Rs bad').
# Device: one log block with records (0,1,a,1),(0,2,a,2); honest WM = {a:(2, seq 2)}.
blk = [(0, 1, 'a', 1), (0, 2, 'a', 2)]
def OKL_entries(WM):     # OKL's per-record clause: WM(k_i, ., s', .) with jB+i <= s'
    return all(k in WM and q <= WM[k][1] for (ie, q, k, v) in blk)
for name, WM in (('honest', {'a': (2, 2, 0)}), ('forged value', {'a': (99, 2, 0)}), ('forged extra key', {'a': (2, 2, 0), 'z': (7, 5, 0)})):
    print(f'Part 2 {name:16s}: OKL holds -> no Rs("bad") = {OKL_entries(WM)}; recovered map would be {WM}')
