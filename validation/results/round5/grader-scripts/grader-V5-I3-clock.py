"""Grader check for V5-I3 (builder A's K_env).  The presented destroy has guards
UNKNOWN and NOT_SEALED (builder section 2.2); a failing guard is FS-7 step 5, which
leaves sigma unchanged, so Clk is NOT advanced.  open's non-sealed cases are returns
(effects run, Clk advanced).  The challenge (line 226) and its model (Env) advance t at
the start of every seal/open/destroy call.  Compare observable info on all runs.
Run: python -I grader-V5-I3-clock.py <path to inventions-v5-model.py>
"""
import sys, importlib.util, itertools

spec = importlib.util.spec_from_file_location('im', sys.argv[1]); im = importlib.util.module_from_spec(spec)
spec.loader.exec_module(im)

class Tmpl:
    """Builder's template, S-level: Ev records + Clk; refusals by guard leave Clk."""
    def __init__(s): s.t = 0; s.nid = 1; s.ev = {}
    def seal(s, p):
        s.t += 1; i = s.nid; s.nid += 1; s.ev[i] = [p, im.fp(p), 'SEALED', None]; return i
    def open(s, i, r, mode=0):
        s.t += 1                                   # every open case is a return: Clk advances
        if i not in s.ev: return ('UNKNOWN',)
        rec = s.ev[i]
        if rec[2] == 'OPENED': return ('ALREADY_OPENED',) + rec[3]
        if rec[2] == 'DESTROYED': return ('DESTROYED',)
        if mode == 2: return None                  # xCrash(.,0): Clk only
        p = rec[0]; rec[0], rec[2], rec[3] = None, 'OPENED', (s.t, r)
        return None if mode == 1 else ('PAYLOAD', p)
    def destroy(s, i):
        if i not in s.ev: return 'UNKNOWN'         # guard failure: state (incl. Clk) unchanged
        if s.ev[i][2] != 'SEALED': return 'NOT_SEALED'
        s.t += 1; rec = s.ev[i]; rec[0], rec[2], rec[3] = None, 'DESTROYED', (s.t,); return 'OK'

def obs(x):
    return {i: (v[2], v[3]) for i, v in x.env.items()} if hasattr(x, 'env') else {i: (v[2], v[3]) for i, v in x.ev.items()}

def ops(nid):
    out = [('seal', p) for p in ('x', 'y')] if nid <= 3 else []
    for i in range(1, nid + 1):
        for r in ('r1', 'r2'):
            for m in (0, 1, 2): out.append(('open', i, r, m))
        out.append(('destroy', i))
    return out

def step(x, op):
    if op[0] == 'seal': return x.seal(op[1])
    if op[0] == 'open':
        if isinstance(x, Tmpl): return x.open(op[1], op[2], op[3])
        return x.open(op[1], op[2], crash_after_mark=(op[3] == 1), crash_before_mark=(op[3] == 2))
    return x.destroy(op[1])

runs = 0; first = None
def dfs(a, b, depth, hist):
    global runs, first
    runs += 1
    if obs(a) != obs(b) and (first is None or len(hist) < len(first[0])):
        first = (list(hist), obs(a), obs(b))
    if depth == 0: return
    for op in ops(a.next_id):
        a2, b2 = a.clone(), Tmpl(); b2.t, b2.nid, b2.ev = b.t, b.nid, {k: list(v) for k, v in b.ev.items()}
        ra, rb = step(a2, op), step(b2, op)
        if ra != rb and (first is None or len(hist) + 1 < len(first[0])):
            first = (hist + [op], ('model returned', ra), ('template returned', rb))
        dfs(a2, b2, depth - 1, hist + [op])

dfs(im.Env(), Tmpl(), 5, [])
print('runs compared (<= 5 ops, the self-check bounds):', runs)
print('shortest observable divergence:', first)
