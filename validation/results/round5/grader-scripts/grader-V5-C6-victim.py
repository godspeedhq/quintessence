"""Grader check for V5-C6 (builder A's K_ftl, builder file section 2.2).
The presented GC case selects the victim among St(., "full") blocks of the PRE-state;
the active block has no St tuple (section 2.1), and "the old active block becomes full"
is an effect of the same invocation, so FS-7 step 7 (queries on S_pre) excludes it.
The challenge (line 523) and its model (gen_gc_into: every non-empty block other than
the destination) include it.  This script runs both on a script and on all runs.
Run: python -I grader-V5-C6-victim.py <path to challenges-v5-model.py>
"""
import sys, importlib.util, itertools

def template_run(E, P, L, script):
    """Builder's write path; returns (log, violation) at the first divergence-relevant event."""
    dev = [[None]*P for _ in range(E)]
    St = {e: 'erased' for e in range(E)}     # active block has no St tuple
    Map = {}; act = None; wp = 0; seq = 1; V = L // (E - 1); log = []
    for (kind, l, *rest) in script:
        v = rest[0] if rest else None
        need = act is None or wp == P
        if need:
            erased = sorted(e for e, x in St.items() if x == 'erased')
            if len(erased) >= 2:
                e = erased[0]; del St[e]
                if act is not None: St[act] = 'full'
                act, wp = e, 0
            else:
                f = erased[0]
                # victim among PRE-state St(.,"full") -- old active excluded
                full = [e for e, x in St.items() if x == 'full']
                valid = lambda e: sum(1 for (bb, pp) in Map.values() if bb == e)
                x = min(full, key=lambda e: (valid(e), e))
                del St[f]
                if act is not None: St[act] = 'full'
                pages = sorted((pp, ll) for ll, (bb, pp) in Map.items() if bb == x)
                c = len(pages)
                log.append(('gc', 'victim', x, 'copies', c))
                if c + 1 > 1 + V:
                    return log, f'C1 violated: {c + 1} programs > 1 + V = {1 + V}'
                if c >= P:
                    return log, f'room violated: {c} copies + host program into a block of {P} pages'
                for i, (pp, ll) in enumerate(pages):
                    dev[f][i] = (ll, seq, *dev[x][pp][2:]); Map[ll] = (f, i); seq += 1
                dev[x] = [None]*P; St[x] = 'erased'
                act, wp = f, c
        dev[act][wp] = (l, seq, kind, v); Map[l] = (act, wp); seq += 1; wp += 1
    return log, None

spec = importlib.util.spec_from_file_location('cm', sys.argv[1]); cm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cm)

E, P, L = 3, 3, 4      # L <= (E-1)(P-1) = 4; V = 2
script = [('D', 0, 'a'), ('D', 1, 'b'), ('D', 2, 'c'), ('D', 3, 'd'), ('D', 3, 'e'), ('D', 3, 'f'), ('D', 0, 'g')]
ref = cm.m6(E=E, P=P, L=L, script=script)
print('challenge model GC log (setactive/erase per op):', ref['gc_log'])
print('challenge model reads after crash:', ref['reads_after_crash'])
print('template:', template_run(E, P, L, script))

# Exhaustive: every write/trim sequence up to depth D, count divergences of victim choice
def ref_victim(E, P, L, script):
    r = cm.m6(E=E, P=P, L=L, script=script)
    return [x for ops in r['gc_log'] for x in ops if x[0] == 'erase']

found = None; n = 0
for (E, P, L) in [(3, 2, 2), (3, 3, 4), (4, 3, 6), (3, 3, 3)]:
    if L > (E-1)*(P-1): continue
    for depth in range(1, 9 if P == 2 else 8):
        for seq_ in itertools.product(range(L), repeat=depth):
            script = [('D', l, i) for i, l in enumerate(seq_)]
            n += 1
            try:
                rv = ref_victim(E, P, L, script)
            except AssertionError:
                continue
            log, viol = template_run(E, P, L, script)
            tv = [('erase', g[2]) for g in log]
            if viol or tv != rv[:len(tv)]:
                if found is None or len(script) < len(found[3]):
                    found = (E, P, L, script, rv, tv, viol)
        if found: break
print('runs compared:', n)
print('shortest divergence found:', found)
