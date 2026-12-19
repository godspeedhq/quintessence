# Builder D, round 5: executable check of the V5-I8 template's fact-level deltas
# (heads Bd, Pv, Nt, Tl, Ls, Now, Cl, Win; NIL = -1) against the challenge's list semantics.
# This is an exhaustive bounded run of the template's delta rules written in Python.
# It is not Lean, it checks no FS-14 A-clause on the C-7 machine, and it is not a P3 bounded run.
# Run: python -I V5-I8-check.py
import itertools
NIL = -1

def spec_init():
    return dict(now=0, closed=False, winner=None, lst=[], led=None)

def spec_step(s, op):
    s = dict(s, lst=list(s['lst']))
    k = op[0]
    if k == 'place':
        _, x, amt = op
        if s['closed']: return s, 'CLOSED'
        need = R if not s['lst'] else s['lst'][-1][1] + D
        if amt < need: return s, 'TOO_LOW'
        s['lst'] = [b for b in s['lst'] if b[0] != x] + [(x, amt)]
        s['led'] = s['now']; return s, 'OK'
    if k == 'retract':
        _, x = op
        if s['closed']: return s, 'CLOSED'
        if all(b[0] != x for b in s['lst']): return s, 'ABSENT'
        lead = s['lst'][-1][0] == x
        if lead and s['now'] - s['led'] < W: return s, 'LOCKED'
        s['lst'] = [b for b in s['lst'] if b[0] != x]
        if lead: s['led'] = s['now'] if s['lst'] else None
        return s, 'OK'
    if k == 'tick':
        s['now'] += 1; return s, 'OK'
    if k == 'close':
        if s['closed']: return s, 'CLOSED'
        s['closed'] = True; s['winner'] = s['lst'][-1][0] if s['lst'] else None; return s, 'OK'

# ---- template: facts as a set of tuples ----
def tpl_init():
    return frozenset({('Now', 0)})

def get(F, h, *key):
    return [f for f in F if f[0] == h and f[1:1 + len(key)] == key]

def tpl_step(F, op):
    k = op[0]
    now = get(F, 'Now')[0][1]
    closed = bool(get(F, 'Cl'))
    tl = get(F, 'Tl'); tail = tl[0][1] if tl else None
    dl, ins = set(), set()
    if k == 'place':
        _, x, amt = op
        if closed: return F, 'CLOSED'
        if tail is None:
            if amt < R: return F, 'TOO_LOW'
        else:
            ta = get(F, 'Bd', tail)[0][2]
            if amt < ta + D: return F, 'TOO_LOW'
        bx = get(F, 'Bd', x)
        ls = get(F, 'Ls'); dl |= set(ls); ins.add(('Ls', now))
        if tail is None:                       # case E
            ins |= {('Bd', x, amt), ('Pv', x, NIL), ('Nt', x, NIL), ('Tl', x)}
        elif x == tail:                        # case T
            dl |= set(bx); ins.add(('Bd', x, amt))
        elif not bx:                           # case A
            ins |= {('Bd', x, amt), ('Pv', x, tail), ('Nt', x, NIL), ('Nt', tail, x), ('Tl', x)}
            dl |= {('Nt', tail, NIL), ('Tl', tail)}
        else:                                  # case M
            p = get(F, 'Pv', x)[0][2]; q = get(F, 'Nt', x)[0][2]
            dl |= set(bx) | {('Pv', x, p), ('Nt', x, q), ('Pv', q, x), ('Nt', tail, NIL), ('Tl', tail)}
            if p != NIL: dl.add(('Nt', p, x)); ins.add(('Nt', p, q))
            ins |= {('Pv', q, p), ('Bd', x, amt), ('Pv', x, tail), ('Nt', x, NIL), ('Nt', tail, x), ('Tl', x)}
        return frozenset((set(F) - dl) | ins), 'OK'
    if k == 'retract':
        _, x = op
        if closed: return F, 'CLOSED'
        bx = get(F, 'Bd', x)
        if not bx: return F, 'ABSENT'
        if tail == x and now - get(F, 'Ls')[0][1] < W: return F, 'LOCKED'
        p = get(F, 'Pv', x)[0][2]; q = get(F, 'Nt', x)[0][2]
        dl |= set(bx) | {('Pv', x, p), ('Nt', x, q)}
        if p != NIL: dl.add(('Nt', p, x)); ins.add(('Nt', p, q))
        if q != NIL: dl.add(('Pv', q, x)); ins.add(('Pv', q, p))
        if tail == x:
            dl.add(('Tl', x)); dl |= set(get(F, 'Ls'))
            if p != NIL: ins |= {('Tl', p), ('Ls', now)}
        return frozenset((set(F) - dl) | ins), 'OK'
    if k == 'tick':
        return frozenset((set(F) - {('Now', now)}) | {('Now', now + 1)}), 'OK'
    if k == 'close':
        if closed: return F, 'CLOSED'
        ins.add(('Cl', 1))
        if tail is not None: ins.add(('Win', tail))
        return frozenset(set(F) | ins), 'OK'

def alpha(F):
    # walk Pv back from the tail
    tl = get(F, 'Tl'); lst = []
    if tl:
        x = tl[0][1]
        while x != NIL:
            lst.append((x, get(F, 'Bd', x)[0][2])); x = get(F, 'Pv', x)[0][2]
        lst.reverse()
    # forward links must agree
    if lst:
        heads = [f[1] for f in F if f[0] == 'Pv' and f[2] == NIL]
        assert heads == [lst[0][0]]
        x = lst[0][0]; fwd = []
        while x != NIL:
            fwd.append(x); x = get(F, 'Nt', x)[0][2]
        assert fwd == [b[0] for b in lst]
    assert len([f for f in F if f[0] == 'Bd']) == len(lst)
    ls = get(F, 'Ls'); w = get(F, 'Win')
    return dict(now=get(F, 'Now')[0][1], closed=bool(get(F, 'Cl')),
                winner=w[0][1] if w else None, lst=lst, led=ls[0][1] if ls else None)

def run(depth):
    ops = [('place', x, a) for x in range(3) for a in range(0, 8)] + \
          [('retract', x) for x in range(3)] + [('tick',), ('close',)]
    n = 0
    frontier = [(spec_init(), tpl_init())]
    seen = set()
    for _ in range(depth):
        nxt = []
        for s, F in frontier:
            for op in ops:
                s2, r1 = spec_step(s, op)
                F2, r2 = tpl_step(F, op)
                assert r1 == r2, (s, op, r1, r2)
                assert alpha(F2) == s2, (s, op, alpha(F2), s2)
                if r1 not in ('OK',): assert F2 == F
                n += 1
                if F2 not in seen:
                    seen.add(F2); nxt.append((s2, F2))
        frontier = nxt
    return n, len(seen)

if __name__ == '__main__':
    total = 0
    for (R, D, W, depth) in [(1, 1, 1, 5), (1, 2, 2, 5), (2, 1, 0, 5), (0, 3, 1, 4)]:
        n, st = run(depth)
        print(f"R={R} delta={D} W={W} depth={depth}: {n} steps checked, {st} distinct template states")
        total += n
    print("PASS", total)
