# Grader check (round 5, V5-I4): independent fact-level re-implementation of builder D's K_rca (section 2.2-2.3),
# written by the grader from the presentation, compared step by step with the challenge's Fleet class
# (inventions-v5-model.py): return codes and every observer (current, lineage, slots, base, where, retained_now)
# for every id and serial, plus the template invariants Rb/Rt. Exhaustive DFS with memo on the challenge state.
# Supporting evidence only (P3); checks no FS-14 clause on the C-7 machine.
import importlib.util, sys, itertools
spec = importlib.util.spec_from_file_location("m5", sys.argv[1])
m5 = importlib.util.module_from_spec(spec); spec.loader.exec_module(m5)
Fleet = m5.Fleet

class Rca:
    def __init__(self, k, th, spares):
        self.k, self.th = k, th
        self.F = {h: set() for h in ("St", "Sl", "Bs", "Rb", "Rt", "Pr", "Sc", "Ch", "ChL", "Loc")}
        self.n = 1
        for s in spares: self.F["Loc"].add((s, -1))
    def cp(self):
        c = Rca.__new__(Rca); c.k, c.th, c.n = self.k, self.th, self.n
        c.F = {h: set(v) for h, v in self.F.items()}; return c
    def q(self, h, **kw):
        return [t for t in self.F[h] if all(t[i] == v for i, v in kw.items())]
    def apply(self, d, i):
        for h, rows in d.items(): self.F[h] -= set(rows)
        for h, rows in i.items(): self.F[h] |= set(rows)
    def live(self, a): return (a, 1) in self.F["St"]
    def receive(self, s):
        if self.q("Loc", **{"0": s}) if False else [t for t in self.F["Loc"] if t[0] == s]: return "REFUSED"
        self.F["Loc"].add((s, -1)); return "OK"
    def commission(self, parts):
        arg = list(enumerate(parts))
        if len(arg) != self.k or len({s for _, s in arg}) != len(arg) or any((s, -1) not in self.F["Loc"] for _, s in arg):
            return "REFUSED"
        n = self.n
        i = {"St": [(n, 1)], "Sl": [(n, j, s) for j, s in arg], "Bs": [(n, j, s) for j, s in arg],
             "Rb": [(n, j) for j, _ in arg], "Rt": [(n, self.k)], "Ch": [(n, n)], "ChL": [(n, n)],
             "Loc": [(s, n) for _, s in arg]}
        d = {"Loc": [(s, -1) for _, s in arg]}
        self.apply(d, i); self.n += 1
        return ("OK", self.n - 1)
    def refit(self, a, ch):
        arg = list(ch.items())
        if not self.live(a): return "REFUSED"
        if any(j < 0 or self.k <= j for j, _ in arg): return "REFUSED"
        if len({s for _, s in arg}) != len(arg): return "REFUSED"
        if any((s, -1) not in self.F["Loc"] for _, s in arg): return "REFUSED"
        m = sum(x for (b, x) in self.F["Rt"] if b == a)
        dm = sum(1 for j, s in arg if (a, j) in self.F["Rb"])
        dp = sum(1 for j, s in arg if (a, j, s) in self.F["Bs"])
        ret = m - dm + dp
        keep = self.k - self.th <= ret
        old = {j: s0 for (b, j, s0) in self.F["Sl"] if b == a}
        removed = [old[j] for j, _ in arg]
        if keep:
            d = {"Sl": [(a, j, old[j]) for j, _ in arg], "Rb": [(a, j) for j, _ in arg if (a, j) in self.F["Rb"]],
                 "Rt": [(a, m)], "Loc": [(s0, a) for s0 in removed] + [(s, -1) for _, s in arg]}
            i = {"Sl": [(a, j, s) for j, s in arg], "Rb": [(a, j) for j, s in arg if (a, j, s) in self.F["Bs"]],
                 "Rt": [(a, ret)], "Loc": [(s0, -1) for s0 in removed] + [(s, a) for _, s in arg]}
            self.apply(d, i)
            return ("KEPT", a) if (a, 1) in self.F["St"] else "BAD"
        n = self.n; h = [x for (b, x) in self.F["Ch"] if b == a][0]
        cur = dict(old); cur.update(ch)
        d = {"St": [(a, 1)], "ChL": [(h, a)],
             "Loc": [(s0, a) for s0 in old.values()] + [(s, -1) for _, s in arg]}
        i = {"St": [(a, 0), (n, 1)], "Sl": [(n, j, s) for j, s in cur.items()], "Bs": [(n, j, s) for j, s in cur.items()],
             "Rb": [(n, j) for j in cur], "Rt": [(n, self.k)], "Pr": [(n, a)], "Sc": [(a, n)], "Ch": [(n, h)], "ChL": [(h, n)],
             "Loc": [(s0, -1) for s0 in removed] + [(s, n) for s in cur.values()]}
        self.apply(d, i); self.n += 1
        outs = [("REMINTED", b) for (x, b) in self.F["Sc"] if x == a and (b, 1) in self.F["St"]]
        return outs[0]
    def certify(self, a):
        if not self.live(a): return "REFUSED"
        m = [x for (b, x) in self.F["Rt"] if b == a][0]
        d = {"Bs": [t for t in self.F["Bs"] if t[0] == a], "Rt": [(a, m)]}
        i = {"Bs": [(a, j, s) for (b, j, s) in self.F["Sl"] if b == a], "Rb": [(a, j) for (b, j, s) in self.F["Sl"] if b == a],
             "Rt": [(a, self.k)]}
        self.apply(d, i); return "OK"
    def decommission(self, a):
        if not self.live(a): return "REFUSED"
        h = [x for (b, x) in self.F["Ch"] if b == a][0]
        sl = [s for (b, j, s) in self.F["Sl"] if b == a]
        self.apply({"St": [(a, 1)], "ChL": [(h, a)], "Loc": [(s, a) for s in sl]},
                   {"St": [(a, 0)], "Loc": [(s, -1) for s in sl]}); return "OK"
    def scrap(self, s):
        if (s, -1) not in self.F["Loc"]: return "REFUSED"
        self.apply({"Loc": [(s, -1)]}, {"Loc": [(s, -2)]}); return "OK"
    # observers
    def current(self, a):
        return {l for (b, h) in self.F["Ch"] if b == a for (h2, l) in self.F["ChL"] if h2 == h}
    def lineage(self, a):
        if not [1 for (b, h) in self.F["Ch"] if b == a]: return []
        reach, fr = set(), {a}
        while fr:   # TC over Pr(u, v) from a
            nxt = {v for (u, v) in self.F["Pr"] if u in fr} - reach
            reach |= nxt; fr = nxt
        rows = {(-x, x) for x in reach | {a}}
        return [x for _, x in sorted(rows)]   # seq(pos = col 1)
    def slots(self, a): return [s for _, s in sorted((j, s) for (b, j, s) in self.F["Sl"] if b == a)]
    def base(self, a): return [s for _, s in sorted((j, s) for (b, j, s) in self.F["Bs"] if b == a)]
    def where(self, s):
        l = [x for (t, x) in self.F["Loc"] if t == s]; return l[0] if l else 0
    def retained_now(self, a):
        m = [x for (b, x) in self.F["Rt"] if b == a]; return m[0] if m else 0

def fleet_obs(f, ids, serials):
    def wh(s):
        if s in f.unseen or s not in f.loc: return 0
        l = f.loc[s]; return -1 if l == "SPARE" else -2 if l == "SCRAPPED" else l
    out = []
    for a in ids:
        if a in f.assets:
            A = f.assets[a]; cur = f.current(a)
            out.append((set() if cur is None else {cur}, f.lineage(a), list(A["slots"]), list(A["base"]),
                        f.retained(A["slots"], A["base"])))
        else:
            out.append((set(), [], [], [], 0))
    return out, [wh(s) for s in serials]

def rca_obs(t, ids, serials):
    return [(t.current(a), t.lineage(a), t.slots(a), t.base(a), t.retained_now(a)) for a in ids], [t.where(s) for s in serials]

def inv(t):
    for (a, z) in t.F["St"]:
        sl = {j: s for (b, j, s) in t.F["Sl"] if b == a}; bs = {j: s for (b, j, s) in t.F["Bs"] if b == a}
        rb = {j for (b, j) in t.F["Rb"] if b == a}
        assert rb == {j for j in sl if bs.get(j) == sl[j]}, ("Rb", a)
        assert [x for (b, x) in t.F["Rt"] if b == a] == [len(rb)], ("Rt", a)

def run(k, th, depth):
    spares = list(range(1, k + 3)); unseen = [k + 3]; serials = spares + unseen
    steps = 0; seen = {}
    def ops(f):
        out = [("receive", (s,)) for s in serials] + [("scrap", (s,)) for s in serials]
        sp = sorted(s for s, l in f.loc.items() if l == "SPARE")
        for parts in itertools.permutations(sp, k): out.append(("commission", (list(parts),)))
        out.append(("commission", (sp[:k - 1],)) if len(sp) >= k - 1 else ("commission", ([],)))
        for a in list(f.assets) + [f.next_id]:
            out += [("certify", (a,)), ("decommission", (a,)), ("refit", (a, {}))]
            for nn in range(1, k + 1):
                for idx in itertools.combinations(range(k), nn):
                    for ps in itertools.permutations(serials, nn):
                        out.append(("refit", (a, dict(zip(idx, ps)))))
            out.append(("refit", (a, {k: sp[0]} if sp else {k: 1})))
        return out
    def key(f):
        return repr((sorted((a, sorted(A.items(), key=str)) for a, A in f.assets.items()), sorted(f.chains.items(), key=str),
                     sorted(f.loc.items()), sorted(f.unseen), f.next_id))
    def rec(f, t, d):
        nonlocal steps
        if d == 0: return
        kk = key(f)
        if seen.get(kk, -1) >= d: return
        seen[kk] = d
        for name, a in ops(f):
            f2, t2 = f.clone(), t.cp()
            r1 = getattr(f2, name)(*a); r2 = getattr(t2, name)(*a)
            assert r1 == r2, (name, a, r1, r2)
            ids = list(range(1, f2.next_id + 1))
            assert fleet_obs(f2, ids, serials) == rca_obs(t2, ids, serials), (name, a)
            inv(t2); steps += 1
            rec(f2, t2, d - 1)
    rec(Fleet(k, th, spares, unseen), Rca(k, th, spares), depth)
    return steps

if __name__ == "__main__":
    for k, th, dep in ((1, 0, 5), (2, 0, 4), (2, 1, 4), (3, 1, 3), (3, 2, 3)):
        print(f"K_rca vs Fleet: k={k} theta={th} depth={dep} spares 1..k+2, one unseen: {run(k, th, dep)} steps OK", flush=True)
