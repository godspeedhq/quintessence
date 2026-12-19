# Grader check (round 5): independent fact-level re-implementation of builder D's K_umr (V5-I7 section 2.2)
# and K_bid (V5-I8 section 2.2), written by the grader from the presentations, compared step by step with the
# challenge's own model classes Joint and Book (inventions-v5-model.py). Exhaustive DFS to a stated depth.
# Supporting evidence only (P3); checks no FS-14 clause on the C-7 machine.
import importlib.util, sys
spec = importlib.util.spec_from_file_location("m5", sys.argv[1])
m5 = importlib.util.module_from_spec(spec); spec.loader.exec_module(m5)
Joint, Book = m5.Joint, m5.Book

def fs(*rows): return frozenset(rows)

# ---------------- K_umr ----------------
class Umr:
    def __init__(self, T, v0):
        self.F = {"Par": fs((len(T),)), "Own": fs(*T.items()), "Mk": fs(), "Wt": fs(), "Pp": fs(), "Pst": fs(),
                  "Val": fs((v0,)), "Np": fs((1,))}
        hc = {}
        for u, h in T.items(): hc[h] = hc.get(h, 0) + 1
        self.F["Hc"] = fs(*hc.items())
    def one(self, h): return next(iter(self.F[h]))
    def hc(self, h): return [m for (x, m) in self.F["Hc"] if x == h]
    def pst(self, p): return [z for (x, z) in self.F["Pst"] if x == p]
    def wt(self, p): return [w for (x, w) in self.F["Wt"] if x == p]
    def commit(self, dels, ins):
        for h in set(dels) | set(ins):
            self.F[h] = (self.F[h] - fs(*dels.get(h, ()))) | fs(*ins.get(h, ()))
    def transfer(self, h, u, g):
        if (u, h) not in self.F["Own"] or g == h: return "REFUSED"
        d, i = {"Own": [(u, h)], "Hc": []}, {"Own": [(u, g)], "Hc": []}
        m = self.hc(h)[0]; d["Hc"].append((h, m))
        if m >= 2: i["Hc"].append((h, m - 1))
        mg = self.hc(g)
        if mg: d["Hc"].append((g, mg[0])); i["Hc"].append((g, mg[0] + 1))
        else: i["Hc"].append((g, 1))
        self.commit(d, i); return "OK"
    def propose(self, h, e, x):
        if not self.hc(h): return "REFUSED"
        (n,) = self.one("Np")
        self.commit({"Np": [(n,)]}, {"Pp": [(n, h, e, x)], "Pst": [(n, "PENDING")], "Wt": [(n, 0)], "Np": [(n + 1,)]})
        (m,) = self.one("Np"); return m - 1
    def approve(self, h, p):
        if self.pst(p) != ["PENDING"] or not self.hc(h): return "REFUSED"
        w = sum(self.wt(p))
        own = [u for (u, x) in self.F["Own"] if x == h]
        nw = sum(1 for u in own if (u, p) not in self.F["Mk"])
        w2 = w + nw
        (S,) = self.one("Par")
        cross = S < w2 + w2
        e, x = [(e, x) for (q, _, e, x) in self.F["Pp"] if q == p][0]
        (v,) = self.one("Val")
        match = (v == e)
        d = {"Wt": [(p, w)]}; i = {"Mk": [(u, p) for u in own], "Wt": [(p, w2)]}
        if cross and match:
            d["Pst"] = [(p, "PENDING")]; i["Pst"] = [(p, "COMMITTED")]; d["Val"] = [(v,)]; i["Val"] = [(x,)]
        elif cross:
            d["Pst"] = [(p, "PENDING")]; i["Pst"] = [(p, "FAILED")]
        self.commit(d, i)
        return self.pst(p)[0]
    def revoke(self, h, p):
        if self.pst(p) != ["PENDING"]: return "REFUSED"
        w = sum(self.wt(p))
        rmset = [(u, p) for (u, x) in self.F["Own"] if x == h and (u, p) in self.F["Mk"]]
        self.commit({"Mk": rmset, "Wt": [(p, w)]}, {"Wt": [(p, w - len(rmset))]}); return "OK"
    def withdraw(self, h, p):
        if self.pst(p) != ["PENDING"] or not any(q == p and pr == h for (q, pr, _, _) in self.F["Pp"]): return "REFUSED"
        self.commit({"Pst": [(p, "PENDING")]}, {"Pst": [(p, "WITHDRAWN")]}); return "OK"
    def obs(self, units, pids, holders):
        (v,) = self.one("Val")
        return (v, tuple(tuple(self.pst(p)) for p in pids),
                tuple((self.wt(p) or [0])[0] for p in pids),
                tuple(frozenset(u for (u, x) in self.F["Own"] if x == h) for h in holders),
                tuple(frozenset(q for (x, q) in self.F["Mk"] if x == u) for u in units))

def joint_obs(j, units, pids, holders):
    return (j.v, tuple((j.props[p]["status"],) if p in j.props else () for p in pids),
            tuple(j.weight(p) for p in pids),
            tuple(frozenset(j.units(h)) for h in holders),
            tuple(frozenset(j.marks[u]) for u in units))

def run_umr(S, depth, maxp=2):
    holders = ("h1", "h2", "h3")
    T = {u: holders[(u - 1) % 2] for u in range(1, S + 1)}   # h3 starts with nothing
    pids = list(range(1, maxp + 2))
    units = list(range(1, S + 1))
    steps = 0
    def ops():
        out = []
        for h in holders:
            for u in units:
                for g in holders: out.append(("transfer", (h, u, g)))
            for e in (0, 1):
                for x in (0, 1): out.append(("propose", (h, e, x)))
            for p in pids:
                out += [("approve", (h, p)), ("revoke", (h, p)), ("withdraw", (h, p))]
        return out
    OPS = ops()
    seen = {}
    def rec(j, k, d):
        nonlocal steps
        if d == 0: return
        kk = repr((sorted(j.owner.items()), sorted((u, sorted(m)) for u, m in j.marks.items()),
                   sorted((p, sorted(x.items())) for p, x in j.props.items()), j.v, j.next, sorted(j.commit_marks.items())))
        if seen.get(kk, -1) >= d: return
        seen[kk] = d
        for name, a in OPS:
            if name == "propose" and j.next > maxp: continue   # model bound on proposals
            j2, k2 = j.clone(), Umr.__new__(Umr); k2.F = dict(k.F)
            r1 = getattr(j2, name)(*a); r2 = getattr(k2, name)(*a)
            r1n = "OK" if (name in ("transfer", "revoke", "withdraw") and r1 == "OK") else r1
            assert r1n == r2, (name, a, r1, r2)
            assert joint_obs(j2, units, pids, holders) == k2.obs(units, pids, holders), (name, a)
            # template invariants Hc and Wt exact
            for h in holders:
                n = len(j2.units(h)); assert k2.hc(h) == ([n] if n else []), ("Hc", h)
            steps += 1
            rec(j2, k2, d - 1)
    rec(Joint(T, 0, maxp), Umr(T, 0), depth)
    return steps

# ---------------- K_bid ----------------
NIL = -1
class Bid:
    def __init__(self, R, dl, W):
        self.F = {"Par": fs((R, dl, W)), "Now": fs((0,)), "Cl": fs(), "Win": fs(), "Bd": fs(), "Pv": fs(), "Nt": fs(),
                  "Tl": fs(), "Ls": fs()}
    def g(self, h): return self.F[h]
    def commit(self, d, i):
        for h in set(d) | set(i):
            self.F[h] = (self.F[h] - fs(*d.get(h, ()))) | fs(*i.get(h, ()))
    def tl(self): return [y for (y,) in self.F["Tl"]]
    def bd(self, x): return [a for (b, a) in self.F["Bd"] if b == x]
    def pv(self, x): return [y for (b, y) in self.F["Pv"] if b == x]
    def nt(self, x): return [y for (b, y) in self.F["Nt"] if b == x]
    def place(self, x, amt):
        if self.F["Cl"]: return "CLOSED"
        (R, dl, W), = self.F["Par"]
        tl = self.tl()
        if (not tl and amt < R) or (tl and amt < self.bd(tl[0])[0] + dl): return "TOO_LOW"
        (now,), = self.F["Now"]
        d = {"Ls": list(self.F["Ls"])}; i = {"Ls": [(now,)]}
        def add(dd, h, *rows): dd.setdefault(h, []).extend(rows)
        if not tl:   # E
            add(i, "Bd", (x, amt)); add(i, "Pv", (x, NIL)); add(i, "Nt", (x, NIL)); add(i, "Tl", (x,))
        elif tl[0] == x:   # T
            add(d, "Bd", (x, self.bd(x)[0])); add(i, "Bd", (x, amt))
        elif not self.bd(x):   # A
            y = tl[0]
            add(d, "Nt", (y, NIL)); add(d, "Tl", (y,))
            add(i, "Bd", (x, amt)); add(i, "Pv", (x, y)); add(i, "Nt", (x, NIL)); add(i, "Nt", (y, x)); add(i, "Tl", (x,))
        else:   # M
            y = tl[0]; p = self.pv(x)[0]; q = self.nt(x)[0]
            add(d, "Bd", (x, self.bd(x)[0])); add(d, "Pv", (x, p)); add(d, "Nt", (x, q)); add(d, "Pv", (q, x))
            add(d, "Nt", (y, NIL)); add(d, "Tl", (y,))
            if p != NIL: add(d, "Nt", (p, x)); add(i, "Nt", (p, q))
            add(i, "Pv", (q, p)); add(i, "Bd", (x, amt)); add(i, "Pv", (x, y)); add(i, "Nt", (x, NIL)); add(i, "Nt", (y, x)); add(i, "Tl", (x,))
        self.commit(d, i); return "OK"
    def retract(self, x):
        if self.F["Cl"]: return "CLOSED"
        if not self.bd(x): return "ABSENT"
        (R, dl, W), = self.F["Par"]; (now,), = self.F["Now"]
        if x in self.tl() and any(now - t0 < W for (t0,) in self.F["Ls"]): return "LOCKED"
        p = self.pv(x)[0]; q = self.nt(x)[0]
        d = {"Bd": [(x, self.bd(x)[0])], "Pv": [(x, p)], "Nt": [(x, q)]}; i = {}
        if p != NIL: d["Nt"].append((p, x)); i.setdefault("Nt", []).append((p, q))
        if q != NIL: d["Pv"].append((q, x)); i.setdefault("Pv", []).append((q, p))
        if x in self.tl():
            d["Tl"] = [(x,)]; d["Ls"] = list(self.F["Ls"])
            if p != NIL: i["Tl"] = [(p,)]; i["Ls"] = [(now,)]
        self.commit(d, i); return "OK"
    def tick(self):
        (t,), = self.F["Now"]; self.commit({"Now": [(t,)]}, {"Now": [(t + 1,)]}); return "OK"
    def close(self):
        if self.F["Cl"]: return "CLOSED"
        self.commit({}, {"Cl": [(1,)], "Win": [(y,) for y in self.tl()]}); return "OK"
    def abstract(self):
        tl = self.tl(); order = []
        if tl:
            b = tl[0]
            while b != NIL:
                order.append(b); b = self.pv(b)[0]
                assert len(order) < 20
            order.reverse()
        (now,), = self.F["Now"]
        ls = [t for (t,) in self.F["Ls"]]
        win = [w for (w,) in self.F["Win"]]
        return (now, bool(self.F["Cl"]), win[0] if win else None, tuple((b, self.bd(b)[0]) for b in order),
                ls[0] if ls else None, len(self.F["Bd"]), len(self.F["Pv"]), len(self.F["Nt"]))

def book_abs(k):
    o = k.order()
    return (k.now, k.closed, k.winner, tuple((b, k.amt[b]) for b in o), k.led_since, len(o), len(o), len(o))

def run_bid(R, dl, W, depth, bidders=(0, 1, 2), amts=range(0, 8)):
    steps = 0
    OPS = [("place", (b, a)) for b in bidders for a in amts] + [("retract", (b,)) for b in bidders] + [("tick", ()), ("close", ())]
    seen = {}
    def key(k): return (repr(book_abs(k)),)
    def rec(k, t, d):
        nonlocal steps
        if d == 0: return
        kk = key(k)
        if seen.get(kk, -1) >= d: return
        seen[kk] = d
        for name, a in OPS:
            k2 = k.clone(); t2 = Bid.__new__(Bid); t2.F = dict(t.F)
            r1 = getattr(k2, name)(*a); r2 = getattr(t2, name)(*a)
            assert r1 == r2, (name, a, r1, r2)
            assert book_abs(k2) == t2.abstract(), (name, a, book_abs(k2), t2.abstract())
            # observers
            assert (t2.tl() or [None])[0] == k2.leader()
            steps += 1
            rec(k2, t2, d - 1)
    rec(Book(R, dl, W), Bid(R, dl, W), depth)
    return steps

if __name__ == "__main__":
    for S, dep in ((3, 5), (4, 4), (5, 4)):
        print(f"K_umr vs Joint: S={S} depth={dep} proposals<=2 holders h1..h3 values {{0,1}}: {run_umr(S, dep)} steps OK", flush=True)
    for R, dl, W, dep in ((1, 1, 1, 5), (1, 2, 2, 5), (2, 1, 0, 5), (0, 3, 1, 5), (10, 5, 2, 4)):
        print(f"K_bid vs Book: R={R} delta={dl} W={W} depth={dep} bidders 0..2 amounts 0..7: {run_bid(R, dl, W, dep)} steps OK", flush=True)
