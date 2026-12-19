#!/usr/bin/env python3
"""Bounded executable models for inventions-v5.md, items V5-1 .. V5-8.

Each section builds the item's own operations, explores every run within the
stated bounds (exhaustive DFS over operation sequences), and asserts the
item's invariants, guarantees and numbered proof obligations after every step.
Run: python inventions-v5-model.py      (prints one verdict line per item)
"""
import itertools
import sys
import time
from bisect import bisect_left, insort
from collections import Counter

FAIL = []


def req(cond, item, msg):
    if not cond:
        raise AssertionError(f"[{item}] {msg}")


def dfs(state, ops, check, depth, stats):
    stats["states"] += 1
    check(state)
    if depth == 0:
        return
    for _label, fn in ops(state):
        s2 = state.clone()
        fn(s2)
        dfs(s2, ops, check, depth - 1, stats)


def canon(o):
    if isinstance(o, dict):
        return tuple(sorted(((canon(k), canon(v)) for k, v in o.items()), key=repr))
    if isinstance(o, (set, frozenset)):
        return ("set",) + tuple(sorted((canon(x) for x in o), key=repr))
    if isinstance(o, (list, tuple)):
        return tuple(canon(x) for x in o)
    return o


def dfs_memo(state, ops, check, depth, stats, seen=None):
    """Exhaustive over all runs of <= depth ops: a state already explored with at
    least as much remaining depth has an identical set of continuations (the key
    includes all ghost variables), so it is not re-explored."""
    if seen is None:
        seen = {}
    key = canon(state.__dict__)
    if seen.get(key, -1) >= depth:
        return
    seen[key] = depth
    stats["states"] += 1
    check(state)
    if depth == 0:
        return
    for _label, fn in ops(state):
        s2 = state.clone()
        fn(s2)
        dfs_memo(s2, ops, check, depth - 1, stats, seen)


# ---------------------------------------------------------------------------
# V5-1  Gap-bounded coverage set
# ---------------------------------------------------------------------------
def cov(P, L, r):
    if not P:
        return False
    P = sorted(P)
    if P[0] > r or P[-1] < L - r:
        return False
    return all(b - a <= 2 * r for a, b in zip(P, P[1:]))


class CoverSet:
    def __init__(self, L, r, P0):
        assert cov(P0, L, r)
        self.L, self.r = L, r
        self.P = sorted(P0)
        self.red = sum(1 for x in self.P if self._local(self.P, x))

    def clone(self):
        c = CoverSet.__new__(CoverSet)
        c.L, c.r, c.P, c.red = self.L, self.r, list(self.P), self.red
        return c

    @staticmethod
    def _nbrs(P, x):
        i = bisect_left(P, x)
        pred = P[i - 1] if i > 0 else None
        succ = P[i + 1] if i + 1 < len(P) else None
        return pred, succ

    def _local(self, P, x):
        pred, succ = self._nbrs(P, x)
        L, r = self.L, self.r
        if pred is None and succ is None:
            return False
        if pred is None:
            return succ <= r
        if succ is None:
            return pred >= L - r
        return succ - pred <= 2 * r

    def _apply(self, removed, added):
        old = self.P
        new = sorted((set(old) - set(removed)) | set(added))
        aff = set(removed) | set(added)
        for c in list(aff):
            if c in old:
                aff.update(p for p in self._nbrs(old, c) if p is not None)
        for c in list(set(added)):
            aff.update(p for p in self._nbrs(new, c) if p is not None)
        delta = -sum(1 for p in aff if p in old and self._local(old, p))
        delta += sum(1 for p in aff if p in new and self._local(new, p))
        self.P = new
        self.red += delta

    def add(self, x):
        if not (0 <= x <= self.L):
            return "OUT_OF_RANGE"
        if x in self.P:
            return "DUP"
        self._apply([], [x])
        return "OK"

    def remove(self, x):
        if x not in self.P:
            return "ABSENT"
        if not self._local(self.P, x):
            return "REFUSED"
        self._apply([x], [])
        return "OK"

    def move(self, x, y):
        if x not in self.P:
            return "ABSENT"
        if not (0 <= y <= self.L):
            return "OUT_OF_RANGE"
        if y in self.P:
            return "DUP"
        cand = (set(self.P) - {x}) | {y}
        if not cov(cand, self.L, self.r):
            return "REFUSED"
        self._apply([x], [y])
        return "OK"

    def is_removable(self, x):
        return x in self.P and self._local(self.P, x)

    def max_gap(self):
        return max((b - a for a, b in zip(self.P, self.P[1:])), default=0)


def v51_check_state(s):
    req(cov(s.P, s.L, s.r), "V5-1", f"coverage broken {s.P}")
    brute = [x for x in s.P if cov(set(s.P) - {x}, s.L, s.r)]
    req(s.red == len(brute), "V5-1", "redundant_count mismatch")
    for x in range(-1, s.L + 2):
        req(s.is_removable(x) == (x in brute), "V5-1", "is_removable mismatch")
    mg = max((b - a for a, b in zip(s.P, s.P[1:])), default=0)
    req(s.max_gap() == mg, "V5-1", "max_gap")


def v51_step(s, op, args):
    before = list(s.P)
    res = getattr(s, op)(*args)
    if res != "OK":
        req(s.P == before, "V5-1", "refusal changed state")
    if op == "remove" and args[0] in before:
        req((res == "OK") == cov(set(before) - {args[0]}, s.L, s.r), "V5-1", "remove iff cov")
    if op == "move" and args[0] in before and 0 <= args[1] <= s.L and args[1] not in before:
        req((res == "OK") == cov((set(before) - {args[0]}) | {args[1]}, s.L, s.r),
            "V5-1", "move iff cov")
    if op == "add" and 0 <= args[0] <= s.L and args[0] not in before:
        req(res == "OK", "V5-1", "add of fresh in-range point must succeed")
    v51_check_state(s)
    return res


def v51_ops(s):
    L = s.L
    out = []
    for x in range(-1, L + 2):
        out.append(("add", (x,)))
        out.append(("remove", (x,)))
        for y in range(-1, L + 2):
            out.append(("move", (x, y)))
    return out


def run_v51():
    n_single = 0
    move_beats_remove = False
    for L in range(0, 7):
        for r in range(1, 4):
            pts = range(0, L + 1)
            for mask in range(1, 1 << (L + 1)):
                P = [p for p in pts if mask >> p & 1]
                if not cov(P, L, r):
                    continue
                s0 = CoverSet(L, r, P)
                v51_check_state(s0)
                for op, args in v51_ops(s0):
                    s = s0.clone()
                    res = v51_step(s, op, args)
                    n_single += 1
                    if op == "move" and res == "OK" and not s0.is_removable(args[0]):
                        move_beats_remove = True
    # sequences of length 3 from every covering initial state, L<=2, r in {1,2}
    n_seq = 0
    for L in range(0, 3):
        for r in (1, 2):
            for mask in range(1, 1 << (L + 1)):
                P = [p for p in range(L + 1) if mask >> p & 1]
                if not cov(P, L, r):
                    continue
                ops = v51_ops(CoverSet(L, r, P))
                for seq in itertools.product(ops, repeat=3):
                    s = CoverSet(L, r, P)
                    for op, args in seq:
                        v51_step(s, op, args)
                    n_seq += 1
    req(move_beats_remove, "V5-1", "PO-6 witness (move succeeds where remove refused) not found")
    return f"single-step from every covering state L<=6,r<=3: {n_single} op applications; " \
           f"all 3-op sequences L<=2,r<=2: {n_seq}"


# ---------------------------------------------------------------------------
# V5-2  Rollback-evident stamped map
# ---------------------------------------------------------------------------
class REM:
    def __init__(self):
        self.e = 0
        self.cur = []        # (issuing epoch, seq, key, value)
        self.sd = 0
        self.F = []          # F[e'] = durable fork point at the crash ending epoch e'
        self.stamps = []     # ghost: [stamp, witnessed-prefix identities, best status seen]

    def clone(self):
        c = REM.__new__(REM)
        c.e, c.cur, c.sd, c.F = self.e, list(self.cur), self.sd, list(self.F)
        c.stamps = [[a, b, d] for a, b, d in self.stamps]
        return c

    def _ids(self, n):
        return tuple((w[0], w[1]) for w in self.cur[:n])

    def _issue(self, st):
        self.stamps.append([st, self._ids(st[1]), None])
        return st

    def put(self, k, v):
        s = len(self.cur) + 1
        self.cur.append((self.e, s, k, v))
        return self._issue((self.e, s))

    def sync(self):
        self.sd = len(self.cur)

    def flush(self, j):
        if self.sd < j <= len(self.cur):
            self.sd = j

    def crash(self):
        dev = list(self.cur[: self.sd])
        self.F.append(self.sd)      # atomic fork-record append == epoch bump
        self.cur = self.cur[: self.sd]
        self.e += 1
        req(self.cur == dev, "V5-2", "recovery != durable prefix")

    def get(self, k):
        val = None
        for w in self.cur:
            if w[2] == k:
                val = w[3]
        return val, self._issue((self.e, len(self.cur)))

    def validate(self, st):
        e2, s = st
        if e2 > self.e or s < 0:
            return "INVALID"
        if e2 == self.e:
            if s > len(self.cur):
                return "INVALID"
            return "DURABLE" if s <= self.sd else "VOLATILE"
        return "DURABLE" if s <= self.F[e2] else "LOST"


def v52_check(m):
    req(m.e == len(m.F), "V5-2", "epoch == |F|")
    req(0 <= m.sd <= len(m.cur), "V5-2", "sd <= sv")
    req(all(a <= b for a, b in zip(m.F, m.F[1:])), "V5-2", "F monotone")
    if m.F:
        req(m.F[-1] <= m.sd, "V5-2", "F[last] <= sd")
    req([w[1] for w in m.cur] == list(range(1, len(m.cur) + 1)), "V5-2", "seq dense")
    for ent in m.stamps:
        st, pref, best = ent
        s = st[1]
        match = len(m.cur) >= s and m._ids(s) == pref
        spec = ("DURABLE" if s <= m.sd else "VOLATILE") if match else "LOST"
        got = m.validate(st)
        req(got == spec, "V5-2", f"validate {st} got {got} spec {spec}")
        if best == "DURABLE":
            req(got == "DURABLE", "V5-2", "durable stamp regressed")
        if best == "LOST":
            req(got == "LOST", "V5-2", "lost stamp revived")
        ent[2] = got
    req(m.validate((m.e + 1, 0)) == "INVALID", "V5-2", "future stamp")
    for k in ("a", "b"):
        exp = None
        for w in m.cur:
            if w[2] == k:
                exp = w[3]
        v, _ = m.clone().get(k)
        req(v == exp, "V5-2", "get value")


def v52_ops(m):
    out = [("put", lambda s, k=k, v=v: s.put(k, v)) for k, v in (("a", 0), ("a", 1), ("b", 0))]
    out.append(("sync", lambda s: s.sync()))
    for j in range(m.sd + 1, len(m.cur)):
        out.append(("flush", lambda s, j=j: s.flush(j)))
    out.append(("crash", lambda s: s.crash()))
    out.append(("get", lambda s: s.get("a")))
    out.append(("get", lambda s: s.get("b")))
    return out


def run_v52():
    st = {"states": 0}
    dfs(REM(), v52_ops, v52_check, 7, st)
    return f"all runs <= 7 ops over put(a,0|1),put(b,0),sync,flush(j),crash,get(a|b): {st['states']} states"


# ---------------------------------------------------------------------------
# V5-3  Burn-on-open envelope store
# ---------------------------------------------------------------------------
def fp(p):
    return ("H", p)   # injective commitment stand-in


class Env:
    def __init__(self):
        self.next_id = 1
        self.t = 0
        self.env = {}          # id -> [payload|None, fp, status, info]
        self.delivered = Counter()   # ghost
        self.sealed_payload = {}     # ghost
        self.fp0 = {}                # ghost

    def clone(self):
        c = Env.__new__(Env)
        c.next_id, c.t = self.next_id, self.t
        c.env = {k: list(v) for k, v in self.env.items()}
        c.delivered = Counter(self.delivered)
        c.sealed_payload = dict(self.sealed_payload)
        c.fp0 = dict(self.fp0)
        return c

    def seal(self, p):
        self.t += 1
        i = self.next_id
        self.next_id += 1
        self.env[i] = [p, fp(p), "SEALED", None]
        self.sealed_payload[i] = p
        self.fp0[i] = fp(p)
        return i

    def open(self, i, rdr, crash_after_mark=False, crash_before_mark=False):
        self.t += 1
        if i not in self.env:
            return ("UNKNOWN",)
        rec = self.env[i]
        if rec[2] == "OPENED":
            return ("ALREADY_OPENED",) + rec[3]
        if rec[2] == "DESTROYED":
            return ("DESTROYED",)
        if crash_before_mark:
            return None
        p = rec[0]
        rec[0], rec[2], rec[3] = None, "OPENED", (self.t, rdr)  # one atomic block write
        if crash_after_mark:
            return None
        self.delivered[i] += 1
        req(p == self.sealed_payload[i], "V5-3", "wrong payload")
        return ("PAYLOAD", p)

    def destroy(self, i):
        self.t += 1
        if i not in self.env:
            return "UNKNOWN"
        rec = self.env[i]
        if rec[2] != "SEALED":
            return "NOT_SEALED"
        rec[0], rec[2], rec[3] = None, "DESTROYED", (self.t,)
        return "OK"


def v53_check(s):
    req(set(s.env) == set(range(1, s.next_id)), "V5-3", "ids dense, never reused")
    for i, (p, f, stt, info) in s.env.items():
        req(s.delivered[i] <= 1, "V5-3", "delivered twice")
        req(f == s.fp0[i], "V5-3", "fingerprint changed")
        if stt == "SEALED":
            req(p == s.sealed_payload[i] and s.delivered[i] == 0, "V5-3", "sealed payload")
        else:
            req(p is None, "V5-3", "burn: payload retained")
        if s.delivered[i]:
            req(stt == "OPENED", "V5-3", "delivered but not OPENED")
    for i in s.env:
        for j in s.env:
            req((s.env[i][1] == s.env[j][1]) == (s.sealed_payload[i] == s.sealed_payload[j]),
                "V5-3", "fp equality")


def v53_ops(s):
    out = [("seal", lambda x, p=p: x.seal(p)) for p in ("x", "y")] if s.next_id <= 3 else []
    for i in range(1, s.next_id + 1):
        for r in ("r1", "r2"):
            out.append(("open", lambda x, i=i, r=r: v53_open(x, i, r, 0)))
            out.append(("open_cam", lambda x, i=i, r=r: v53_open(x, i, r, 1)))
            out.append(("open_cbm", lambda x, i=i, r=r: v53_open(x, i, r, 2)))
        out.append(("destroy", lambda x, i=i: v53_destroy(x, i)))
    return out


def v53_open(x, i, r, mode):
    before = x.env.get(i, [None, None, None, None])[:]
    res = x.open(i, r, crash_after_mark=(mode == 1), crash_before_mark=(mode == 2))
    if before[2] == "OPENED":
        req(res == ("ALREADY_OPENED",) + before[3], "V5-3", "re-open must report first open")
        req(x.env[i] == before, "V5-3", "re-open changed state")
    if before[2] == "SEALED":
        if mode == 2:
            req(x.env[i] == before, "V5-3", "crash before mark changed state")
        else:
            req(x.env[i][2] == "OPENED" and x.env[i][3][1] == r, "V5-3", "mark")


def v53_destroy(x, i):
    before = x.env.get(i, [None, None, None, None])[:]
    res = x.destroy(i)
    if before[2] in ("OPENED", "DESTROYED"):
        req(res == "NOT_SEALED" and x.env[i] == before, "V5-3", "terminal status changed")


def run_v53():
    st = {"states": 0}
    dfs(Env(), v53_ops, v53_check, 5, st)
    return f"all runs <= 5 ops, payloads {{x,y}}, <=3 envelopes, readers {{r1,r2}}, " \
           f"crash before/after mark: {st['states']} states"


# ---------------------------------------------------------------------------
# V5-4  Refit-continuity assemblies
# ---------------------------------------------------------------------------
class Fleet:
    def __init__(self, k, theta, spares, unseen):
        self.k, self.theta = k, theta
        self.assets = {}   # id -> dict
        self.chains = {}   # chain id -> live id or None
        self.loc = {s: "SPARE" for s in spares}
        self.unseen = set(unseen)
        self.next_id = 1

    def clone(self):
        c = Fleet.__new__(Fleet)
        c.k, c.theta = self.k, self.theta
        c.assets = {a: dict(d) for a, d in self.assets.items()}
        c.chains = dict(self.chains)
        c.loc = dict(self.loc)
        c.unseen = set(self.unseen)
        c.next_id = self.next_id
        return c

    def _mint(self, slots, pred, chain):
        a = self.next_id
        self.next_id += 1
        self.assets[a] = dict(status="LIVE", slots=tuple(slots), base=tuple(slots),
                              pred=pred, succ=None, chain=chain)
        for s in slots:
            self.loc[s] = a
        self.chains[chain] = a
        return a

    def receive(self, s):
        if s not in self.unseen:
            return "REFUSED"
        self.unseen.discard(s)
        self.loc[s] = "SPARE"
        return "OK"

    def commission(self, parts):
        if len(parts) != self.k or len(set(parts)) != self.k or \
                any(self.loc.get(p) != "SPARE" for p in parts):
            return "REFUSED"
        return ("OK", self._mint(parts, None, ("c", self.next_id)))

    def retained(self, slots, base):
        return sum(1 for x, y in zip(slots, base) if x == y)

    def refit(self, a, changes):
        A = self.assets.get(a)
        if A is None or A["status"] != "LIVE":
            return "REFUSED"
        news = list(changes.values())
        if len(set(news)) != len(news) or any(self.loc.get(p) != "SPARE" for p in news) \
                or any(not (0 <= i < self.k) for i in changes):
            return "REFUSED"
        if not changes:
            return ("KEPT", a)
        cur = list(A["slots"])
        for i, p in changes.items():
            self.loc[cur[i]] = "SPARE"
            cur[i] = p
        if self.retained(cur, A["base"]) >= self.k - self.theta:
            A["slots"] = tuple(cur)
            for p in news:
                self.loc[p] = a
            return ("KEPT", a)
        A["status"] = "RETIRED"
        b = self._mint(cur, a, A["chain"])
        A["succ"] = b
        return ("REMINTED", b)

    def certify(self, a):
        A = self.assets.get(a)
        if A is None or A["status"] != "LIVE":
            return "REFUSED"
        A["base"] = A["slots"]
        return "OK"

    def decommission(self, a):
        A = self.assets.get(a)
        if A is None or A["status"] != "LIVE":
            return "REFUSED"
        A["status"] = "RETIRED"
        for s in A["slots"]:
            self.loc[s] = "SPARE"
        self.chains[A["chain"]] = None
        return "OK"

    def scrap(self, s):
        if self.loc.get(s) != "SPARE":
            return "REFUSED"
        self.loc[s] = "SCRAPPED"
        return "OK"

    def current(self, a):
        return self.chains[self.assets[a]["chain"]]

    def lineage(self, a):
        out = []
        while a is not None:
            out.append(a)
            a = self.assets[a]["pred"]
        return out


def v54_check(f):
    live = {a: A for a, A in f.assets.items() if A["status"] == "LIVE"}
    seen = Counter()
    for a, A in live.items():
        req(len(set(A["slots"])) == f.k, "V5-4", "k distinct parts")
        req(f.retained(A["slots"], A["base"]) >= f.k - f.theta, "V5-4", "identity condition I2")
        req(A["succ"] is None, "V5-4", "live has no successor")
        for s in A["slots"]:
            seen[s] += 1
            req(f.loc[s] == a, "V5-4", "loc consistency")
    req(all(c == 1 for c in seen.values()), "V5-4", "part in two live assets")
    for s, l in f.loc.items():
        if l not in ("SPARE", "SCRAPPED"):
            req(s in live.get(l, {"slots": ()})["slots"], "V5-4", "loc points to non-holder")
    for a, A in f.assets.items():
        req(1 <= a < f.next_id, "V5-4", "id range")
        if A["succ"] is not None:
            req(f.assets[A["succ"]]["pred"] == a and A["status"] == "RETIRED", "V5-4", "succ/pred")
            req(f.assets[A["succ"]]["chain"] == A["chain"], "V5-4", "chain")
        if A["pred"] is not None:
            req(f.assets[A["pred"]]["succ"] == a, "V5-4", "pred/succ")
        # brute current
        b = a
        while f.assets[b]["succ"] is not None:
            b = f.assets[b]["succ"]
        brute = b if f.assets[b]["status"] == "LIVE" else None
        req(f.current(a) == brute, "V5-4", "current()")
        lin = f.lineage(a)
        req(len(set(lin)) == len(lin) and all(x > y for x, y in zip(lin, lin[1:])), "V5-4", "lineage")


def v54_ops(f):
    out = []
    spares = sorted(s for s, l in f.loc.items() if l == "SPARE")
    for s in sorted(f.unseen):
        out.append(("receive", lambda x, s=s: x.receive(s)))
    for s in spares:
        out.append(("scrap", lambda x, s=s: x.scrap(s)))
    for parts in itertools.permutations(spares, f.k):
        if list(parts) == sorted(parts):   # order of slots is irrelevant to checks; prune
            out.append(("commission", lambda x, p=parts: x.commission(list(p))))
    for a, A in f.assets.items():
        if A["status"] != "LIVE":
            continue
        out.append(("certify", lambda x, a=a: x.certify(a)))
        out.append(("decommission", lambda x, a=a: x.decommission(a)))
        for n in range(1, f.k + 1):
            for idx in itertools.combinations(range(f.k), n):
                for ps in itertools.permutations(spares, n):
                    out.append(("refit", lambda x, a=a, ch=dict(zip(idx, ps)): v54_refit(x, a, ch)))
    return out


def v54_refit(x, a, ch):
    A = dict(x.assets[a])
    cur = list(A["slots"])
    for i, p in ch.items():
        cur[i] = p
    keep = x.retained(cur, A["base"]) >= x.k - x.theta
    res = x.refit(a, ch)
    req(res[0] == ("KEPT" if keep else "REMINTED"), "V5-4", "PO: keep iff retained >= k-theta")
    if not keep:
        b = res[1]
        req(x.assets[b]["base"] == tuple(cur) and x.assets[a]["slots"] == A["slots"],
            "V5-4", "remint base / retired final config")
    for p in A["slots"]:
        if p not in cur:
            req(x.loc[p] == "SPARE", "V5-4", "removed part to SPARE")


def run_v54():
    tot = 0
    for k, theta, depth in ((2, 0, 5), (2, 1, 5), (3, 1, 4), (3, 2, 4)):
        st = {"states": 0}
        dfs_memo(Fleet(k, theta, range(1, k + 3), [k + 3]), v54_ops, v54_check, depth, st)
        tot += st["states"]
    return f"(k,theta,depth) in (2,0,5),(2,1,5),(3,1,4),(3,2,4), spares 1..k+2, one unseen serial: {tot} states"


# ---------------------------------------------------------------------------
# V5-5  Coupled lending token buckets (composition)
# ---------------------------------------------------------------------------
class Buckets:
    def __init__(self, CA, CB, rA, rB):
        self.CA, self.CB, self.rA, self.rB = CA, CB, rA, rB
        self.a, self.b, self.h, self.d = CA, CB, 0, 0
        self.beta = 0
        self.consA = self.consB = self.over = self.ticks = 0
        self.beta_last_borrow = 0
        self.a0, self.b0 = CA, CB

    def clone(self):
        c = Buckets.__new__(Buckets)
        c.__dict__.update(self.__dict__)
        return c

    # owner OA
    def consume_A(self, n):
        if n < 1 or n > self.a + self.h:
            return "DENIED"
        x = min(n, self.a)
        self.a -= x
        self.h -= n - x
        self.consA += n
        return "OK"

    def borrow(self, m):
        if m < 1 or self.d + m > self.beta or m > self.b:
            return "DENIED"
        self.b -= m
        self.h += m
        self.d += m
        self.beta_last_borrow = self.beta
        return "OK"

    def _to_b(self, x):
        y = min(x, self.CB - self.b)
        self.b += y
        self.over += x - y

    def return_unspent(self):
        self._to_b(self.h)
        self.d -= self.h
        self.h = 0
        return "OK"

    # owner OB
    def consume_B(self, n):
        if n < 1 or n > self.b:
            return "DENIED"
        self.b -= n
        self.consB += n
        return "OK"

    def set_offer(self, beta):
        self.beta = beta
        return "OK"

    def recall(self):
        return self.return_unspent()

    # environment
    def tick(self):
        r = min(self.rA, self.d - self.h)
        self.d -= r
        rest = self.rA - r
        y = min(rest, self.CA - self.a)
        self.a += y
        self.over += rest - y
        self._to_b(r + self.rB)
        self.ticks += 1
        return "OK"


OWN_A = {"consume_A", "borrow", "return_unspent"}
OWN_B = {"consume_B", "set_offer", "recall"}


def v55_check(s):
    req(0 <= s.a <= s.CA and 0 <= s.b <= s.CB, "V5-5", "bucket bounds")
    req(0 <= s.h <= s.d, "V5-5", "0 <= h <= d")
    req(s.d <= s.beta_last_borrow, "V5-5", "debt <= offer at last borrow")
    lhs = s.a + s.b + s.h + s.consA + s.consB + s.over
    req(lhs == s.a0 + s.b0 + s.ticks * (s.rA + s.rB), "V5-5", "conservation")
    req(s.consA + s.consB <= s.CA + s.CB + s.ticks * (s.rA + s.rB), "V5-5", "aggregate rate")


def v55_op(s, name, args):
    before = s.clone()
    res = getattr(s, name)(*args)
    if name in OWN_B:
        req(s.a == before.a, "V5-5", "B-owned op changed a")
    if name in OWN_A:
        req(s.beta == before.beta, "V5-5", "A-owned op changed offer")
        if name == "consume_A":
            req(s.b == before.b, "V5-5", "consume_A changed b")
    if name == "borrow":
        ok = args[0] >= 1 and before.d + args[0] <= before.beta and args[0] <= before.b
        req((res == "OK") == ok, "V5-5", "borrow iff within offer and b")
    if name == "consume_B":
        req(s.h == before.h and s.d == before.d, "V5-5", "consume_B touched loan")
    return res


def v55_ops(s):
    out = []
    for n in (1, 2):
        out.append(("cA", lambda x, n=n: v55_op(x, "consume_A", (n,))))
        out.append(("cB", lambda x, n=n: v55_op(x, "consume_B", (n,))))
        out.append(("bor", lambda x, n=n: v55_op(x, "borrow", (n,))))
    for beta in (0, 1, 2):
        out.append(("off", lambda x, b=beta: v55_op(x, "set_offer", (b,))))
    out.append(("ret", lambda x: v55_op(x, "return_unspent", ())))
    out.append(("rec", lambda x: v55_op(x, "recall", ())))
    out.append(("tick", lambda x: v55_op(x, "tick", ())))
    return out


def v55_fresh(s):
    """PO-5: with only ticks, consume_B and own-token consume_A, spent debt = max(0, s0 - t*rA)."""
    s0 = s.d - s.h

    def rec(x, t, depth):
        req(x.d - x.h == max(0, s0 - t * x.rA), "V5-5", "debt repayment schedule")
        if depth == 0:
            return
        for nm, args in (("tick", ()), ("consume_B", (1,)), ("consume_A", (1,))):
            if nm == "consume_A" and x.a < 1:
                continue
            y = x.clone()
            getattr(y, nm)(*args)
            rec(y, t + (nm == "tick"), depth - 1)
    rec(s, 0, 3)


def run_v55():
    tot = 0
    for CA, CB, rA, rB in itertools.product((1, 2), (1, 2), (1, 2), (1,)):
        st = {"states": 0}

        def chk(x):
            v55_check(x)
            v55_fresh(x)
        dfs_memo(Buckets(CA, CB, rA, rB), v55_ops, chk, 8, st)
        tot += st["states"]
    return f"C_A,C_B in {{1,2}}, rho_A in {{1,2}}, rho_B=1, all runs <= 8 ops (+3-step repayment " \
           f"lookahead from every state): {tot} states"


# ---------------------------------------------------------------------------
# V5-6  Cross-owner pinned catalog references (composition)
# ---------------------------------------------------------------------------
class Cat:
    def __init__(self, entries, docs, maxv):
        self.E, self.D, self.maxv = entries, docs, maxv
        self.docs = {}       # X store: d -> set((e,v))
        self.entries = {}    # Y store: e -> dict(status, ver: {v: content|None}, latest)
        self.pins = set()    # Y store: (d,e,v)
        self.reconciled = True   # ghost: no X op interrupted since last full reconcile
        self.c = 0

    def clone(self):
        n = Cat.__new__(Cat)
        n.E, n.D, n.maxv, n.c = self.E, self.D, self.maxv, self.c
        n.docs = {d: set(s) for d, s in self.docs.items()}
        n.entries = {e: dict(status=x["status"], ver=dict(x["ver"]), latest=x["latest"])
                     for e, x in self.entries.items()}
        n.pins = set(self.pins)
        n.reconciled = self.reconciled
        return n

    # ---- Y (catalog owner)
    def create_entry(self, e):
        if e in self.entries:
            return "REFUSED"
        self.c += 1
        self.entries[e] = dict(status="ACTIVE", ver={1: ("c", self.c)}, latest=1)
        return "OK"

    def publish(self, e):
        x = self.entries.get(e)
        if not x or x["status"] != "ACTIVE" or x["latest"] >= self.maxv:
            return "REFUSED"
        self.c += 1
        x["latest"] += 1
        x["ver"][x["latest"]] = ("c", self.c)
        return "OK"

    def deprecate(self, e):
        x = self.entries.get(e)
        if not x or x["status"] != "ACTIVE":
            return "REFUSED"
        x["status"] = "DEPRECATED"
        return "OK"

    def npins(self, e, v):
        return sum(1 for p in self.pins if p[1:] == (e, v))

    def retire_version(self, e, v):
        x = self.entries.get(e)
        if not x or v not in x["ver"] or x["ver"][v] is None or self.npins(e, v) > 0 \
                or (x["status"] == "ACTIVE" and v == x["latest"]):
            return "REFUSED"
        x["ver"][v] = None
        return "OK"

    def retire_entry(self, e):
        x = self.entries.get(e)
        if not x or x["status"] != "DEPRECATED" or any(p[1] == e for p in self.pins):
            return "REFUSED"
        x["status"] = "RETIRED"
        for v in x["ver"]:
            x["ver"][v] = None
        return "OK"

    # ---- Y capability exposed to X
    def _pin(self, d, e, v):
        x = self.entries.get(e)
        if not x or x["status"] != "ACTIVE" or x["ver"].get(v) is None:
            return False
        self.pins.add((d, e, v))
        return True

    # ---- X (document owner)
    def create_doc(self, d):
        if d in self.docs:
            return "REFUSED"
        self.docs[d] = set()
        return "OK"

    def add_ref(self, d, e, v, crash_mid=False):
        if d not in self.docs or (e, v) in self.docs[d]:
            return "REFUSED"
        if not self._pin(d, e, v):          # write 1: Y store
            return "REFUSED"
        if crash_mid:
            self.reconciled = False
            return None
        self.docs[d].add((e, v))            # write 2: X store
        return "OK"

    def drop_ref(self, d, e, v, crash_mid=False):
        if d not in self.docs or (e, v) not in self.docs[d]:
            return "REFUSED"
        self.docs[d].discard((e, v))        # write 1: X store
        if crash_mid:
            self.reconciled = False
            return None
        self.pins.discard((d, e, v))        # write 2: Y store
        return "OK"

    def delete_doc(self, d, crash_after=None):
        if d not in self.docs:
            return "REFUSED"
        refs = sorted(self.docs.pop(d))     # write 1: X store
        for j, (e, v) in enumerate(refs):
            if crash_after is not None and j == crash_after:
                self.reconciled = False
                return None
            self.pins.discard((d, e, v))
        return "OK"

    def reconcile(self, partial=False):
        orphans = sorted(p for p in self.pins
                         if p[0] not in self.docs or p[1:] not in self.docs[p[0]])
        for p in orphans:
            self.pins.discard(p)
            if partial:
                return "PARTIAL"
        self.reconciled = True
        return "OK"

    def resolve(self, d, e, v):
        return self.entries[e]["ver"][v]


def v56_check(c):
    refs = {(d, e, v) for d, s in c.docs.items() for (e, v) in s}
    req(refs <= c.pins, "V5-6", "ref without pin")
    for (d, e, v) in refs:
        req(c.resolve(d, e, v) is not None, "V5-6", "dangling reference")
    for (d, e, v) in c.pins:
        req(c.entries[e]["ver"][v] is not None, "V5-6", "pin on retired version")
    for e, x in c.entries.items():
        if x["status"] == "ACTIVE":
            req(x["ver"][x["latest"]] is not None, "V5-6", "latest of ACTIVE retired")
    if c.reconciled:
        req(refs == c.pins, "V5-6", "pins == refs after reconcile")


def v56_y(c, name, *args):
    before = set(c.pins)
    getattr(c, name)(*args)
    req(c.pins == before, "V5-6", "Y op changed pins")


def v56_ops(c):
    out = []
    for e in c.E:
        for nm in ("create_entry", "publish", "deprecate", "retire_entry"):
            out.append((nm, lambda x, nm=nm, e=e: v56_y(x, nm, e)))
        for v in range(1, c.maxv + 1):
            out.append(("retire_version", lambda x, e=e, v=v: v56_y(x, "retire_version", e, v)))
    for d in c.D:
        out.append(("create_doc", lambda x, d=d: x.create_doc(d)))
        n = len(c.docs.get(d, ()))
        for j in [None] + list(range(n)):
            out.append(("delete_doc", lambda x, d=d, j=j: x.delete_doc(d, j)))
        for e in c.E:
            for v in range(1, c.maxv + 1):
                for cm in (False, True):
                    out.append(("add_ref", lambda x, d=d, e=e, v=v, cm=cm: x.add_ref(d, e, v, cm)))
                    out.append(("drop_ref", lambda x, d=d, e=e, v=v, cm=cm: x.drop_ref(d, e, v, cm)))
    out.append(("reconcile", lambda x: x.reconcile()))
    out.append(("reconcile_p", lambda x: x.reconcile(True)))
    return out


def run_v56():
    tot = 0
    for E, D, maxv, depth in ((("e1",), ("d1", "d2"), 2, 9), (("e1", "e2"), ("d1",), 2, 8)):
        st = {"states": 0}
        dfs_memo(Cat(E, D, maxv), v56_ops, v56_check, depth, st)
        tot += st["states"]
    return f"(1 entry, 2 docs, <=2 versions, <=9 ops) and (2 entries, 1 doc, <=2 versions, <=8 ops), " \
           f"crash between the two writes of every X op: {tot} states"


# ---------------------------------------------------------------------------
# V5-7  Unit-marked co-owned register
# ---------------------------------------------------------------------------
class Joint:
    def __init__(self, owner, v0, maxp):
        self.owner = dict(owner)          # unit -> holder
        self.S = len(owner)
        self.marks = {u: set() for u in owner}
        self.props = {}                   # pid -> dict
        self.v = v0
        self.maxp = maxp
        self.next = 1
        self.commit_marks = {}            # ghost
        self.last_new = v0                # ghost

    def clone(self):
        c = Joint.__new__(Joint)
        c.owner = dict(self.owner)
        c.S, c.v, c.maxp, c.next, c.last_new = self.S, self.v, self.maxp, self.next, self.last_new
        c.marks = {u: set(m) for u, m in self.marks.items()}
        c.props = {p: dict(d) for p, d in self.props.items()}
        c.commit_marks = dict(self.commit_marks)
        return c

    def units(self, h):
        return [u for u, o in self.owner.items() if o == h]

    def weight(self, p):
        return sum(1 for u in self.marks if p in self.marks[u])

    def transfer(self, h, u, g):
        if self.owner.get(u) != h or g == h:
            return "REFUSED"
        self.owner[u] = g                 # marks travel with the unit
        return "OK"

    def propose(self, h, exp, new):
        if not self.units(h) or self.next > self.maxp:
            return "REFUSED"
        p = self.next
        self.next += 1
        self.props[p] = dict(proposer=h, exp=exp, new=new, status="PENDING")
        return p

    def approve(self, h, p):
        P = self.props.get(p)
        if not P or P["status"] != "PENDING" or not self.units(h):
            return "REFUSED"
        for u in self.units(h):
            self.marks[u].add(p)
        if 2 * self.weight(p) > self.S:
            if self.v == P["exp"]:
                P["status"] = "COMMITTED"
                self.v = P["new"]
                self.last_new = P["new"]
                self.commit_marks[p] = frozenset(u for u in self.marks if p in self.marks[u])
            else:
                P["status"] = "FAILED"
        return P["status"]

    def revoke(self, h, p):
        P = self.props.get(p)
        if not P or P["status"] != "PENDING":
            return "REFUSED"
        for u in self.units(h):
            self.marks[u].discard(p)
        return "OK"

    def withdraw(self, h, p):
        P = self.props.get(p)
        if not P or P["status"] != "PENDING" or P["proposer"] != h:
            return "REFUSED"
        P["status"] = "WITHDRAWN"
        return "OK"


HOLDERS = ("h1", "h2", "h3")


def v57_check(j):
    for p, P in j.props.items():
        w = j.weight(p)
        req(0 <= w <= j.S, "V5-7", "weight bound")
        if P["status"] == "PENDING":
            req(2 * w <= j.S, "V5-7", "pending above threshold")
    req(j.v == j.last_new, "V5-7", "value == last committed new")
    cm = list(j.commit_marks.values())
    for x in cm:
        for y in cm:
            req(x & y, "V5-7", "committed quorums must share a unit")


def v57_wrap(j, name, *args):
    before = j.clone()
    res = getattr(j, name)(*args)
    for p, P in before.props.items():
        if P["status"] != "PENDING":
            req(j.props[p] == P, "V5-7", "terminal proposal changed")
    if name == "transfer":
        for p in before.props:
            req(j.weight(p) == before.weight(p), "V5-7", "transfer changed a weight")
    if name == "approve" and res in ("COMMITTED", "FAILED"):
        P = before.props[args[1]]
        req(P["status"] == "PENDING", "V5-7", "")
        req((res == "COMMITTED") == (before.v == P["exp"]), "V5-7", "commit iff CAS")
        req(2 * j.weight(args[1]) > j.S, "V5-7", "terminal without threshold")
    if name == "approve" and res == "PENDING":
        req(all(args[1] in j.marks[u] for u in j.units(args[0])), "V5-7", "approve marks all units")
    return res


def v57_ops(j):
    out = []
    for u in j.owner:
        for g in HOLDERS:
            out.append(("transfer", lambda x, u=u, g=g: v57_wrap(x, "transfer", x.owner[u], u, g)))
    for h in HOLDERS:
        for exp, new in ((0, 1), (1, 0), (0, 0)):
            out.append(("propose", lambda x, h=h, e=exp, n=new: v57_wrap(x, "propose", h, e, n)))
        for p in j.props:
            for nm in ("approve", "revoke", "withdraw"):
                out.append((nm, lambda x, nm=nm, h=h, p=p: v57_wrap(x, nm, h, p)))
    return out


def run_v57():
    tot = 0
    for owner, depth in (({1: "h1", 2: "h1", 3: "h2"}, 5), ({1: "h1", 2: "h2", 3: "h3", 4: "h3"}, 4)):
        st = {"states": 0}
        dfs_memo(Joint(owner, 0, 2), v57_ops, v57_check, depth, st)
        tot += st["states"]
    return f"S=3 (<=5 ops) and S=4 (<=4 ops), holders h1..h3, values {{0,1}}, <=2 proposals: {tot} states"


# ---------------------------------------------------------------------------
# V5-8  Lead-locked ascending bid book
# ---------------------------------------------------------------------------
class Book:
    def __init__(self, R, delta, W):
        self.R, self.delta, self.W = R, delta, W
        self.now = 0
        self.closed = False
        self.winner = None
        self.amt = {}            # bidder -> amount (active)
        self.prev, self.nxt = {}, {}
        self.head = self.tail = None
        self.led_since = None

    def clone(self):
        c = Book.__new__(Book)
        c.__dict__.update(self.__dict__)
        c.amt, c.prev, c.nxt = dict(self.amt), dict(self.prev), dict(self.nxt)
        return c

    def _unlink(self, b):
        p, n = self.prev.pop(b), self.nxt.pop(b)
        if p is None:
            self.head = n
        else:
            self.nxt[p] = n
        if n is None:
            self.tail = p
        else:
            self.prev[n] = p
        del self.amt[b]

    def _append(self, b, a):
        self.prev[b], self.nxt[b] = self.tail, None
        if self.tail is None:
            self.head = b
        else:
            self.nxt[self.tail] = b
        self.tail = b
        self.amt[b] = a

    def leader(self):
        return self.tail

    def price(self):
        return None if self.tail is None else self.amt[self.tail]

    def place(self, b, a):
        if self.closed:
            return "CLOSED"
        need = self.R if self.tail is None else self.amt[self.tail] + self.delta
        if a < need:
            return "TOO_LOW"
        if b in self.amt:
            self._unlink(b)
        self._append(b, a)
        self.led_since = self.now
        return "OK"

    def retract(self, b):
        if self.closed:
            return "CLOSED"
        if b not in self.amt:
            return "ABSENT"
        was_leader = b == self.tail
        if was_leader and self.now - self.led_since < self.W:
            return "LOCKED"
        self._unlink(b)
        if was_leader:
            self.led_since = self.now if self.tail is not None else None
        return "OK"

    def tick(self):
        self.now += 1
        return "OK"

    def close(self):
        if self.closed:
            return "CLOSED"
        self.closed = True
        self.winner = self.tail
        return "OK"

    def order(self):
        out, b = [], self.head
        while b is not None:
            out.append(b)
            b = self.nxt[b]
        return out


def v58_check(k):
    o = k.order()
    req(sorted(o) == sorted(k.amt), "V5-8", "list == active set")
    amts = [k.amt[b] for b in o]
    req(all(y - x >= k.delta for x, y in zip(amts, amts[1:])), "V5-8", "gap >= delta, ascending")
    if amts:
        req(k.tail == max(k.amt, key=k.amt.get) and amts[0] >= k.R, "V5-8", "leader is max, >= R")
        req(k.led_since is not None and k.led_since <= k.now, "V5-8", "led_since")
    else:
        req(k.led_since is None, "V5-8", "empty book led_since")


def v58_wrap(k, name, *args):
    before = k.clone()
    res = getattr(k, name)(*args)
    if res != "OK":
        req(k.__dict__ == before.__dict__ or name == "close", "V5-8", "refusal changed state")
    if before.closed:
        req(res == "CLOSED" or name == "tick", "V5-8", "op after close")
    if name == "retract" and not before.closed and args[0] in before.amt:
        lead = args[0] == before.tail
        locked = lead and before.now - before.led_since < before.W
        req((res == "LOCKED") == locked, "V5-8", "retract refused iff locked leader")
    pb, pa = before.price(), k.price()
    if pb is not None and pa is not None and pa < pb:
        req(name == "retract" and args[0] == before.tail and res == "OK", "V5-8",
            "price fell other than by permitted leader retraction")
    if name == "place" and res == "OK":
        req(k.tail == args[0] and k.led_since == k.now, "V5-8", "placed bid leads")
    if name == "close" and res == "OK":
        req(k.winner == before.tail, "V5-8", "winner")
    return res


def v58_ops(k):
    out = [("tick", lambda x: v58_wrap(x, "tick")), ("close", lambda x: v58_wrap(x, "close"))]
    for b in ("x", "y", "z"):
        out.append(("retract", lambda x, b=b: v58_wrap(x, "retract", b)))
        for a in range(0, 8):
            out.append(("place", lambda x, b=b, a=a: v58_wrap(x, "place", b, a)))
    return out


def run_v58():
    tot = 0
    for R, delta, W, depth in ((1, 1, 1, 5), (1, 2, 2, 5), (2, 1, 0, 4)):
        st = {"states": 0}
        dfs_memo(Book(R, delta, W), v58_ops, v58_check, depth, st)
        tot += st["states"]
    return f"(R,delta,W,depth) in (1,1,1,5),(1,2,2,5),(2,1,0,4), bidders x,y,z, amounts 0..7: {tot} states"


# ---------------------------------------------------------------------------
# Example re-runs (self-check (c))
# ---------------------------------------------------------------------------
def examples():
    # V5-1
    s = CoverSet(10, 2, [1, 4, 6, 9])
    assert s.red == 0 and not s.is_removable(6) and not s.is_removable(4)
    assert s.remove(4) == "REFUSED"
    assert s.add(5) == "OK" and s.red == 3
    assert s.remove(6) == "OK" and s.P == [1, 4, 5, 9] and s.red == 1
    assert s.move(9, 8) == "OK" and s.P == [1, 4, 5, 8]
    assert s.remove(1) == "REFUSED" and s.move(1, 2) == "OK" and s.P == [2, 4, 5, 8]
    assert s.max_gap() == 3 and s.red == 2
    # V5-2
    m = REM()
    assert m.put("a", 1) == (0, 1)
    assert m.put("b", 2) == (0, 2)
    m.flush(1)
    v, st = m.get("b")
    assert (v, st) == (2, (0, 2))
    assert m.validate((0, 1)) == "DURABLE" and m.validate((0, 2)) == "VOLATILE"
    m.crash()
    assert m.e == 1 and m.F == [1] and m.get("b")[0] is None
    assert m.put("b", 3) == (1, 2)
    assert m.validate((0, 2)) == "LOST" and m.validate((0, 1)) == "DURABLE"
    assert m.validate((1, 2)) == "VOLATILE"
    m.sync()
    assert m.validate((1, 2)) == "DURABLE" and m.validate((2, 0)) == "INVALID"
    # V5-3
    s3 = Env()
    assert s3.seal("k1") == 1 and s3.seal("k1") == 2 and s3.seal("k2") == 3
    assert s3.env[1][1] == s3.env[2][1] != s3.env[3][1]
    assert s3.open(1, "r1") == ("PAYLOAD", "k1")
    assert s3.open(1, "r2") == ("ALREADY_OPENED", 4, "r1")
    assert s3.open(2, "r2", crash_after_mark=True) is None
    assert s3.open(2, "r2") == ("ALREADY_OPENED", 6, "r2") and s3.env[2][0] is None
    assert s3.destroy(3) == "OK" and s3.open(3, "r1") == ("DESTROYED",)
    # V5-4
    f = Fleet(3, 1, [10, 11, 12, 13, 14, 15], [])
    assert f.commission([10, 11, 12]) == ("OK", 1)
    assert f.refit(1, {0: 13}) == ("KEPT", 1)
    assert f.refit(1, {1: 14}) == ("REMINTED", 2)
    assert f.assets[1]["status"] == "RETIRED" and f.assets[2]["slots"] == (13, 14, 12)
    assert f.current(1) == 2 and f.lineage(2) == [2, 1]
    assert f.loc[10] == "SPARE" and f.loc[11] == "SPARE"
    assert f.refit(2, {2: 10}) == ("KEPT", 2) and f.certify(2) == "OK"
    assert f.refit(2, {0: 11}) == ("KEPT", 2)
    assert f.decommission(2) == "OK" and f.current(1) is None
    # V5-5
    b = Buckets(3, 4, 1, 1)
    assert b.set_offer(2) == "OK" and b.consume_A(3) == "OK"
    assert b.borrow(3) == "DENIED" and b.borrow(2) == "OK"
    assert (b.a, b.b, b.h, b.d) == (0, 2, 2, 2)
    assert b.consume_A(1) == "OK" and (b.h, b.d) == (1, 2)
    assert b.tick() == "OK" and (b.a, b.b, b.h, b.d, b.over) == (0, 4, 1, 1, 0)
    assert b.recall() == "OK" and (b.b, b.h, b.d, b.over) == (4, 0, 0, 1)
    assert b.a + b.b + b.h + b.consA + b.consB + b.over == 3 + 4 + 1 * 2
    # V5-6
    c = Cat(("e1",), ("d1",), 3)
    assert c.create_entry("e1") == "OK" and c.create_doc("d1") == "OK"
    assert c.add_ref("d1", "e1", 1) == "OK" and c.publish("e1") == "OK"
    assert c.retire_version("e1", 1) == "REFUSED"
    assert c.add_ref("d1", "e1", 2, crash_mid=True) is None
    assert ("d1", "e1", 2) in c.pins and ("e1", 2) not in c.docs["d1"]
    assert c.deprecate("e1") == "OK" and c.retire_entry("e1") == "REFUSED"
    assert c.reconcile() == "OK" and c.pins == {("d1", "e1", 1)}
    assert c.drop_ref("d1", "e1", 1) == "OK" and c.retire_entry("e1") == "OK"
    # V5-7
    j = Joint({1: "h1", 2: "h1", 3: "h2", 4: "h3", 5: "h3"}, 0, 5)
    assert j.propose("h1", 0, 7) == 1
    assert j.approve("h1", 1) == "PENDING" and j.weight(1) == 2
    assert j.transfer("h1", 2, "h2") == "OK" and j.weight(1) == 2
    assert j.approve("h2", 1) == "COMMITTED" and j.v == 7 and j.weight(1) == 3
    assert j.propose("h3", 0, 9) == 2
    assert j.approve("h3", 2) == "PENDING" and j.approve("h1", 2) == "FAILED" and j.v == 7
    # V5-8
    k = Book(10, 5, 2)
    assert k.place("x", 10) == "OK" and k.place("y", 12) == "TOO_LOW"
    assert k.place("y", 15) == "OK" and k.retract("y") == "LOCKED"
    assert k.retract("x") == "OK" and k.price() == 15
    assert k.place("z", 20) == "OK" and k.place("y", 25) == "OK" and k.order() == ["z", "y"]
    k.tick(); k.tick()
    assert k.retract("y") == "OK" and k.price() == 20 and k.led_since == 2
    assert k.retract("z") == "LOCKED"
    assert k.close() == "OK" and k.winner == "z" and k.place("x", 99) == "CLOSED"
    return "all 8 example runs reproduced"


def main():
    t0 = time.time()
    rc = 0
    for name, fn in (("V5-1", run_v51), ("V5-2", run_v52), ("V5-3", run_v53), ("V5-4", run_v54),
                     ("V5-5", run_v55), ("V5-6", run_v56), ("V5-7", run_v57), ("V5-8", run_v58),
                     ("examples", examples)):
        if len(sys.argv) > 1 and name not in sys.argv[1:]:
            continue
        t = time.time()
        try:
            msg = fn()
            print(f"{name}: PASS  {msg}  [{time.time() - t:.1f}s]", flush=True)
        except AssertionError as ex:
            rc = 1
            print(f"{name}: FAIL  {ex}")
    print(f"total {time.time() - t0:.1f}s")
    return rc


if __name__ == "__main__":
    sys.exit(main())
