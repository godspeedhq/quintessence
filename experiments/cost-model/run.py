"""Cost-model experiments for F-005. One command, fixed seeds:

    python experiments/cost-model/run.py            # full (n up to 1e5), writes results/
    python experiments/cost-model/run.py --quick    # n up to 1e3, for a smoke test

All reported numbers are operation counts from meter.Meter (probes, words),
never wall time. See research/findings/F-005-cost-evaluation.md.
"""
import json
import math
import os
import random
import sys
import time

sys.setrecursionlimit(10000)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from meter import Meter, total_probes, guard_work          # noqa: E402
from core import Core                                      # noqa: E402
from structs import C3KV, C3Table, C3Tree, C3Graph         # noqa: E402
from refs import (RefKV, RefTable, RefTreeLinked, RefTreeArray, RefTreeOST,  # noqa: E402
                  RefTreeETT, RefGraph)

QUICK = "--quick" in sys.argv
NS = [100, 1000] if QUICK else [100, 1000, 10000, 100000]
SEED = 20261210
OUT = {}
LINES = []


def emit(s=""):
    print(s)
    LINES.append(s)


class Acc:
    """Accumulate per-op metric deltas for a labelled op."""

    def __init__(self, m):
        self.m, self.rows = m, {}

    def run(self, label, fn, *a):
        s0 = self.m.snapshot()
        r = fn(*a)
        d = Meter.diff(s0, self.m.snapshot())
        row = self.rows.setdefault(label, {"ops": 0, "probes": 0, "guard": 0, "delta": 0,
                                           "obs": 0, "client": 0, "wl": 0, "wp": 0, "max_probes": 0})
        row["ops"] += 1
        tp = total_probes({k: v for k, v in d.items() if k not in ("client",)})
        row["probes"] += tp
        row["max_probes"] = max(row["max_probes"], tp)
        row["guard"] += guard_work(d)
        row["delta"] += d.get("delta", 0)
        row["obs"] += d.get("obs", 0)
        row["client"] += d.get("client", 0)
        row["wl"] += d["words_logical"]
        row["wp"] += d["words_physical"]
        return r

    def mean(self, label, key):
        r = self.rows.get(label)
        return r[key] / r["ops"] if r and r["ops"] else float("nan")


READS = {"get", "size(witness)", "size(count)", "SUM(witness)", "SUM(scan)", "reachable"}


def thin_overhead(acc, label):
    """C-3beta: reference code + per-commit overhead (1 ACL/version probe; 1 commit word
    for writes only; snapshot reads write nothing)."""
    return acc.mean(label, "probes") + 1, acc.mean(label, "wp") + (0 if label in READS else 1)


def fmt(x):
    if isinstance(x, str):
        return x
    if x != x:
        return "-"
    if abs(x) >= 100:
        return "%d" % round(x)
    if abs(x) >= 10:
        return "%.1f" % x
    return "%.2f" % x


def table(title, header, rows):
    emit("")
    emit("#### " + title)
    emit("")
    emit("| " + " | ".join(header) + " |")
    emit("|" + "---|" * len(header))
    for r in rows:
        emit("| " + " | ".join(fmt(x) for x in r) + " |")


def slope(ns, ys):
    pts = [(math.log(n), math.log(y)) for n, y in zip(ns, ys) if y and y == y and y > 0]
    if len(pts) < 2:
        return float("nan")
    mx = sum(p[0] for p in pts) / len(pts)
    my = sum(p[1] for p in pts) / len(pts)
    num = sum((p[0] - mx) * (p[1] - my) for p in pts)
    den = sum((p[0] - mx) ** 2 for p in pts)
    return num / den


def record(exp, n, variant, op, acc, label, extra=None):
    d = {k: acc.mean(label, k) for k in ("probes", "guard", "delta", "obs", "client", "wl", "wp")}
    d["max_probes"] = acc.rows.get(label, {}).get("max_probes", float("nan"))
    d["ops"] = acc.rows.get(label, {}).get("ops", 0)
    if extra:
        d.update(extra)
    OUT.setdefault(exp, []).append(dict(n=n, variant=variant, op=op, **d))
    return d


# =========================================================================== E1
def e1_kv():
    emit("\n### E1. Key-value map (C-3 sec. 10.1) vs chained-hash reference\n")
    rows, amp = [], []
    for n in NS:
        rng = random.Random(SEED + n)
        keys = rng.sample(range(10 * n), n)
        mc, mr = Meter(), Meter()
        core = Core(mc)
        kv = C3KV(core, count_witness=True)
        ref = RefKV(mr)
        ac, ar = Acc(mc), Acc(mr)
        for k in keys:
            ac.run("put-new", kv.put, k, k)
            ar.run("put-new", ref.put, k, k)
        upd = rng.sample(keys, n // 2)
        for k in upd:
            ac.run("put-upd", kv.put, k, -k)
            ar.run("put-upd", ref.put, k, -k)
        for k in rng.sample(keys, n // 2):
            ac.run("get", kv.get, k)
            ar.run("get", ref.get, k)
            assert kv.get(k) == ref.get(k)
        rem = rng.sample(keys, n // 4)
        for k in rem:
            ac.run("remove", kv.remove, k)
            ar.run("remove", ref.remove, k)
        ac.run("size(witness)", kv.size)
        kv.cw = False
        ac.run("size(count)", kv.size)
        kv.cw = True
        ar.run("size(witness)", ref.size)
        assert kv.size() == ref.size()
        for op in ("put-new", "put-upd", "get", "remove", "size(witness)", "size(count)"):
            c = record("E1", n, "C-3", op, ac, op)
            rl = op if op != "size(count)" else "size(witness)"
            r = record("E1", n, "ref", op, ar, rl)
            tp, tw = thin_overhead(ar, rl)
            rows.append([n, op, c["probes"], c["guard"], c["wl"], c["wp"], r["probes"], r["wp"], tp, tw,
                         (c["probes"] / r["probes"] if r["probes"] else float("nan")), c["wp"] / r["wp"] if r["wp"] else float("nan")])
        cs = core.store.space_words()
        amp.append([n, cs[0], cs[1], ref.space(), cs[0] / ref.space(), cs[1] / ref.space()])
        OUT.setdefault("E1_space", []).append(dict(n=n, core_logical=cs[0], core_physical=cs[1], ref=ref.space()))
    table("E1 per-operation means", ["n", "op", "C3 probes", "C3 guard+constr", "C3 words(log)", "C3 words(phys)",
                                     "ref probes", "ref words", "thin probes", "thin words", "read amp", "write amp(phys)"], rows)
    table("E1 storage at end", ["n", "C3 words(log)", "C3 words(phys)", "ref words", "amp(log)", "amp(phys)"], amp)


# =========================================================================== E2
def e2_table():
    emit("\n### E2. Relation/table with candidate key and SUM (C-3 sec. 10.2)\n")
    rows, amp = [], []
    for n in NS:
        rng = random.Random(SEED + 7 * n)
        keys = rng.sample(range(10 * n), n)
        mc, mr = Meter(), Meter()
        t = C3Table(Core(mc))
        ref = RefTable(mr)
        ac, ar = Acc(mc), Acc(mr)
        for k in keys:
            c = rng.randrange(1000)
            ac.run("insert", t.insert, k, k % 97, c)
            ar.run("insert", ref.insert, k, k % 97, c)
        dup = rng.sample(keys, min(50, n))
        for k in dup:
            ok, lab = ac.run("insert-dupkey(rejected)", t.insert, k, 0, 0)
            assert not ok and lab == "violation(t.key)"
            ar.run("insert-dupkey(rejected)", ref.insert, k, 0, 0)
        for k in rng.sample(keys, n // 2):
            c = rng.randrange(1000)
            ac.run("update", t.update_c, k, c)
            ar.run("update", ref.update_c, k, c)
        for k in rng.sample(keys, n // 4):
            ac.run("delete", t.delete, k)
            ar.run("delete", ref.delete, k)
        ac.run("SUM(witness)", t.total, True)
        ac.run("SUM(scan)", t.total, False)
        ar.run("SUM(witness)", ref.total)
        assert t.total() == ref.total()
        for op in ("insert", "insert-dupkey(rejected)", "update", "delete", "SUM(witness)", "SUM(scan)"):
            c = record("E2", n, "C-3", op, ac, op)
            rl = op if op != "SUM(scan)" else "SUM(witness)"
            r = record("E2", n, "ref", op, ar, rl)
            tp, tw = thin_overhead(ar, rl)
            rows.append([n, op, c["probes"], c["guard"], c["wl"], c["wp"], r["probes"], r["wp"], tp, tw,
                         (c["probes"] / r["probes"] if r["probes"] else float("nan")), c["wp"] / r["wp"] if r["wp"] else float("nan")])
        cs = t.c.store.space_words()
        amp.append([n, cs[0], cs[1], ref.space(), cs[0] / ref.space(), cs[1] / ref.space()])
    table("E2 per-operation means", ["n", "op", "C3 probes", "C3 guard+constr", "C3 words(log)", "C3 words(phys)",
                                     "ref probes", "ref words", "thin probes", "thin words", "read amp", "write amp(phys)"], rows)
    table("E2 storage at end", ["n", "C3 words(log)", "C3 words(phys)", "ref words", "amp(log)", "amp(phys)"], amp)


# =========================================================================== E3
def build_tree(obj, n, shape, rng, i_mode="first"):
    """Insert n-1 nodes. shape: 'path', 'random', 'broom' (path of n/2 then random)."""
    ids = [obj.root]
    last = obj.root
    for j in range(n - 1):
        if shape == "path" or (shape == "broom" and j < n // 2):
            p = last
        else:
            p = ids[rng.randrange(len(ids))]
        x = obj.insert_child(p, 0, j)
        ids.append(x)
        last = x
    return ids


def e3a_path():
    emit("\n### E3a. Build an n-node path by insertChild: acyclicity (C5) maintenance strategies\n")
    caps = {"lfp": 300, "naive": 3000, "up": 3000, "hint": 10 ** 9, "bidir": 10 ** 9, "rank": 10 ** 9}
    sizes = sorted(set(NS + [300, 3000] if not QUICK else NS + [300]))
    rows = []
    series = {}
    for n in sizes:
        for v in ("lfp", "naive", "up", "hint", "bidir", "rank"):
            if n > caps[v]:
                rows.append([n, v, "skipped (cap)", "", "", "", ""])
                continue
            m = Meter()
            t = C3Tree(Core(m), acyc=v)
            acc = Acc(m)
            last = t.root
            for j in range(n - 1):
                last = acc.run("insertChild", t.insert_child, last, 0, j)
            d = record("E3a", n, v, "insertChild(path)", acc, "insertChild")
            total_guard = d["guard"] * (n - 1)
            series.setdefault(v, []).append((n, d["guard"]))
            rows.append([n, v, d["probes"], d["guard"], total_guard, d["wl"], d["wp"]])
        mr = Meter()
        ref = RefTreeLinked(mr)
        ar = Acc(mr)
        last = ref.root
        for j in range(n - 1):
            last = ar.run("insertChild", ref.insert_child, last, 0, j)
        r = record("E3a", n, "ref-linked", "insertChild(path)", ar, "insertChild")
        rows.append([n, "ref-linked", r["probes"], 0, 0, r["wp"], r["wp"]])
    table("E3a per-insert means (path build)", ["n", "strategy", "probes/op", "guard+constr/op", "total guard work", "words(log)/op", "words(phys)/op"], rows)
    emit("")
    emit("Fitted exponent of guard+constraint work per insert vs n (total = per-op x n):")
    for v, pts in series.items():
        emit("- %s: per-op ~ n^%.2f" % (v, slope([p[0] for p in pts], [p[1] for p in pts])))
        OUT.setdefault("E3a_slopes", {})[v] = slope([p[0] for p in pts], [p[1] for p in pts])


def e3b_positional():
    emit("\n### E3b. Positional insertChild(p, i, l) into a star of degree n (i uniform in [0, deg])\n")
    rows = []
    for n in NS:
        K = 200 if n <= 10000 else 50
        rng = random.Random(SEED + 3 * n)
        pos = [rng.randrange(n) for _ in range(K)]
        res = {}
        for v in ("hint", "bidir"):
            m = Meter()
            t = C3Tree(Core(m), acyc=v)
            for j in range(n - 1):
                t.insert_child(t.root, 0, j)
            acc = Acc(m)
            for k, i in enumerate(pos):
                acc.run("pos", t.insert_child, t.root, i, -k)
            res["C-3/" + v] = record("E3b", n, "C-3/" + v, "insertChild(pos)", acc, "pos")
        for name, mk in (("ref-linked", lambda m: RefTreeLinked(m)), ("ref-array", lambda m: RefTreeArray(m)),
                         ("ref-OST", lambda m: RefTreeOST(m, random.Random(SEED)))):
            m = Meter()
            r = mk(m)
            for j in range(n - 1):
                r.insert_child(r.root, j if name == "ref-array" else 0, j)
            acc = Acc(m)
            for k, i in enumerate(pos):
                acc.run("pos", r.insert_child, r.root, i, -k)
            res[name] = record("E3b", n, name, "insertChild(pos)", acc, "pos")
        for k, d in res.items():
            rows.append([n, k, d["probes"], d["delta"], d["guard"], d["wl"], d["wp"]])
    table("E3b per-op means", ["n (degree)", "impl", "probes", "delta (position walk)", "guard+constr", "words(log)", "words(phys)"], rows)


def e3c_moves():
    emit("\n### E3c. move(n, p', 0): identity-preserving subtree move with cycle guard\n")
    rows = []
    space_rows = []
    for shape in ("random", "broom"):
        for n in NS:
            K = 200 if n <= 10000 else 100
            rng0 = random.Random(SEED + 11 * n + (0 if shape == "random" else 1))
            pairs = [(rng0.randrange(2, n + 1), rng0.randrange(1, n + 1)) for _ in range(K)]
            accepted = {}
            res = {}
            for v in ("up", "hint", "bidir", "rank", "naive"):
                if v == "naive" and n > 10000:
                    rows.append([shape, n, "C-3/naive", "skipped (cap)", "", "", "", "", "", ""])
                    continue
                m = Meter()
                t = C3Tree(Core(m), acyc=("rank" if v == "rank" else "hint"))
                build_tree(t, n, shape, random.Random(SEED + n))
                t.acyc = v
                acc = Acc(m)
                ok = 0
                wit = []
                for (a, b) in pairs:
                    if acc.run("move", t.move, a, b, 0):
                        ok += 1
                    wit.append(getattr(t, "last_witness", 0))
                accepted[v] = ok
                if v in ("hint", "rank"):
                    sw = t.c.store.space_words()
                    space_rows.append([shape, n, "C-3/" + v, sw[0], sw[1]])
                d = record("E3c", n, "C-3/" + v, "move/" + shape, acc, "move",
                           {"accepted": ok, "max_witness_words": max(wit), "mean_witness_words": sum(wit) / len(wit),
                            "max_rank_bits": t.max_rank.bit_length()})
                res["C-3/" + v] = d
            for name, mk in (("ref-linked", lambda m: RefTreeLinked(m)), ("ref-ETT", lambda m: RefTreeETT(m, random.Random(SEED)))):
                m = Meter()
                r = mk(m)
                build_tree(r, n, shape, random.Random(SEED + n))
                acc = Acc(m)
                ok = 0
                for (a, b) in pairs:
                    if acc.run("move", r.move, a, b, 0):
                        ok += 1
                accepted[name] = ok
                space_rows.append([shape, n, name, r.space(), r.space()])
                res[name] = record("E3c", n, name, "move/" + shape, acc, "move", {"accepted": ok})
            assert len(set(accepted.values())) == 1, accepted  # all implement the same S
            for k, d in res.items():
                rows.append([shape, n, k, d["probes"], d["max_probes"], d["guard"], d["wl"], d["wp"],
                             d.get("mean_witness_words", 0), d.get("max_rank_bits", 0), d["accepted"]])
    table("E3c storage after the move workload (words; refs have no index layer so log = phys)",
          ["shape", "n", "impl", "words(log)", "words(phys)"], space_rows)
    table("E3c per-move means (K moves; same (n,p') sequence for every impl)",
          ["shape", "n", "impl", "probes", "max probes", "guard+constr", "words(log)", "words(phys)", "witness words (mean)", "max rank bits", "accepted"], rows)


def e3_correctness():
    """Cross-check C-3 tree against the linked reference after a random workload."""
    rng = random.Random(SEED)
    m1, m2 = Meter(), Meter()
    t = C3Tree(Core(m1), acyc="bidir")
    r = RefTreeLinked(m2)
    n = 300
    for j in range(n - 1):
        p = rng.randrange(1, j + 2)
        i = rng.randrange(0, 4)
        a, b = t.insert_child(p, i, j), r.insert_child(p, i, j)
        assert a == b
    for _ in range(500):
        a, b, i = rng.randrange(2, n + 1), rng.randrange(1, n + 1), rng.randrange(0, 4)
        assert t.move(a, b, i) == r.move(a, b, i)
    for x in range(1, n + 1):
        ch, y = [], r.first[x]
        while y is not None:
            ch.append(y)
            y = r.next[y]
        assert t.children(x) == ch, (x, t.children(x), ch)
    emit("\nE3 correctness cross-check (300 nodes, 500 positional moves, C-3/bidir vs ref-linked): PASS")


# =========================================================================== E4
def local_dag_workload(n, rng):
    perm = list(range(1, n + 1))
    rng.shuffle(perm)
    at = {i: perm[i] for i in range(n)}
    edges = []
    for _ in range(2 * n):
        i = rng.randrange(n)
        d = rng.randrange(1, 9)
        j = i + d if rng.random() < 0.85 else i - d
        if 0 <= j < n:
            edges.append((at[i], at[j]))
    return edges


def e4_graph():
    emit("\n### E4a. Directed labelled multigraph (no DAG constraint)\n")
    rows, amp = [], []
    for n in NS:
        rng = random.Random(SEED + 5 * n)
        mc, mr = Meter(), Meter()
        g = C3Graph(Core(mc))
        ref = RefGraph(mr)
        ac, ar = Acc(mc), Acc(mr)
        for _ in range(n):
            ac.run("addNode", g.add_node)
            ar.run("addNode", ref.add_node)
        for _ in range(2 * n):
            u, v = rng.randrange(1, n + 1), rng.randrange(1, n + 1)
            ac.run("addEdge", g.add_edge, u, v)
            ar.run("addEdge", ref.add_edge, u, v)
        cs = g.c.store.space_words()
        amp.append([n, cs[0], cs[1], ref.space(), cs[0] / ref.space(), cs[1] / ref.space()])
        for x in rng.sample(range(1, n + 1), max(1, n // 10)):
            ac.run("removeNode(cascade)", g.remove_node, x)
            ar.run("removeNode(cascade)", ref.remove_node, x)
        for _ in range(20):
            u, v = rng.randrange(1, n + 1), rng.randrange(1, n + 1)
            if u in ref.out and v in ref.out:
                assert ac.run("reachable", g.reachable, u, v) == ar.run("reachable", ref.reachable, u, v)
        for op in ("addNode", "addEdge", "removeNode(cascade)", "reachable"):
            c = record("E4a", n, "C-3", op, ac, op)
            r = record("E4a", n, "ref", op, ar, op)
            tp, tw = thin_overhead(ar, op)
            rows.append([n, op, c["probes"], c["guard"], c["wl"], c["wp"], r["probes"], r["wp"], tp, tw,
                         (c["probes"] / r["probes"] if r["probes"] else float("nan")), c["wp"] / r["wp"] if r["wp"] else float("nan")])
    table("E4a per-operation means", ["n", "op", "C3 probes", "C3 guard+constr", "C3 words(log)", "C3 words(phys)",
                                      "ref probes", "ref words", "thin probes", "thin words", "read amp", "write amp(phys)"], rows)
    table("E4a storage after 2n edges", ["n", "C3 words(log)", "C3 words(phys)", "ref words", "amp(log)", "amp(phys)"], amp)

    emit("\n### E4b. Acyclicity-guarded addEdge (DAG), local-edge workload (2n attempts, 15% backward)\n")
    rows = []
    caps = {"naive": 1000, "seeded": 10000, "bidir": 10000, "rank": 10 ** 9, "ref-dfs": 10000, "ref-pk": 10 ** 9}
    for n in NS:
        edges = local_dag_workload(n, random.Random(SEED + 13 * n))
        acc_counts = {}
        for v in ("naive", "seeded", "bidir", "rank", "ref-dfs", "ref-pk"):
            if n > caps[v]:
                rows.append([n, v, "skipped (cap)", "", "", "", "", "", "", ""])
                continue
            m = Meter()
            if v.startswith("ref"):
                g = RefGraph(m, dag=v[4:])
            else:
                g = C3Graph(Core(m), dag=v)
            for _ in range(n):
                g.add_node()
            acc = Acc(m)
            ok = 0
            wit = []
            for (a, b) in edges:
                if acc.run("addEdge", g.add_edge, a, b):
                    ok += 1
                wit.append(getattr(g, "last_witness", 0))
            acc_counts[v] = ok
            d = record("E4b", n, v, "addEdge(DAG)", acc, "addEdge",
                       {"accepted": ok, "attempts": len(edges), "max_witness_words": max(wit),
                        "mean_witness_words": sum(wit) / len(wit)})
            rows.append([n, v, d["probes"], d["max_probes"], d["guard"], d["client"], d["wl"], d["wp"],
                         d["mean_witness_words"], "%d/%d" % (ok, len(edges))])
        assert len(set(acc_counts.values())) == 1, acc_counts
    table("E4b per-attempt means", ["n", "impl", "probes", "max probes", "guard+constr", "client (witness search)",
                                    "words(log)", "words(phys)", "witness words", "accepted"], rows)


# =========================================================================== E5
def e5_scoping():
    emit("\n### E5. Context cost (Rq-CTX): KV put cost with an unrelated n-node tree extension installed\n")
    rows = []
    for n in ([100, 1000] if QUICK else [100, 1000, 3000]):
        for scoped in (True, False):
            for tv in ("hint", "naive"):
                m = Meter()
                core = Core(m, scoped=scoped)
                t = C3Tree(core, acyc="hint")
                build_tree(t, n, "random", random.Random(SEED))
                t.acyc = tv
                kv = C3KV(core)
                acc = Acc(m)
                for k in range(200):
                    acc.run("put", kv.put, k, k)
                d = record("E5", n, "%s/%s" % ("scoped" if scoped else "unscoped", tv), "kv.put", acc, "put")
                rows.append([n, "scoped" if scoped else "unscoped", tv, d["probes"], d["guard"]])
    m = Meter()
    core = Core(m, scoped=False)
    core.seal_ignores_trigger = True
    C3Tree(core, acyc="hint")
    ok, lab = core.invoke(__import__("core").Prog("kv.init", {"kv"}, lambda pre, a, w, mint: ([], [])), ())
    from core import Prog
    core.store.add_schema({"kv": 2})
    ok, lab = core.invoke(Prog("kv.put", {"kv"}, lambda pre, a, w, mint: ([], [("kv", (1, 1))])), ())
    emit("E5 ablation: unscoped dispatch + seal written without its trigger (\"invoked in P_tree\"): "
         "first commit of an unrelated KV extension -> %s (store-wide brick by a seal)." % (lab if not ok else "accepted"))
    OUT["E5_ablation"] = lab
    table("E5 KV put per-op means", ["tree size n", "constraint dispatch", "tree C5/C7 strategy", "probes", "guard+constr"], rows)


def main():
    t0 = time.time()
    emit("# F-005 raw results (generated by experiments/cost-model/run.py%s; seed %d)" % (" --quick" if QUICK else "", SEED))
    emit("")
    emit("Units: probes = cell probes (index lookups + records consumed); words = w-bit words written.")
    emit("C3 words(log) = fact words (A6-b view); words(phys) adds per-column index entries and the Alloc mark.")
    emit("thin = reference + 1 probe + 1 word per commit (C-3beta). read amp = C3 probes / ref probes; write amp = C3 phys words / ref words.")
    e1_kv()
    e2_table()
    e3_correctness()
    e3a_path()
    e3b_positional()
    e3c_moves()
    e4_graph()
    e5_scoping()
    emit("\n(elapsed %.0f s wall; wall time is not a reported metric)" % (time.time() - t0))
    od = os.path.join(HERE, "results")
    os.makedirs(od, exist_ok=True)
    suf = "-quick" if QUICK else ""
    with open(os.path.join(od, "results%s.md" % suf), "w", encoding="utf-8") as f:
        f.write("\n".join(LINES) + "\n")
    with open(os.path.join(od, "results%s.json" % suf), "w", encoding="utf-8") as f:
        json.dump(OUT, f, indent=1, sort_keys=True, default=str)


if __name__ == "__main__":
    main()
