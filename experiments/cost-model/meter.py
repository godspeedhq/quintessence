"""Operation-count meter shared by the C-3 core, the thin core and the references.

Units (see research/findings/F-005-cost-evaluation.md, section 1):
  probe  - one cell probe: one hash-index lookup, one membership test, one
           pointer/field read, or one element consumed from a lookup result.
  word   - one w-bit memory word written (w >= ceil(log2 N)).
Probes are charged per *phase* so guard/constraint work can be separated
from delta computation and from application of the delta.
"""
from collections import defaultdict


class Meter:
    PHASES = ("guard", "delta", "constraint", "apply", "client", "obs", "ref")

    def __init__(self):
        self.reset()

    def reset(self):
        self.probes = defaultdict(int)
        self.words_logical = 0   # words of facts / fields written (A6-b view)
        self.words_physical = 0  # logical + index maintenance + allocator
        self.phase = "ref"

    def probe(self, k=1):
        self.probes[self.phase] += k

    def write(self, logical, physical=None):
        self.words_logical += logical
        self.words_physical += logical if physical is None else physical

    def snapshot(self):
        d = dict(self.probes)
        d["words_logical"] = self.words_logical
        d["words_physical"] = self.words_physical
        return d

    @staticmethod
    def diff(a, b):
        keys = set(a) | set(b)
        return {k: b.get(k, 0) - a.get(k, 0) for k in keys}


def total_probes(d):
    return sum(v for k, v in d.items() if k in Meter.PHASES)


def guard_work(d):
    return d.get("guard", 0) + d.get("constraint", 0)
