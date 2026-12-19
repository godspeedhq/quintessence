# Grader check (round 5, V5-I1): the builder's create guard Cov0 under R-DOM active-domain semantics.
# Cov0 := forall p. (ARG3(p) or p = -r) -> (exists q. (ARG3(q) or q = L + r) and p < q and q <= p + 2r)
# R-DOM (C-4.12 FS-4.3, amended C-5.6 Delta2; C-5.6 line 1036 "computed values never enter the local domain"):
# quantifiers range over D = vals(heads referenced) U consts (excluding Num literals) U mvals.
# Cov0 references no head; it mentions $1 (L), $2 (r) and ARG3 (P0). So D = P0 U {L, r}.
# Variant "lit": also add Num literals 0, 1, 2 to D (a more generous reading than C-4.12's text).
from itertools import combinations

def cov(P, L, r):
    if not P: return False
    s = sorted(P)
    return s[0] <= r and s[-1] >= L - r and all(b - a <= 2 * r for a, b in zip(s, s[1:]))

def cov0(P, L, r, D):
    for p in D:
        if not (p in P or p == -r): continue
        if not any((q in P or q == L + r) and p < q and q <= p + 2 * r for q in D):
            return False
    return True

def cov0_unrestricted(P, L, r):
    dom = set(P) | {-r, L + r}
    return cov0(P, L, r, dom)

tot = agree_u = 0
bad = {"strict": 0, "lit": 0}
false_refusals = {"strict": 0, "lit": 0}
false_accepts = {"strict": 0, "lit": 0}
first = {}
for L in range(0, 8):
    for r in range(1, 4):
        pts = list(range(0, L + 1))
        for k in range(1, len(pts) + 1):
            for P in combinations(pts, k):
                P = set(P); tot += 1
                c = cov(P, L, r)
                agree_u += (cov0_unrestricted(P, L, r) == c)
                for name, D in (("strict", P | {L, r}), ("lit", P | {L, r, 0, 1, 2})):
                    v = cov0(P, L, r, D)
                    if v != c:
                        bad[name] += 1
                        if c and not v: false_refusals[name] += 1
                        if v and not c: false_accepts[name] += 1
                        first.setdefault(name, (L, r, sorted(P), c, v))
print(f"cases {tot}; Cov0 with sentinels in D (unrestricted) agrees with cov: {agree_u}/{tot}")
for name in bad:
    print(f"R-DOM {name}: disagreements {bad[name]} (valid P0 refused {false_refusals[name]}, invalid P0 accepted {false_accepts[name]}); first {first.get(name)}")
# The challenge's example instance
P0 = {1, 4, 6, 9}
print("example L=10 r=2 P0={1,4,6,9}: cov =", cov(P0, 10, 2), "; Cov0 (strict R-DOM) =", cov0(P0, 10, 2, P0 | {10, 2}))
