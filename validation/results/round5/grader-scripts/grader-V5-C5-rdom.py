"""Grader C re-check (IC-6): R-DOM model of builder C's V5-C5 to_list and select on the challenge example.
D(phi) = values of the heads phi references + constants of phi and output terms (C-4.12 FS-4.3 lines 848-858);
TC paths and quantifiers range over D only (C-5.6 line 1036)."""
P = 1 << 16
# state after run_optimize on S = {0..9} u {65541}: key 0 run [(0,9)], key 1 array [5]; handle b0
facts = {
  'CI': {('b0',0,0), ('b0',1,1)}, 'CT': {('b0',0,2), ('b0',1,0)}, 'CC': {('b0',0,10), ('b0',1,1)},
  'NR': {('b0',0,1)}, 'El': {('b0',1,5)}, 'Ar': {('b0',1,0,5)},
  'RS': {('b0',0,0,0)}, 'RE': {('b0',0,0,9)}, 'NN': {('b0',11)}, 'NK': {('b0',2)},
  'Nat': {(m, m//2, m%2) for m in range(P+1)},
}
def dom(refs, consts):
    return {v for r in refs for t in facts[r] for v in t if isinstance(v,int)} | set(consts)
# to_list: refs {El, RS, RE}; constants: 1 (u'=u+1), P (output term k*P+l)
D = dom(['El','RS','RE'], [1, P])
out = set()
for (b,k,l) in facts['El']: out.add(k*P+l)
for (b,k,j,s) in facts['RS']:
    for (b2,k2,j2,e) in facts['RE']:
        if (b2,k2,j2) != (b,k,j): continue
        reach = {s}; fr = [s]
        while fr:
            u = fr.pop(); u2 = u+1
            if u2 in D and u2 <= e and u2 not in reach: reach.add(u2); fr.append(u2)
        out |= {k*P+l for l in reach if l in D}
print("D(to_list) Int part:", sorted(v for v in D if v < P), "| to_list =", sorted(out), "| expected", list(range(10))+[65541])
# with Nat referenced (fix argued): D contains 0..P
D2 = D | dom(['Nat'], [])
out2 = set(k*P+l for (b,k,l) in facts['El'])
for (b,k,j,s) in facts['RS']:
    e = 9; out2 |= {k*P+l for l in range(s, e+1) if l in D2}
print("with Nat referenced: to_list =", sorted(out2))
# select(10): container walk (j,p) edge CI(b,j,k) & CC(b,k,c) & p+c <= $i & j'=j+1 & p'=p+c; refs {CI, CC}; consts 0,1; param i=10
Ds = dom(['CI','CC'], [0,1,10])
state = {(0,0)}; fr=[(0,0)]
while fr:
    j,p = fr.pop()
    for (b,jj,k) in facts['CI']:
        if jj!=j: continue
        for (b2,k2,c) in facts['CC']:
            if k2==k and p+c<=10 and (j+1) in Ds and (p+c) in Ds and (j+1,p+c) not in state:
                state.add((j+1,p+c)); fr.append((j+1,p+c))
print("select(10) walk states:", sorted(state), "(needs (1,10): p'=10 in D only because $i=10 is mentioned)")
# select(3) on a state where container 0 has c=2 and container 1 c=5: p'=2 not in D unless stored
facts['CC'] = {('b0',0,2),('b0',1,5)}; facts['CI'] = {('b0',0,0),('b0',1,1)}
Ds = dom(['CI','CC'], [0,1,3]); state={(0,0)}; fr=[(0,0)]
while fr:
    j,p = fr.pop()
    for (b,jj,k) in facts['CI']:
        if jj!=j: continue
        for (b2,k2,c) in facts['CC']:
            if k2==k and p+c<=3 and (j+1) in Ds and (p+c) in Ds and (j+1,p+c) not in state:
                state.add((j+1,p+c)); fr.append((j+1,p+c))
print("select(3), CC = {2,5}: walk states", sorted(state), "(reaches (1,2): 2 is a stored count, so this instance survives)")
# select(6) with three array containers, keys 0,1,2, cardinalities 2,3,4: answer lies in key 2 at local index 1
facts['CI'] = {('b0',0,0),('b0',1,1),('b0',2,2)}; facts['CC'] = {('b0',0,2),('b0',1,3),('b0',2,4)}
Ds = dom(['CI','CC'], [0,1,6]); state={(0,0)}; fr=[(0,0)]
while fr:
    j,p = fr.pop()
    for (b,jj,k) in facts['CI']:
        if jj!=j: continue
        for (b2,k2,c) in facts['CC']:
            if k2==k and p+c<=6 and (j+1) in Ds and (p+c) in Ds and (j+1,p+c) not in state:
                state.add((j+1,p+c)); fr.append((j+1,p+c))
term = max(state)
print("select(6), CC = {2,3,4}: walk states", sorted(state), "terminal", term, "| correct terminal (2,5): reached =", (2,5) in state)
