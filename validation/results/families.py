# Classification of the 90 sealed items into data-model families; see FAMILIES.md.
# governing outcomes: I=informal U=unacceptable cost F=construction failure N=inherent X=ill-posed
out = {}
def s(code, ids):
    for i in ids.split(): out[i]=code
# round 1 (SUMMARY)
s('I','C1 C2 C3 C5 C9 BI-1 BI-4'); s('U','C6 C7 C8'); s('F','C4'); s('N','BI-2 BI-3 BI-5 BI-6')
# round 2 (SUMMARY)
s('I','P-A2 P-A4 P-B1 P-B2 P-B3 P-B4 PB2-2'); s('N','P-A1 P-A3 P-A5 PB2-1 PB2-3 PB2-4 PB2-5 PB2-6')
# round 3 (F-028 after section 4: V3-C5, V3-I1 -> U)
s('I','V3-C2 V3-C4 V3-C7 V3-C9 V3-C11 V3-C12 V3-I4'); s('U','V3-C3 V3-I2 V3-I5 V3-I6 V3-I7 V3-C5 V3-I1')
s('N','V3-C1 V3-C6 V3-C8 V3-C10'); s('X','V3-I3 V3-I8')
# round 4 (SUMMARY governing)
s('I','V4-C6 V4-C9 V4-C11 V4-I1 V4-I4 V4-I6 V4-I8'); s('U','V4-C1 V4-C2 V4-C3 V4-C4 V4-C5 V4-C10 V4-C12')
s('X','V4-C7 V4-C8 V4-I2 V4-I3 V4-I5 V4-I7')
# round 5 (F-032)
s('I','V5-I7 V5-I8'); s('U','V5-C2 V5-C3 V5-C7 V5-C8 V5-I4'); s('N','V5-C11 V5-C12 V5-I5 V5-I6')
s('F','V5-C1 V5-C4 V5-C5 V5-C6 V5-C9 V5-C10 V5-I1 V5-I2 V5-I3')
fam = [
 ('Key-value maps and registers','V3-C8 V3-C9 V4-C7 V5-C7 V5-I2 V5-I7 V5-C4'),
 ('Relational tables','C1 V4-C1 V4-C12 V5-C3'),
 ('Ordered indexes and priority structures','V3-C5 V3-C7 V4-C2 V4-C9 V4-C10 V3-C1 V5-C10 C9 V5-I8'),
 ('Spatial','C7 BI-3'),
 ('Graphs','BI-1 C5 V3-C3 V3-I4 V3-I7 C4'),
 ('Logs, journals and ledgers','P-A3 P-A5 V4-C3 V4-I5 V4-I7 V5-C1 V3-I1 V4-I4 V5-C11 BI-5'),
 ('Versioned and history','P-A1 P-A2 P-A4 PB2-1 PB2-2 PB2-4 PB2-6 V5-C9 V4-C4'),
 ('Sequences and queues','C2 V3-C10'),
 ('Sketches and filters','C3 V3-C2'),
 ('Bitmaps and succinct','V5-C5 V5-C8'),
 ('Text and search','V3-C4 V3-C6'),
 ('Block and device storage','V5-C2 V5-C6 V4-C5 PB2-3'),
 ('Sets, counters and mathematical','C6 C8 BI-2 BI-4 BI-6 V3-I2 V3-I3 V3-I5 V3-I6 V4-I1 V4-I2 V4-I3 V4-I8 V5-I1 V5-I3 V5-I5 V5-I4'),
 ('(not a data model) Composition across owners','PB2-5 V4-I6 V5-C12 V5-I6 V3-I8 V4-C8'),
 ('(not a data model) Failure and durability behaviour','P-B1 P-B2 P-B3 P-B4 V3-C11 V4-C11 V4-C6 V3-C12'),
]
seen=[i for _,ids in fam for i in ids.split()]
assert len(seen)==90 and len(set(seen))==90 and set(seen)==set(out), (len(seen), set(out)^set(seen))
inv=lambda i: i.startswith(('BI','PB2')) or '-I' in i
print('| Family | Items | Inventions | Within cost | Too costly | Build error | Inherent | Ill-posed |')
T=[0]*7
for name,ids in fam:
    L=ids.split(); c=[sum(out[i]==k for i in L) for k in 'IUFNX']
    row=[len(L),sum(map(inv,L))]+c; T=[a+b for a,b in zip(T,row)]
    print('|',name,'|',' | '.join(map(str,row)),'|')
print('| Total |',' | '.join(map(str,T)),'|')
fams=[f for f in fam if not f[0].startswith('(')]
print('families with >=1 within-cost:',sum(any(out[i]=='I' for i in ids.split()) for _,ids in fams))
print('families with >=1 accepted (any cost):',sum(any(out[i] in 'IU' for i in ids.split()) for _,ids in fams))
I=[i for i in out if inv(i)]; print('inventions',len(I),{k:sum(out[i]==k for i in I) for k in 'IUFNX'})
