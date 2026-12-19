import re,sys,os
base=sys.argv[1]
txt=open(os.path.join(base,'C-6-final.md'),encoding='utf-8').read().split('\n')
src={}
def get(f):
    if f not in src: src[f]=open(os.path.join(base,f+'.md'),encoding='utf-8').read().replace('\r\n','\n').split('\n')
    return src[f]
appx=next(j for j,l in enumerate(txt) if l.startswith('## Appendix'))
ATAG=re.compile(r'`\[A(\d+)\] \[src: (\S+) .*?, lines ([0-9–, ]+)[;\]]')
RTAG=re.compile(r'`\[R-(\d+): orchestrator\]`')
STAG=re.compile(r'`\[S: assembler\]`')
PTR=re.compile(r'^`\[amended by R-(\d+)\]`$')
marks=[]
for i,l in enumerate(txt[:appx]):
    m=ATAG.match(l)
    if m: marks.append((i,'A',m)); continue
    m=RTAG.match(l)
    if m: marks.append((i,'R',m)); continue
    m=STAG.match(l)
    if m: marks.append((i,'S',m))
hdrs={'| Id | Limitation | Label |','| Id | Limitation |','|---|---|---|','|---|---|'}
def scaffold(l):
    return (l.startswith('#') or l=='---' or PTR.match(l) is not None
            or (l.startswith('*') and l.rstrip().endswith('*')) or l.startswith('**FA-1′ ReportedFlush** *('))
bad=0; extra=0; ptrs={}; rblocks={}
for k,(i,kind,m) in enumerate(marks):
    end=marks[k+1][0] if k+1<len(marks) else appx
    body=[l for l in txt[i+1:end] if l.strip()]
    if kind=='R':
        rblocks[int(m.group(1))]=i
        continue
    if kind=='S':
        continue
    want=[]
    for part in m.group(3).replace(' ','').split(','):
        a,_,b=part.partition('–'); b=b or a
        want+=[x for x in (get(m.group(2))[n-1] for n in range(int(a),int(b)+1)) if x.strip()]
    got=[l for l in body if l not in hdrs or l in want]
    if got[:len(want)]!=want:
        bad+=1; print('MISMATCH A'+m.group(1))
    for l in got[len(want):]:
        p=PTR.match(l)
        if p: ptrs.setdefault(int(p.group(1)),[]).append('A'+m.group(1))
        elif not scaffold(l):
            extra+=1; print('UNEXPECTED after A%s: %s'%(m.group(1),l[:80]))
nA=sum(1 for x in marks if x[1]=='A')
nums=sorted(int(x[2].group(1)) for x in marks if x[1]=='A')
if len(set(nums))!=len(nums): print('DUPLICATE A numbers'); bad+=1
dangling=[n for n in ptrs if n not in rblocks]
print('A-blocks',nA,'(A1-A%d)'%max(nums),'assembler blocks',sum(1 for x in marks if x[1]=='S'),'mismatches',bad,'unexpected lines',extra)
print('R-blocks',sorted(rblocks),'pointers',{('R-%d'%n):v for n,v in sorted(ptrs.items())},'dangling',dangling)
sys.exit(1 if bad or extra or dangling else 0)
