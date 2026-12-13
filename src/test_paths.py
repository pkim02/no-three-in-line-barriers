"""Small exact oracles for the reconfiguration and insertion calculations.
Enumerate all legal sets once using plain determinants. Projection edges
are decided directly by the best overlap over all sets of the same type.
"""
from itertools import combinations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import random,subprocess,sys,re

def all_caps(n):
    pts=list(product(range(n),repeat=2))
    out=[]
    def place(s,start):
        out.append(frozenset(p[0]+n*p[1] for p in s))
        for t in range(start,n*n):
            x,y=pts[t]
            if any((a-x)*(d-y)==(b-y)*(c-x) for (a,b),(c,d) in combinations(s,2)):
                continue
            place(s+[pts[t]],t+1)
    place([],0)
    return out
def exact(caps,seed,b):
    d={}
    for p in caps:
        a=p-seed
        d[a]=min(len(seed-p),d.get(a,len(seed)))
    adj={}
    for a,k in d.items():
        if k>len(a)-1+b:continue
        for x in a:
            q=a-{x};adj.setdefault(a,set()).add(q)
            adj.setdefault(q,set()).add(a)
    empty=frozenset();todo=[empty];seen={empty}
    while todo:
        for y in adj.get(todo.pop(),()):
            if y not in seen:seen.add(y);todo.append(y)
    return seen,sum(bool(a) and d[a]<=len(a) for a in seen),d

def main():
    rng=random.Random(75142)
    pathbins=sys.argv[1:3]
    if len(pathbins)!=2: raise SystemExit('usage: test_paths.py path/to/doors path/to/reservoir')
    total=0
    with TemporaryDirectory(dir='.')as folder:
        src=Path(folder)/'in.csv';txt=Path(folder)/'out.txt'
        for n,reps in ((3,8),(4,20)):
            caps=all_caps(n);print('n',n,'caps',len(caps),flush=True)
            for rep in range(reps):
                seed=rng.choice([c for c in caps if len(c)==2*n-1-rep%min(3,n-1)])
                src.write_text('x,y\n'+''.join(f'{i%n},{i//n}\n' for i in sorted(seed)))
                for b in range(1,4):
                    states,peers,d=exact(caps,seed,b)
                    total+=1
                    for exe in pathbins:
                        res=subprocess.run([exe,str(n),str(src),str(b),str(len(caps)+1),str(txt)],check=True,capture_output=True,text=True)
                        tags=dict(t.split('=') for t in res.stdout.splitlines()[-1].split())
                        obs=set()
                        for line in txt.read_text().splitlines():
                            size,*ids=map(int,line.split())
                            if len(ids)!=len(set(ids)) or len(ids)!=size:raise ValueError(line)
                            obs.add(frozenset(ids))
                        higher=sum(bool(a) and d[a]<len(a) for a in states)
                        if int(tags['larger'])!=higher or obs!=states or int(tags['states'])!=len(states)or int(tags['equalOrLarger'])!=peers or tags['status']!='EXHAUSTED':
                            raise ValueError((n,b,exe,seed,len(obs),len(states),peers,tags))
                        txt.unlink()
    print('PASS projection cases',total,'per program')
if __name__=='__main__': main()
