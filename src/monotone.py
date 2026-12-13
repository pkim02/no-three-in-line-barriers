"""Shortest possible path, provided a monotone reconfiguration exists.
Only delete from the start difference and only add from the target difference.
Defer each deletion until needed by an insertion.
"""
import sys
from itertools import combinations,product
from functools import lru_cache
from check_route import read

def solve(s,t,floor):
    remaining=t-s
    blocks={}
    for x,y in remaining:
        blocks[x,y]=[(a,b) for a,b in combinations((s|t)-{(x,y)},2)
                   if (a[0]-x)*(b[1]-y)==(b[0]-x)*(a[1]-y)]
    high=0
    @lru_cache(maxsize=250000)
    def explore(state):
        nonlocal high
        if t<=state:return [('-',p)for p in sorted(state-t)]
        choices=[]
        k=len(t & state)
        if k>high:high=k;print('matched',k,flush=True)
        for p in t-state:
            b=[pair for pair in blocks[p] if pair[0]in state and pair[1]in state]
            if len(b)>len(state)-floor:continue
            q=[tuple(x for x in pair if x not in t) for pair in b]
            for v in product(*q):
                potential=sum(sum((x in v or y in v) and x in state and y in state for x,y in blocks[u])for u in t-state-{p})
                choices.append((len(v),-potential,p,tuple(sorted(v))))
        for _,__,p,v in sorted(choices):
            child=explore((state-set(v))|{p})
            if child is not None:return [('-',x) for x in v]+[('+',p)]+child
        return None
    out=explore(frozenset(s))
    print('path length',None if out is None else len(out),explore.cache_info())
    return out
if __name__=='__main__':
    route=solve(read(sys.argv[1]),read(sys.argv[2]),int(sys.argv[3]))
    if route:
      with open(sys.argv[4],'w') as f:
        print('move,x,y',file=f)
        for sign,(x,y) in route:print(f'{sign},{x},{y}',file=f)
