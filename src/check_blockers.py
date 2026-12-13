#!/usr/bin/env python3
"""Test a full-square witness to a path deficit at least k.
Usage: python3 check_blockers.py n k start.csv larger.csv [blockers.csv]
No downloads or nonstandard packages. Point IDs in the last file are
1-based row numbers in the start data, not counting its column names.
"""
import csv, sys, math
from itertools import combinations, product
from collections import Counter

def read(path, n):
    with open(path, newline='') as f:
        rows=csv.reader(f)
        if next(rows)!=['x','y']: raise ValueError("bad column names")
        points=[(int(a),int(b)) for a,b in rows]
    if len(set(points))!=len(points): raise ValueError("repeated point")
    if not all(0<=x<n and 0<=y<n for x,y in points): raise ValueError("out of range")
    for (x,y),(a,b),(u,v) in combinations(points,3):
        if (x-u)*(b-v)==(y-v)*(a-u): raise ValueError("collinear triple")
    return points

def blocking_pairs(x,y,points):
    first={}; pairs=[]
    for i,(a,b) in enumerate(points,1):
        u,v=a-x,b-y
        g=math.gcd(u,v)
        if u<0 or u==0 and v<0: g=-g
        direction=(u//g,v//g)
        if direction in first: pairs.append((first[direction],i))
        else: first[direction]=i
    if len(set(i for e in pairs for i in e))!=2*len(pairs): raise ValueError("shared endpoint")
    for i,j in pairs:
        (a,b),(u,v)=points[i-1],points[j-1]
        if (a-x)*(v-y)!=(b-y)*(u-x): raise ValueError("pair verification failed")
    return pairs

def certify(n,k,seed,larger,output=None):
    s=read(seed,n); t=read(larger,n)
    if not len(s)<len(t): raise ValueError("second set must be strictly larger")
    data=[]
    occupied=set(s)
    for y,x in product(range(n),repeat=2):
        if (x,y) in occupied: continue
        pairs=blocking_pairs(x,y,s)
        if len(pairs)<k: raise ValueError((x,y,pairs))
        data.append((x,y,len(pairs),' '.join('%d-%d'%p for p in pairs)))
    if output:
        with open(output,'w',newline='') as f:
            out=csv.writer(f,lineterminator='\n')
            out.writerow(['x','y','count','blocking_pairs'])
            out.writerows(data)
    counts=Counter(r[2] for r in data)
    print('PASS n=%d start=%d larger=%d empty=%d beta=%d'%
          (n,len(s),len(t),len(data),min(counts)))
    print('counts: '+' '.join('%d:%d'%(i,counts[i]) for i in sorted(counts)))
if __name__=='__main__':
    certify(int(sys.argv[1]),int(sys.argv[2]),*sys.argv[3:])
