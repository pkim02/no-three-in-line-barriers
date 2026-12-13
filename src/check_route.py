"""Check a signed path without relying on the search code."""
import csv
import sys
from itertools import combinations


def read(file):
    with open(file, newline='') as f:
        data = csv.reader(f)
        if next(data) != ['x', 'y']:
            raise ValueError('header')
        points = [(int(x), int(y)) for x,y in data]
    if len(set(points))!=len(points):
        raise ValueError('duplicate')
    return set(points)


def check(n, start, goal, file, floor):
    s = read(start)
    t = read(goal)
    steps = []
    with open(file, newline='') as f:
        data = csv.reader(f)
        if next(data) != ['move','x','y']:
            raise ValueError('move header')
        for sign,x,y in data:
            steps.append((sign,(int(x),int(y))))
    current = s.copy()
    visited = [current.copy()]
    heights = [len(s)]
    tested = 0
    for i in range(len(steps)+1):
        if i:
            sign,p = steps[i-1]
            if (sign,p in current) == ('-',True):
                current.remove(p)
            elif (sign,p in current) == ('+',False):
                current.add(p)
            else:
                raise ValueError((i,sign,p))
            visited.append(current.copy())
            heights.append(len(current))
        if not (len(current)>=floor and all(0<=x<n and 0<=y<n for x,y in current)):
            raise ValueError((i,'bounds'))
        for (a,b),(x,y),(u,v) in combinations(current,3):
            tested+=1
            if (a-u)*(y-v)==(x-u)*(b-v):
                raise ValueError((i,'collinear',(a,b),(x,y),(u,v)))
    if current!=t or len(t)!=2*n or min(heights)!=floor:
        raise ValueError('end or floor')
    print(f'PASS grid={n} initial={len(s)} final={len(t)} steps={len(steps)} floor={min(heights)} loss={len(s)-min(heights)} tripleChecks={tested}')
    return visited


if __name__=='__main__':
    check(int(sys.argv[1]),*sys.argv[2:5],int(sys.argv[5]))
