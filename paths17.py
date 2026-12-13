"""Count the 34-move walks between start17 and finish17 in both directions.

Run with python3 -I -S paths17.py (Python 3.10 or later, standard library).
The separate C++ search certifies uniqueness of the nearest maximum.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import csv

DATA = Path(__file__).resolve().parent / "data"


def read(name):
    with (DATA / name).open() as f:
        return {(int(row['x']), int(row['y'])) for row in csv.DictReader(f)}


def flat(p):
    return 17*p[1]+p[0]


START = read("start17.csv")
FINISH = read("finish17.csv")
SITES = sorted(START | FINISH, key=flat)
BITS = {p:1<<i for i,p in enumerate(SITES)}
S = sum(BITS[p] for p in START)
T = sum(BITS[p] for p in FINISH)


def collinear(a,b,c):
    x,y = a
    u,v = b
    r,s = c
    return (x-r)*(v-s) == (y-s)*(u-r)


def forbidden_pairs():
    # For every possible insertion, list all pairs that forbid it.
    tests = {key:[] for key in BITS.values()}
    for a,b,c in combinations(SITES,3):
        if collinear(a,b,c):
            triple = BITS[a] | BITS[b] | BITS[c]
            for m in (S,T):
                if m & triple == triple:
                    raise ValueError("collinear triple in endpoint")
            for p in (a,b,c):
                tests[BITS[p]].append(triple ^ BITS[p])
    return tests


PAIRS = forbidden_pairs()


def bits(x):
    while x:
        v = x & -x
        yield v
        x -= v


def next_states(board, target, floor):
    """Every legal one-site change reducing the symmetric difference."""
    if board.bit_count() > floor:
        for v in bits(board & ~target):
            yield board ^ v
    for v in bits(target & ~board):
        if all((board & p) != p for p in PAIRS[v]):
            yield board | v


def counts(start, target, floor):
    ways = {start:1}
    step = {start}
    for _ in range((start^target).bit_count()):
        layer = defaultdict(int)
        for board in step:
            for other in next_states(board,target,floor):
                layer[other] += ways[board]
        step = layer.keys()
        ways.update(layer)
    return ways


def analyze(floor):
    pref = counts(S,T,floor)
    suff = counts(T,S,floor)
    total = pref.get(T,0)
    if total != suff.get(S,0):
        raise ArithmeticError("different totals by direction")
    layers = [dict() for _ in range(35)]
    for state in pref.keys() & suff.keys():
        layers[(state^S).bit_count()][state] = pref[state]*suff[state]
    if any(sum(level.values()) != total for level in layers):
        raise ArithmeticError("route count across a cut")
    return total, layers, pref, suff


def visits(layers,floor):
    """Count how many different steps have the minimum allowed size."""
    f = {S:Counter({0:1})}
    for layer in layers[1:]:
        g = defaultdict(Counter)
        for board,polynomial in f.items():
            for after in next_states(board,T,floor):
                if after in layer:
                    k = int(after.bit_count()==floor)
                    for i,c in polynomial.items():
                        g[after][i+k] += c
        f = g
    return dict(sorted(f[T].items()))



def components(layers, start, target, width, intersection=0):
    """Sizes of components of direct walks under reordering short windows.

    At board b, keep the sizes of the classes of prefixes ending at b.
    For each recent ancestor a, store a vector indexed by the classes at a.
    Its value is the class at b after appending any walk from a to b.
    The value is independent of that walk because the window fits.
    """
    prev = {start: ([1], {start:[0]})}
    for layer in layers[1:]:
        cur = {}
        for b in layer:
            # One element per class on each incoming edge.
            parent = []
            size = []

            def root(i):
                while i != parent[i]:
                    parent[i] = parent[parent[i]]
                    i = parent[i]
                return i

            def merge(i,j):
                x,y = root(i),root(j)
                if x != y:
                    if size[x] < size[y]:
                        x,y = y,x
                    parent[y] = x
                    size[x] += size[y]

            through = {}
            for p in next_states(b,start,29):
                if p not in prev:
                    continue
                weights, maps = prev[p]
                base = len(parent)
                parent.extend(range(base,base+len(weights)))
                size.extend(weights)
                for a,vector in maps.items():
                    # Optional restriction for the one-extra-deletion argument.
                    if (a & b).bit_count() < intersection:
                        continue
                    if a in through:
                        for i,j in zip(through[a],vector,strict=True):
                            merge(i,base+j)
                    else:
                        through[a] = [base+j for j in vector]

            roots = [i for i,u in enumerate(parent) if i==u]
            ids = {u:i for i,u in enumerate(roots)}
            near = {a:[ids[root(i)] for i in v] for a,v in through.items()
                    if (a^b).bit_count()<width}
            near[b] = list(range(len(roots)))
            cur[b] = ([size[i] for i in roots], near)
        prev = cur
    return Counter(prev[target][0])


def rerouting(layers,total):
    print("Classes of routes by window length",flush=True)
    for width,overlap in ((2,0),(3,0),(4,0),(4,28)):
        front = components(layers,S,T,width,overlap)
        back = components(layers[::-1],T,S,width,overlap)
        if front!=back or sum(z*n for z,n in front.items())!=total:
            raise ArithmeticError("inconsistent component sizes")
        print("width",width,"overlap",overlap,"classes",sum(front.values()),
              "smallest",min(front),"largest",max(front),flush=True)
        print("size x frequency",sorted(front.items()),flush=True)
    print("PASS identical size distributions in both directions")


def checkpoints(layers,total):
    """A keeps the old point (10,12). B already has the point (16,12)."""
    keep, add = BITS[10,12], BITS[16,12]
    pref = {S:Counter({"":1})}
    for t,layer in enumerate(layers[1:],1):
        cur = defaultdict(Counter)
        for p,strings in pref.items():
            for q in next_states(p,T,29):
                if q not in layer:
                    continue
                label = ""
                if t in (12,14,16):
                    if bool(q & keep)==bool(q & add):
                        raise ArithmeticError("unexpected checkpoint")
                    label = "A" if q&keep else "B"
                for s,count in strings.items():
                    cur[q][s+label] += count
        pref = cur
    words = pref[T]
    if sum(words.values())!=total or len(words)!=4:
        raise ArithmeticError("checkpoint count")
    print("checkpoints",dict(sorted(words.items())),flush=True)



def main():
    if (len(START),len(FINISH),len(SITES)) != (32,34,50):
        raise ValueError("sizes")
    if any(x<0 or y<0 or x>=17 or y>=17 for x,y in SITES):
        raise ValueError("bounds")
    for floor in (30,29,28):
        total,layers,pref,suff = analyze(floor)
        print("floor",floor,"walks",total,"viable positions",sum(map(len,layers)),flush=True)
        if floor==30:
            if total: raise ArithmeticError("path at floor 30")
            continue
        if floor==29:
            print("viable positions by step",*[len(x)for x in layers])
            print("size ranges",*(str(min(y.bit_count() for y in x))+'-'+str(max(y.bit_count() for y in x)) for x in layers))
            for j in (12,14,16):
                for b in sorted(layers[j]):
                    print("step",j,"prefixes",pref[b],"suffixes",suff[b],"through",layers[j][b],"mask",hex(b))
            hist = visits(layers,floor)
            if sum(hist.values())!=total:
                raise ArithmeticError("distribution")
            print("times at floor",hist)
            checkpoints(layers,total)
            rerouting(layers,total)
    print("PASS both directions agree at every step")


if __name__ == "__main__":
    main()
