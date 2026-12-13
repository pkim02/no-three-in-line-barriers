"""Validate all cells of a supplied certificate using only determinants.

python3 recheck_pairs.py n k start.csv larger.csv blockers.csv
A failure raises an exception. Works even when Python assertions are off.
"""
import csv
import sys
from itertools import combinations, product

def collinear(x, y, a, b, c, d):
    return a*d - b*c == (d-b)*x + (a-c)*y

def insist(condition, *args):
    if not condition:
        raise ValueError(args)

def get_board(n, file):
    with open(file, newline="") as f:
        data = csv.reader(f)
        insist(next(data) == ["x", "y"], file)
        q = [(int(a), int(b)) for a, b in data]
    insist(len(q) == len(set(q)), file, "duplicate")
    for p in q:
        insist(0 <= min(p) <= max(p) < n, file, p)
    for a, b, c in combinations(q, 3):
        if collinear(*a, *b, *c):
            raise ValueError((file, a, b, c))
    return q

def replay(n, k, start, large, path):
    s = get_board(n, start)
    t = get_board(n, large)
    insist(len(s) < len(t), len(s), len(t))
    left = set(product(range(n), repeat=2)) - set(s)
    m = len(left)
    least = len(s)
    raw = [(i+1, j+1, d-b, a-c, a*d-b*c)
           for (i, (a, b)), (j, (c, d)) in combinations(enumerate(s), 2)]
    with open(path, newline="") as f:
        data = csv.reader(f)
        insist(next(data) == ["x", "y", "count", "blocking_pairs"], path)
        for a, b, c, row in data:
            x, y = int(a), int(b)
            left.remove((x, y))
            actual = {(i, j) for i, j, u, v, w in raw if u*x + v*y == w}
            supplied = [tuple(map(int, pair.split("-"))) for pair in row.split()]
            insist(actual == set(supplied) and len(actual) == len(supplied), x, y)
            insist(len({i for pair in supplied for i in pair}) == 2*len(actual), x, y)
            insist(k <= len(actual) == int(c), x, y)
            least = min(least, len(actual))
    insist(not left, len(left), "unaccounted sites")
    print(f"PASS side={n} start={len(s)} larger={len(t)} rows={m} minimum={least}")

if __name__ == "__main__":
    replay(int(sys.argv[1]), int(sys.argv[2]), *sys.argv[3:])
