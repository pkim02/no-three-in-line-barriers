"""A full 17 by 17 square with path deficit exactly three.

Run with Python 3. No packages, files or network access are required.

Question 1 and question 2 in section 10 of Athanor Lab's paper
https://rstation.ai/problems/no_three_in_line/papers/80

S is the ninth entry of n16_rot4, with one empty row and column added.
T is the first entry of n17_rct4. Both are from Flammenkamp's collection.
https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/
Each pair below gives the two x coordinates in row y, counting from zero.
"""
from collections import Counter
from itertools import combinations, product


def points(rows):
    return [(x, y) for y, row in enumerate(rows) for x in row]


S = points([(6,7), (9,13), (1,4), (5,8), (5,13), (11,12), (1,15), (3,15),
            (0,12), (0,14), (3,4), (2,10), (7,10), (11,14), (2,6), (8,9)])
T = points([(10,13), (1,7), (5,7), (0,12), (3,5), (12,14), (0,8), (14,15),
            (6,10), (1,2), (8,16), (2,4), (11,13), (4,16), (9,11), (9,15), (3,6)])
grid = set(product(range(17), repeat=2))


def collinear(p, q, r):
    x, y = p
    a, b = q
    u, v = r
    return (a-x)*(v-y) == (b-y)*(u-x)


for board, expected in [(S, 32), (T, 34)]:
    if not (len(board) == len(set(board)) == expected and set(board) <= grid):
        raise ValueError("Wrong size, repeated point or coordinates outside the square")
    for triple in combinations(board, 3):
        if collinear(*triple):
            raise ValueError(triple)

# The first point p added from outside S must break every blocking pair.
# Disjoint pairs require distinct deletions. Reinserting old points cannot
# get around this argument, which uses the board just before p is added.
counts = Counter()
for p in grid - set(S):
    pairs = [(a,b) for a,b in combinations(S, 2) if collinear(p, a, b)]
    if len(pairs) < 3 or len({q for pair in pairs for q in pair}) != 2*len(pairs):
        raise ValueError((p, pairs))
    counts[len(pairs)] += 1

# A 34-step path to another maximum. This endpoint is the half-turn
# of entry 255 in n17_iden from the same archive.
path = [
    ('-',1,2), ('-',4,10), ('-',10,11), ('+',16,2),
    ('-',6,14), ('+',1,14), ('-',8,15), ('+',4,15),
    ('-',13,4), ('+',10,16), ('-',10,12), ('+',16,12),
    ('-',0,9), ('+',8,9), ('-',9,1), ('+',0,10),
    ('-',12,5), ('+',10,1), ('+',13,5), ('-',4,2),
    ('+',4,11), ('+',12,2), ('-',2,14), ('-',3,10),
    ('+',6,16), ('-',7,0), ('+',2,10), ('+',7,14),
    ('-',0,8), ('+',0,0), ('+',3,4), ('-',15,7),
    ('+',9,7), ('+',15,8)
]
current = set(S)
sizes = [len(current)]
for i,(sign,x,y) in enumerate(path,1):
    p = (x,y)
    if sign == '-' and p in current:
        current.remove(p)
    elif sign == '+' and p in grid and p not in current:
        current.add(p)
    else:
        raise ValueError((i, "not a legal single update"))
    for triple in combinations(current,3):
        if collinear(*triple):
            raise ValueError((i, triple))
    sizes.append(len(current))

if len(current) != 34 or len(path) != 34 or min(sizes) != 29 or min(counts) != 3:
    raise ValueError("unexpected route or blocker minimum")
if len(set(S) ^ current) != len(path):
    raise ValueError("unexpected changes to shared points")

print("PASS. Two legal 34-point endpoints attain the row bound.")
print("Blocking pairs -> number of empty sites", dict(sorted(counts.items())))
print("All", sum(counts.values()), "empty sites have at least", min(counts), "disjoint pairs.")
print("Every path to a larger board visits a board of size at most", len(S)-min(counts))
print("The supplied path reaches size", sizes[-1], "in", len(path), "steps.")
print("Its smallest board has", min(sizes), "points. The exact path deficit is 3.")
