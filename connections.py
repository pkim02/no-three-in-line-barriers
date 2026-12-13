#!/usr/bin/env python3
"""Check connections between maximum no-three-in-line boards. Python 3.10+.

Run detour.py too. Its exhaustive search proves the negative result for
the single exceptional vertex. This program proves all positive connections,
computes the exact endpoint partition at floor 18 and checks the separate
overlap question for the graph of completable sets.
"""
import csv
from collections import Counter, defaultdict
from pathlib import Path

from detour import START, WALK17, bits, legal, lines, maxima, options, replay, require

ROOT = Path(__file__).resolve().parent
COUNTS = {2: 1, 3: 2, 4: 11, 5: 32, 6: 50, 7: 132, 8: 380, 9: 368, 10: 1135}


class Groups:
    def __init__(self, size):
        self.owner = list(range(size))

    def find(self, i):
        while self.owner[i] != i:
            self.owner[i] = self.owner[self.owner[i]]
            i = self.owner[i]
        return i

    def join(self, i, j):
        x, y = self.find(i), self.find(j)
        self.owner[x] = y
        return x != y

    def profile(self):
        return Counter(Counter(self.find(i) for i in range(len(self.owner))).values())


def invariant(board):
    """Transpose and a reflection generate every symmetry of the square."""
    return all((board >> ((j % 10)*10 + j//10)) & 1 and
               (board >> (10*(j//10) + 9-j % 10)) & 1 for j in bits(board))


def forest():
    rows = defaultdict(list)
    with (ROOT / 'data/forest.csv').open() as f:
        for entry in csv.DictReader(f):
            n = int(entry['side'])
            require(n in COUNTS, 'invalid side')
            rows[n].append(entry)
    for n, total in COUNTS.items():
        table = lines(n)
        ends = maxima(n, table)
        require(len(ends) == total and
                all(s.bit_count() == 2*n and legal(s, n) for s in ends), 'maxima')
        g = Groups(total)
        moves = 0
        for row in rows[n]:
            a, b = int(row['first']), int(row['second'])
            require(0 <= a < total and 0 <= b < total, 'endpoint number')
            path = [int(p) for p in row['toggles'].split()]
            require(len(path) == len(set(path)), 'repeated toggle')
            end, _ = replay(ends[a], path, 2*n-3, n)
            require(end == ends[b] and g.join(a, b), 'edge or cycle')
            moves += len(path)
        if n == 10:
            require([s for s in ends if invariant(s)] == [START], 'square symmetry')
            require(g.profile() == {1134: 1, 1: 1}, 'forest')
            end, low = replay(START, WALK17, 17)
            require(low == 17 and g.join(ends.index(START), ends.index(end)),
                    'exceptional edge')
        require(g.profile() == {total: 1}, 'disconnected')
        print('Side', n, 'maxima', total, 'monotone edges', len(rows[n]),
              'single moves on those edges', moves, flush=True)
    return ends, table


def completable(ends):
    """Apply the endpoint-overlap lemma of Athanor Lab, paper 76.

    Two families of m-subsets are connected by an exchange or intersection
    precisely when their endpoints share at least m-1 points.
    """
    edges = [[] for _ in range(20)]
    for i, board in enumerate(ends):
        for j in range(i):
            edges[(board & ends[j]).bit_count()].append((i, j))
    g = Groups(len(ends))
    for m in range(20, 10, -1):
        for i, j in edges[m-1]:
            g.join(i, j)
        h = g.profile()
        print('Completable layer', m, 'endpoint groups', sum(h.values()))
        if m == 12:
            require(h == {1: 3, 1132: 1}, 'first split')
        if m == 11:
            require(h == {1135: 1}, 'connectivity')


def floor18(ends, table):
    """Visit every size-19 board that can reach a maximum at floor 18.

    A shared 18-set gives one exchange. Two 19-subsets of a single
    20-set also share an 18-set. Consequently this graph captures all
    walks through sizes 18, 19 and 20 between 19-point positions.
    """
    g = Groups(len(ends))
    queue = []
    found = {}
    count = Counter()

    def add(s, root, moves):
        if s in found:
            g.join(root, found[s])
        else:
            found[s] = root
            count[moves] += 1
            queue.append((s, root, moves))

    for i, end in enumerate(ends):
        for k in bits(end):
            add(end ^ (1 << k), i, 1)
    for s, root, moves in queue:
        _, swaps = options(s, table)
        for a, choices in swaps:
            smaller = s ^ (1 << a)
            for b in bits(choices):
                add(smaller | (1 << b), root, moves+2)
    with (ROOT / 'results/distance19.csv').open() as f:
        expected = {int(r['moves']): int(r['starts']) for r in csv.DictReader(f)}
    require(count == expected and count[1] == 22700 and len(found) == 207576,
            'distances to an optimum')
    require(g.profile() == {1: 247, 2: 16, 856: 1}, 'floor-18 components')
    print('Floor 18 reaches', len(found), 'size-19 boards. Largest distance', max(count))
    print('Maximum boards at floor 18 form 247 singletons, 16 pairs and a group of 856.')


if __name__ == '__main__':
    endpoints, data = forest()
    completable(endpoints)
    floor18(endpoints, data)
    print('PASS. Use detour.py to certify that the isolated maximum needs a repeated toggle.')
