#!/usr/bin/env python3
"""Two specified 20-point boards. Count shortest routes at two floors.

Standalone Python 3.10+. Cells are x + 10*y, starting at zero.
A move toggles one cell. All 100 cells are available throughout.
"""
from itertools import combinations, permutations

GRID = frozenset(range(100))
A = frozenset([4, 5, 12, 17, 21, 28, 33, 36, 40, 49, 50, 59, 63, 66, 71, 78, 82, 87, 94, 95])
B = frozenset([5, 7, 12, 13, 25, 28, 33, 39, 40, 42, 50, 59, 66, 68, 74, 76, 81, 87, 91, 94])
FIRST = (63, 21, 87)
MIDDLE = (81, 49, 69, 36, 27, 78, 76, 82, 42, 17, 87, 69, 39, 95, 68, 27, 25, 4, 7, 71)
LAST = (13, 74, 91)


def require(test, reason):
    if not test:
        raise ValueError(reason)


def collinear(a, b, c):
    return ((a % 10 - c % 10) * (b // 10 - c // 10) ==
            (a // 10 - c // 10) * (b % 10 - c % 10))


def solve(floor, limit):
    # Each line lists the third sites forbidden by a pair.
    line = {(a, b): {p for p in GRID - {a, b} if collinear(a, b, p)}
            for a, b in combinations(range(100), 2)}
    ways, parents, layer = {A: 1}, {}, {A}
    for step in range(1, limit + 1):
        new = set()
        for s in layer:
            free = set(GRID - s)
            for a, b in combinations(sorted(s), 2):
                free.difference_update(line[a, b])
                if not free:
                    break
            choices = (free | s) if len(s) > floor else free
            for p in choices:
                t = s ^ {p}
                # Each site still differing from B needs at least one move.
                if step + len(t ^ B) > limit:
                    continue
                if t not in ways:
                    ways[t], parents[t] = 0, []
                    new.add(t)
                if t in new:  # Include every arrival at this minimum depth.
                    ways[t] += ways[s]
                    parents[t].append((s, p))
        if B in new:
            return step, ways[B], parents, len(ways)
        layer = new
    raise ValueError('no route within limit')


def routes(parents, s=B):
    if s == A:
        yield ()
        return
    for t, p in parents[s]:
        for prefix in routes(parents, t):
            yield prefix + (p,)


def main():
    for s in [A, B]:
        require(len(s) == 20 and s <= GRID and
                not any(collinear(*v) for v in combinations(s, 3)), 'endpoint')
    require(len(A ^ B) == 20, 'distance')
    length, count, parents, states = solve(17, 26)
    require((length, count, states) == (26, 36, 2416), 'floor 17')
    predicted = {x + MIDDLE + y for x in permutations(FIRST) for y in permutations(LAST)}
    actual = set(routes(parents))
    require(actual == predicted and len(actual) == 36, 'route description')
    print('Floor 17. All 36 shortest routes take 26 moves and agree on moves 4 through 23.')
    for path in actual:
        require({p for p in path if path.count(p) > 1} == {27, 69, 87}, 'repeated sites')
    length, count, _, states = solve(16, 20)
    require((length, count, states) == (20, 1612512, 1002), 'floor 16')
    print('Floor 16. The same endpoints have 1,612,512 shortest routes of 20 moves.')
    print('PASS')


if __name__ == '__main__':
    main()
