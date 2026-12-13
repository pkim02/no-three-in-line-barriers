"""The 10 by 10 example. Python 3.10 or later, no packages or data files.

Single-site reconfiguration as in Kudriashov and Athanor Lab, paper 80.
The optional --shortest enumerates all legal 20-point endpoints.
"""
from collections import Counter
from itertools import combinations, product
import sys

N = 10
GRID = frozenset(product(range(N), repeat=2))
ROWS = ((7, 8), (0, 3), (2, 4), (9,), (5, 8),
        (2, 6), (0, 9), (1, 4), (1, 6), (5, 7))
START = frozenset((x, y) for y, row in enumerate(ROWS) for x in row)
# The destination is entry 123 in n10_iden, reflected in x+y=9.
# Each move toggles membership of the named point.
MOVES = ((2, 5), (4, 2), (5, 9), (2, 3), (4, 9), (5, 2),
         (9, 3), (9, 5), (0, 1), (5, 4), (3, 3), (2, 2),
         (2, 1), (8, 0), (0, 4), (5, 0), (8, 2))


def require(test, message):
    if not test:
        raise ValueError(message)


def collinear(p, a, b):
    return ((a[0] - p[0]) * (b[1] - p[1]) ==
            (b[0] - p[0]) * (a[1] - p[1]))


def legal(s):
    return s <= GRID and not any(collinear(*t) for t in combinations(s, 3))


def component(start=START):
    """Explore the actual boards. Do not identify boards up to symmetry."""
    queue = [start]
    seen = set(queue)
    for s in queue:
        for p in GRID:
            if p in s:
                if len(s) == 17:
                    continue
            elif any(collinear(p, a, b) for a, b in combinations(s, 2)):
                continue
            t = s ^ {p}
            if t not in seen:
                seen.add(t)
                queue.append(t)
    return seen


def endpoints():
    """Choose exactly two points per row, ruling out all later collinearities.

    Represent cell (x,y) by bit 10*y+x. Fill both rows and columns
    in a dynamic order, choosing a most constrained line each time.
    Keep every orientation and count each solution once.
    """
    cells = [(i % N, i // N) for i in range(N * N)]
    mask = [1 << i for i in range(N * N)]
    hits = [[0] * (N * N) for _ in cells]
    for i, p in enumerate(cells):
        for j, q in enumerate(cells[:i]):
            pair = sum(mask[k] for k, r in enumerate(cells)
                       if k != i and k != j and collinear(p, q, r))
            hits[i][j] = hits[j][i] = pair
    in_start = [int(p in START) for p in cells]
    axes = [sum(mask[k] for k, p in enumerate(cells) if p[d] == v)
            for d in (0, 1) for v in range(N)]
    own = [(p[0], p[1] + N) for p in cells]
    counts = Counter()
    # Bits in filled show the axes already containing one point.
    def visit(free, occupied, live, filled, common):
        if not live:
            counts[common] += 1
            return
        best = N + 1
        selected = 0
        active = live
        while active:
            a = active & -active
            active ^= a
            options = free & axes[a.bit_length()-1]
            need = 1 if a & filled else 2
            spare = options.bit_count() - need
            if spare < 0:
                return
            if spare < best:
                selected, best = options, spare
                last = need == 1
        # Pick the first remaining cell that the solution uses on
        # this axis. Earlier alternatives are then permanently absent.
        while selected:
            point = selected & -selected
            selected ^= point
            if not selected and not last:
                break
            free ^= point
            k = point.bit_length() - 1
            new = free
            through = hits[k]
            for i in occupied:
                new &= ~through[i]
            x, y = own[k]
            used = (1 << x) | (1 << y)
            visit(new, occupied + (k,), live & ~(used & filled),
                  filled | used, common + in_start[k])
    visit((1 << (N*N))-1, (), (1 << (2*N))-1, 0, 0)
    return counts


def main():
    require(len(START) == 19 and legal(START), 'start')
    counts = Counter(sum(collinear(x, a, b) for a, b in combinations(START, 2))
                     for x in GRID - START)
    require(min(counts) == 2 and counts[2] == 2, 'blocking counts')
    require(legal((START - {(7, 0), (8, 0)}) | {(7, 3)}), 'two deletions')
    print('Blocking pairs per empty site', dict(sorted(counts.items())))
    seen = component()
    sizes = Counter(map(len, seen))
    require(sizes == {17: 332, 18: 29, 19: 1}, 'component')
    outside = frozenset().union(*seen) - START
    require(outside == {(7, 3), (9, 4), (8, 9)}, 'unexpected new site')
    print('Boards reachable at floor 17', dict(sorted(sizes.items())))
    print('Only new sites', sorted(outside))
    t = START
    path = [len(t)]
    for p in MOVES:
        t = t ^ {p}
        require(legal(t), ('illegal move', p))
        path.append(len(t))
    require(len(t) == 20 and min(path) == 16 and len(START & t) == 11, 'walk')
    print('Successful walk', *path)
    print('PASS cheapest insertion 2, exact path deficit 3')
    if '--shortest' in sys.argv:
        counts = endpoints()
        print('Maximum boards by overlap', dict(sorted(counts.items())))
        require(sum(counts.values()) == 1135 and max(counts) == 11 and
                counts[11] == 1, 'endpoint overlap')
        require(len(MOVES) == 19 + 20 - 2*max(counts), 'shortest path')
        print('PASS all', sum(counts.values()), 'maximum boards checked,',
              'shortest route to any maximum has', len(MOVES), 'moves')


if __name__ == '__main__':
    main()
