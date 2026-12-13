#!/usr/bin/env python3
"""A forced detour from the symmetric maximum. Python 3.10+, no packages.

Each cell has number x + 10*y, with coordinates starting at zero.
Run this file on its own. All negative conclusions come from complete
finite enumerations. The two positive claims use explicit walks.
"""
from collections import Counter
from itertools import combinations
from math import gcd

ROWS = (4, 2, 1, 3, 0, 0, 3, 1, 2, 4)
START = sum(1 << (10*y + x) for y, a in enumerate(ROWS) for x in (a, 9-a))
WALK17 = (63, 21, 87, 81, 49, 69, 36, 27, 78, 76, 82, 42, 17,
          87, 69, 39, 95, 68, 27, 25, 4, 7, 71, 13, 74, 91)
WALK16 = (21, 36, 82, 81, 49, 78, 42, 4, 74, 17, 7, 95, 25, 63,
          39, 68, 71, 13, 76, 91)
FULL = (1 << 100) - 1


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask ^= x


def collinear(a, b, c, n=10):
    return ((b % n - a % n) * (c // n - a // n) ==
            (c % n - a % n) * (b // n - a // n))


def legal(board, n=10):
    return (0 <= board < 1 << (n*n) and
            not any(collinear(a, b, c, n) for a, b, c in combinations(bits(board), 3)))


def replay(board, path, floor, n=10):
    """Recheck each insertion with integer determinants."""
    require(legal(board, n) and board.bit_count() >= floor, 'initial position')
    low = board.bit_count()
    for p in path:
        require(0 <= p < n*n, 'move off board')
        if not (board >> p & 1):
            require(not any(collinear(a, b, p, n) for a, b in combinations(bits(board), 2)),
                    'collinear triple')
        board ^= 1 << p
        low = min(low, board.bit_count())
        require(low >= floor, 'floor')
    return board, low


def lines(n):
    """For every pair, mark every other point on its primitive lattice line."""
    table = [[0] * (n*n) for _ in range(n*n)]
    for i, j in combinations(range(n*n), 2):
        x, y = i % n, i // n
        a, b = j % n - x, j // n - y
        g = gcd(a, b)
        a, b = a // g, b // g
        z = 0
        for t in (-1, 1):
            u, v = x + t*a, y + t*b
            while 0 <= u < n and 0 <= v < n:
                k = n*v + u
                if k != j:
                    z |= 1 << k
                u, v = u + t*a, v + t*b
        table[i][j] = table[j][i] = z
    return table


def maxima(n, table, minimum=0):
    """Enumerate 2n-sets. Optionally require overlap with START on side 10."""
    require(2 <= n <= 10 and (not minimum or n == 10), 'side or overlap')
    axes = [sum(1 << (n*i + j) for j in range(n)) for i in range(n)]
    axes += [sum(1 << (n*j + i) for j in range(n)) for i in range(n)]
    through = [(1 << (k//n)) | (1 << (n+k%n)) for k in range(n*n)]
    answers = []

    def visit(board, chosen, free, live, once):
        if minimum and ((board | free) & START).bit_count() < minimum:
            return
        if not live:
            answers.append(board)
            return
        # Each row and column still needs one or two points, or is full.
        # Pick an unfinished axis with fewest spare choices.
        best = n+1
        active = live
        while active:
            bit = active & -active
            active ^= bit
            options = free & axes[bit.bit_length()-1]
            left = 1 if bit & once else 2
            slack = options.bit_count() - left
            if slack < 0:
                return
            if slack < best:
                best, pool, need = slack, options, left
        # Partition by the lowest-index point of this axis that is used
        # in the completion. A skipped choice stays excluded.
        while pool:
            bit = pool & -pool
            pool ^= bit
            if not pool and need == 2:
                break
            free ^= bit
            k = bit.bit_length()-1
            cuts = table[k]
            avail = free
            for p in chosen:
                avail &= ~cuts[p]
            pair = through[k]
            visit(board | bit, chosen + (k,), avail, live & ~(pair & once), once | pair)

    visit(0, (), (1 << (n*n))-1, (1 << (2*n))-1, 0)
    require(len(set(answers)) == len(answers), 'duplicate endpoint')
    return sorted(answers)


def options(board, table):
    """Return the points that can be inserted now or after each deletion."""
    pts = list(bits(board))
    touch = [0] * len(pts)
    one = two = 0
    for i, p in enumerate(pts):
        row = table[p]
        for j in range(i):
            hit = row[pts[j]]
            two |= one & hit
            one |= hit
            touch[i] |= hit
            touch[j] |= hit
    require(not (one & board), 'invalid position')
    free = FULL & ~(board | one)
    # Two different blocking pairs at the same vacant point are disjoint.
    # One deletion clears just free sites and sites with one incident pair.
    return free, ((p, free | (touch[i] & ~two)) for i, p in enumerate(pts))


def record(layer, board, ways, required):
    """Combine families of shortest walks to the same board.

    Keep the number of walks and the intersection of the sets of sites
    they have touched. Appending the same toggles to each incoming path
    takes the union of that intersection with the newly touched sites.
    """
    if board in layer:
        old, common = layer[board]
        layer[board] = old + ways, common & required
    else:
        layer[board] = ways, required


def search(table, monotone):
    """Traverse the 18-point layers. Test every possible two-step finish.

    A shortest walk seeking its first different maximum consists of two
    deletions, exchanges at size 18, and two insertions. The same is true
    up to first arrival for a walk that never toggles a cell twice.
    Both orders of a swap count if both are legal. The monotone search
    permits only deletion of old points and insertion of new ones.
    """
    layer = {}
    for a, b in combinations(bits(START), 2):
        removed = (1 << a) | (1 << b)
        layer[START ^ removed] = 2, removed
    allowed = FULL ^ START if monotone else FULL
    seen = set(layer)
    counts = []
    exits = {}
    while layer:
        d = len(counts)
        counts.append(len(layer))
        new = {}
        for board, (ways, common) in layer.items():
            free, swaps = options(board, table)
            possible = free & allowed
            if possible.bit_count() >= 2:
                for a, b in combinations(bits(possible), 2):
                    added = (1 << a) | (1 << b)
                    if (board | added) != START and not (table[a][b] & board):
                        record(exits, board | added, 2*ways, common | added)
            # The 26-move witness uses eleven swaps. Test the entire
            # eleventh layer. The monotone search has no depth cutoff.
            if not monotone and d == 11:
                continue
            for a, choices in swaps:
                if monotone and not (START >> a & 1):
                    continue
                for b in bits(choices & allowed):
                    toggles = (1 << a) | (1 << b)
                    q = board ^ toggles
                    if q not in seen:
                        orders = 2 if free >> b & 1 else 1
                        record(new, q, orders * ways, common | toggles)
        if exits:
            break
        seen.update(new)
        layer = new
    return counts, exits


def main():
    require(START.bit_count() == 20 and legal(START), 'symmetric start')
    targets = set()
    for floor, walk, length in ((17, WALK17, 26), (16, WALK16, 20)):
        end, low = replay(START, walk, floor)
        require(end != START and end.bit_count() == 20 and
                low == floor and len(walk) == length, 'escape walk')
        targets.add(end)
        print('Walk at floor', low, 'moves', length,
              'endpoint distance', (end ^ START).bit_count(), flush=True)
    require(len(targets) == 1, "same endpoint")
    target = targets.pop()
    table = lines(10)
    # Check the stepping method against the defining determinant for
    # all distinct triples, independently of the two walks above.
    for i, j in combinations(range(100), 2):
        expected = sum(1 << k for k in range(100)
                       if k != i and k != j and collinear(i, j, k))
        require(table[i][j] == table[j][i] == expected, 'line table')
    require(maxima(10, table, minimum=11) == [START], 'closer maximum')
    print('No other maximum shares more than 10 points', flush=True)
    normal, exits = search(table, False)
    require(normal == [190, 32, 48, 72, 124, 296, 944, 2144, 5924, 16804, 48800,
                       136524], 'ordinary layers')
    print('Ordinary layers through eleven exchanges', normal, flush=True)
    boards = Counter()
    paths = Counter()
    for finish, (count, touched) in exits.items():
        distance = (START ^ finish).bit_count()
        boards[distance] += 1
        paths[distance] += count
    require(boards == {20: 8, 22: 24, 24: 24}, 'nearest exits')
    require(paths == {20: 288, 22: 73344, 24: 409056}, 'shortest walks')
    count, common = exits[target]
    repeats = sorted(bits(common & ~(START ^ target)))
    require(count == 36 and repeats == [27, 69, 87], 'forced toggles')
    print('Shortest escapes', sum(paths.values()), 'to', sum(boards.values()), 'maxima')
    print('To the specified target', count, 'walks. Repeated cells', repeats, flush=True)
    strict, forbidden = search(table, True)
    require(not forbidden, 'monotone escape')
    require(strict == [190, 32, 48, 64, 108, 232, 600, 984, 1904, 3544, 5560,
                       7632, 8064, 7512, 5464, 2728, 880, 144, 16], 'monotone layers')
    print('All monotone layers', strict)
    print('PASS shortest escapes at floors 17 and 16 take 26 and 20 moves.')
    print('Every escape at floor 17 must toggle at least one cell more than once.')


if __name__ == '__main__':
    main()
