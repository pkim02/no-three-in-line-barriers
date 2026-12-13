#!/usr/bin/env python3
"""Check the distributed tables and their relationship to the proofs, offline."""
import csv
from pathlib import Path
import re
import tempfile
from math import comb
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'src'))
from check_blockers import certify, read
from check_route import check
from recheck_pairs import replay


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def board(name):
    return ROOT / 'data' / (name + '.csv')


def main():
    examples = [
        ('17', 17, 3, 'other17', 32, 34),
        ('57', 57, 4, 'finish57', 112, 114),
        ('75a', 75, 3, 'larger75a', 144, 146),
        ('75b', 75, 2, 'from74-1', 146, 148)
    ]
    with tempfile.TemporaryDirectory() as temp:
        for tag, n, beta, comparison, m, t in examples:
            start, larger = board('start' + tag), board(comparison)
            require(len(read(start, n)) == m and len(read(larger, n)) == t, tag)
            certificate = board('pairs' + tag)
            generated = Path(temp) / 'new.csv'
            certify(n, beta, start, larger, generated)
            require(generated.read_bytes() == certificate.read_bytes(), tag)
            replay(n, beta, start, larger, certificate)
            with certificate.open(newline='') as f:
                require(min(int(r['count']) for r in csv.DictReader(f)) == beta, tag)
    route = check(17, board('start17'), board('finish17'), board('moves17'), 29)
    require(len(route) == 35 and len(route[0] ^ route[-1]) == 34, 'length')
    require(sum(comb(len(s), 3) for s in route) == 151113, 'triples')
    for a in (74, 76):
        for b in (1, 2):
            points = read(board(f'from{a}-{b}'), 75)
            require(len(points) == 148, 'crop or embedding')
    original = set(read(board('start75b'), 75))
    pulled = {(17, 17), (55, 55)}
    inserted = {(55, 17), (17, 55)}
    require(pulled <= original and not original & inserted, 'peer')
    from itertools import combinations
    from recheck_pairs import collinear
    require(not any(collinear(*a, *b, *c) for a, b, c in
                    combinations((original - pulled) | inserted, 3)), 'invalid peer')
    # The explorer contains its own copy so it works directly from disk.
    html = (ROOT / 'explore.html').read_text()
    packaged = json.loads(re.search(r'^const data=(.*);$', html, re.M)[1])
    steps = json.loads(re.search(r'^const route17=(.*);$', html, re.M)[1])
    with board('moves17').open(newline='') as f:
        require(steps == [[r['move'], int(r['x']), int(r['y'])]
                          for r in csv.DictReader(f)], 'viewer route')
    ten = json.loads(re.search(r'^const ten=(.*);$', html, re.M)[1])
    for alias, tag in [('s10', '10'), ('b10', '10b')]:
        with board('moves' + tag).open(newline='') as f:
            require(ten[alias] == [[r['move'], int(r['x']), int(r['y'])]
                                   for r in csv.DictReader(f)], 'viewer path on 10')
        path = check(10, board('start' + tag), board('finish' + tag),
                     board('moves' + tag), 16)
        require(len(path) - 1 == len(path[0] ^ path[-1]), 'no detour')
    layouts = dict(s10='start10', m10='finish10', b10='start10b', c10='finish10b',
                   s17='start17', m17='finish17', a17='other17',
                   s57='start57', m57='finish57', s75='from76-1', b75='from76-2',
                   c75='from74-1', d75='from74-2', e75='start75b',
                   f75='larger75a', g75='start75a')
    require(packaged.keys() == layouts.keys(), 'viewer entries')
    for alias, key in layouts.items():
        n = int(alias[1:])
        entry = packaged[alias]
        require(entry['n'] == n and list(map(tuple, entry['p'])) == read(board(key), n), key)
    print('PASS coordinates, pairs, route, 75 B peer and 16 interactive layouts')


if __name__ == '__main__':
    main()
