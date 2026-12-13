#!/usr/bin/env python3
"""Classify the 19-point positions on the 10-square up to D4."""
import csv
from collections import Counter
import re
from itertools import combinations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check10 import GRID, START, collinear, component, legal
from minimality import ROOT, check_line, require, run


def board(path):
    with path.open() as f:
        return frozenset((int(r['x']), int(r['y'])) for r in csv.DictReader(f))


def copies(s):
    images = set()
    for _ in range(4):
        images.add(s)
        images.add(frozenset((y, x) for x, y in s))
        s = frozenset((9 - y, x) for x, y in s)
    return images


def special(tag, expected, expected_length):
    start = board(ROOT / 'data' / ('start' + tag + '.csv'))
    require(legal(start) and len(start) == 19, 'starting board')
    if tag == '10':
        require(start == START, 'standalone start')
    counts = [sum(collinear(p, a, b) for a, b in combinations(start, 2))
              for p in GRID - start]
    require(min(counts) == 2, 'first insertion')
    reached = component(start)
    require(Counter(map(len, reached)) == expected and
            {s for s in reached if len(s) >= 19} == {start}, 'isolated at 19')
    t = start
    low = len(t)
    with (ROOT / 'data' / ('moves' + tag + '.csv')).open() as f:
        steps = list(csv.DictReader(f))
    for step in steps:
        p = (int(step['x']), int(step['y']))
        require(step['move'] == ('-' if p in t else '+'), 'bad move')
        t = t ^ {p}
        require(legal(t), 'unsafe route')
        low = min(low, len(t))
    require(len(t) == 20 and low == 16 and len(steps) == expected_length and
            t == board(ROOT / 'data' / ('finish' + tag + '.csv')), 'walk')
    images = copies(start)
    print(tag, 'orbit', len(images), 'reachable', len(reached), 'floor 16',
          'moves', len(steps), flush=True)
    return images


def verify(folder):
    a = special('10', {17: 332, 18: 29, 19: 1}, 17)
    b = special('10b', {17: 379, 18: 32, 19: 1}, 15)
    require(len(a | b) == 16, 'two different full D4 orbits')
    exe = {}
    for stem in ['tenlayer', 'tencheck', 'rise', 'check_summits']:
        exe[stem] = folder / stem
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                        str(ROOT / 'src' / (stem + '.cpp')), '-o', str(exe[stem])],
                       check=True)
    one = ROOT / 'data/start10.csv'
    two = ROOT / 'data/start10b.csv'
    for first, second, distance in [(one, two, 17), (two, one, 15)]:
        large = run(exe['tenlayer'], 20, folder / 'full.txt', first, second)
        require('status=EXHAUSTED' in large, 'incomplete 20-layer')
        check_line(large, dict(sets='1135', reps='156'), 'sets reps')
        overlaps = [int(i) for i in re.findall(r'overlap=(\d+)', large)]
        require(19 + 20 - 2 * max(overlaps) == distance, 'shortest path')
    starts = folder / 'a10.txt'
    result = run(exe['tenlayer'], 19, starts, one, two)
    require('exceptions=1,1' in result and 'status=EXHAUSTED' in result,
            'incomplete 19-layer')
    expect = dict(sets='690236', reps='86324', maximal='667536', maxreps='83483')
    check_line(result, expect, 'sets reps maximal maxreps')
    audit = run(exe['tencheck'], starts, one, two)
    require('status=PASS' in audit, 'independent enumeration failed')
    check_line(audit, expect, 'sets reps maximal maxreps')
    for j, cap in enumerate([96, 2048, 50000, 1000000]):
        name = chr(97+j) + '10'
        todo = folder / (chr(98+j) + '10.txt')
        run(exe['rise'], 10, cap, folder / (name + '.txt'), todo,
            folder / (name + '.steps'))
        if not todo.stat().st_size:
            break
    require(not todo.stat().st_size, 'unresolved representatives')
    paths = run(exe['check_summits'], 10, 'verify', folder)
    require('status=PASS' in paths, 'invalid gain or ascent')
    check_line(paths, dict(starts='83481'), 'starts')
    print('PASS exactly 16 labelled 19-point boards have path deficit 3,',
          'all other legal 19-point boards have deficit at most 2.')


if __name__ == '__main__':
    with TemporaryDirectory() as folder:
        verify(Path(folder))
