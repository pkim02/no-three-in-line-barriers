#!/usr/bin/env python3
"""Recompute the small-square theorem. Offline. Python 3.9+, C++20, 64-bit."""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd):
    print('Running', *[str(x) for x in cmd], flush=True)
    output = subprocess.check_output([str(x) for x in cmd], text=True)
    print(output.rstrip(), flush=True)
    return output


def check_line(line, reference, keys):
    row = dict(re.findall(r'(\w+)=(\d+)', line))
    for key in keys.split():
        require(row[key] == reference[key], (key, row[key], reference[key]))


def prove(directory, through):
    """Enumerate candidates twice and validate concrete single-site moves."""
    with (ROOT / 'results/smaller-squares.csv').open() as f:
        expected = {int(row['side']): row for row in csv.DictReader(f)}
    tools = {}
    for name in ['summit', 'rise', 'check_summits']:
        tools[name] = directory / name
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                        str(ROOT / 'src' / (name + '.cpp')), '-o',
                        str(tools[name])], check=True)
    for n in range(3, through + 1):
        print('Checking side', n, flush=True)
        ref = expected[n]
        starts = directory / f'a{n}.txt'
        first = run(tools['summit'], n, starts)
        require(first.strip().endswith('status=EXHAUSTED'), 'partial census')
        require(sha256(starts.read_bytes()).hexdigest() == ref['starts_sha256'],
                'candidate list differs from reference')
        for i, cap in enumerate([96, 2048, 50000, 1000000]):
            current = chr(97 + i) + str(n)
            later = directory / (chr(98 + i) + str(n) + '.txt')
            run(tools['rise'], n, cap, directory / (current + '.txt'),
                later, directory / (current + '.steps'))
            if not later.stat().st_size:
                break
        require(not later.stat().st_size, 'unresolved candidates')
        paths = run(tools['check_summits'], n, 'verify', directory)
        require(paths.strip().endswith('status=PASS'), 'path certificate')
        check_line(paths, ref, 'side starts larger better moves longest')
        audit = run(tools['check_summits'], n, 'recount', starts)
        require(audit.strip().endswith('status=PASS'), 'second enumeration')
        check_line(audit, ref, 'side boundary interior maximal')
    print('PASS every square of side 3 through', through, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=9, choices=range(3, 10))
    parser.add_argument('--keep', type=Path, help='store paths in a fresh directory')
    args = parser.parse_args()
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
        prove(args.keep.resolve(), args.through)
    else:
        with tempfile.TemporaryDirectory() as d:
            prove(Path(d), args.through)
