#!/usr/bin/env python3
"""Replay the projected components. Standard library, C++17 and POSIX sort."""
import argparse
import csv
import filecmp
import hashlib
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def run(argv, **kw):
    return subprocess.run(list(map(str, argv)), check=True, **kw)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(262144), b''):
            h.update(block)
    return h.hexdigest()


def build(tmp):
    exes = []
    for name in ('doors', 'reservoir'):
        exe = tmp / name
        run([*shlex.split(os.environ.get('CXX', 'c++')), '-std=c++17', '-O3',
             '-Wall', '-Wextra', ROOT / 'src' / (name + '.cpp'), '-o', exe])
        exes.append(exe)
    return exes


def replay(tmp, exes, row):
    board = row['board']
    outputs = []
    print('Replaying', board, flush=True)
    for exe in exes:
        unsorted = tmp / 'sets.txt'
        ordered = tmp / (exe.name + '.txt')
        cmd = [exe, row['n'], ROOT / 'data' / (board + '.csv'), row['slack'],
               '1000000', unsorted]
        summary = run(cmd, capture_output=True, text=True).stdout.splitlines()[-1]
        fields = dict(token.split('=') for token in summary.split())
        print(exe.name, summary, flush=True)
        if fields['status'] != 'EXHAUSTED':
            raise ValueError('The run did not exhaust the component')
        for field in ('n', 'old', 'slack', 'min', 'states', 'peak', 'equalOrLarger', 'larger'):
            if row[field] != fields[field]:
                raise ValueError((board, exe.name, field, row[field], fields[field]))
        with ordered.open('wb') as f:
            run(['sort', unsorted], stdout=f, env=dict(os.environ, LC_ALL='C', TMPDIR=str(tmp)))
        unsorted.unlink()
        if digest(ordered) != row['sha256']:
            raise ValueError((board, exe.name, 'digest mismatch'))
        outputs.append(ordered)
    if not filecmp.cmp(*outputs, shallow=False):
        raise ValueError((board, 'different components'))
    for f in outputs:
        f.unlink()
    print('MATCH', board, row['sha256'], flush=True)


def main():
    with (ROOT / 'results' / 'components.csv').open(newline='') as f:
        cases = {row['board']: row for row in csv.DictReader(f)}
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--case', choices=list(cases) + ['all', 'small'], default='all')
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        exes = build(tmp)
        run([sys.executable, ROOT / 'src/test_paths.py', *exes], cwd=tmp)
        for key, row in cases.items():
            if args.case in ('all', key):
                replay(tmp, exes, row)
    print('PASS', args.case, flush=True)


if __name__ == '__main__':
    main()
