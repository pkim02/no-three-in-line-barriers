"""Check overlaps against Achim Flammenkamp's 17-square catalogue, offline.

Usage: python3 -I -S catalog17.py path/to/files
See docs/nearest17.md for URLs. This checks the published lists as supplied.
It does not replace the independent enumeration in src/nearest17.cpp.
"""
import csv
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
from sys import argv

HASHES = {
    "n17_dia1":"4d0eba46466a49efcbbb2e8048fce3f44e08bd426c4fb276f31ce0e4a6321a8b",
    "n17_iden":"a6d5d3c3d023a0578faf4b8493b53b5b495349b87a3f59dfc17cf353797f17db",
    "n17_rct4":"33148d9a614d845b71d6f8f2aec0589a6e0e92cdeffd86f0d175adfd48841434",
    "n17_rot2":"a1f3feb9a257c5f2872c4b933d237614cc7896632ffd0bcdcbc13784721fbae5",
}


def points(file):
    with (Path(__file__).resolve().parent/"data"/file).open() as f:
        return frozenset((int(r["x"]),int(r["y"])) for r in csv.DictReader(f))


def decode(line):
    if len(line)!=35:
        raise ValueError("length")
    src = [(int(x,17),i//2) for i,x in enumerate(line[1:])]
    if len(set(src))!=34:
        raise ValueError("duplicate")
    # Two slopes from the same point on one unoriented line would give a triple.
    for i,(a,b) in enumerate(src):
        seen = set()
        for x,y in src[:i]:
            dx,dy = x-a,y-b
            g = gcd(dx,dy)
            d = min((dx//g,dy//g),(-dx//g,-dy//g))
            if d in seen:
                raise ValueError("collinear triple")
            seen.add(d)
    return src


def orbit(src):
    for s in (False,True):
        for w in (1,-1):
            for h in (1,-1):
                yield frozenset((8+w*(x-8),8+h*(y-8)) if not s else (8+w*(y-8),8+h*(x-8)) for x,y in src)


def main(root):
    S,T = points("start17.csv"),points("finish17.csv")
    counts = Counter()
    unique = set()
    records = 0
    for name,digest in HASHES.items():
        data = (root/name).read_bytes()
        if sha256(data).hexdigest()!=digest:
            raise ValueError("catalogue revision differs at "+name)
        for row,line in enumerate(data.decode("ascii").splitlines(),1):
            src = decode(line)
            records += 1
            for board in orbit(src):
                key = sum(1<<(x+17*y) for x,y in board)
                if key not in unique:
                    unique.add(key)
                    k = len(board & S)
                    counts[k]+=1
                    if k>=16:
                        print("overlap",k,"source",name,"row",row,"saved endpoint",board==T)
                        if board!=T:
                            raise ArithmeticError("unexpected maximum")
    print("records",records,"oriented sets",len(unique))
    print("overlap histogram",dict(sorted(counts.items())))
    if (records,len(unique),max(counts),counts[16])!=(7094,55576,16,1):
        raise ArithmeticError("unexpected census")
    print("PASS catalogue comparison")


if __name__ == "__main__":
    if len(argv)!=2:
        raise SystemExit("Usage: python3 -I -S catalog17.py directory")
    main(Path(argv[1]))
