# The smallest square that forces a loss of three

A position is a set of distinct points of the integer square $G_n=\{0,\ldots,n-1\}^2$ with no three on a common line. One move adds or removes one point, preserving legality. Let $\delta(S)$ be the smallest temporary loss from the initial size needed to reach any maximum position. A floor of $f$ means that every position on the path must contain at least $f$ points.

**Theorem 1.** The least side length of a full square with a position of path deficit at least three is **10**.

**Theorem 2.** Among the 690,236 labelled legal positions of size 19 on $G_{10}$, exactly **16** have deficit three. They form two orbits under rotations and reflections. Every other legal position of size 19 has deficit at most two.

The 10-square existence proof for A is [formalized in Lean](../FullSquare10.lean). The smaller-square exclusion and the 19-point classification are computer-assisted finite proofs with independently checked paths and a second enumeration. They are not formalized in Lean.

## The two positions

Coordinates start at zero. The entries give the occupied columns at each height. [Start A](../data/start10.csv) and [start B](../data/start10b.csv) were found by searching the 19-point positions. The [route for A](../data/moves10.csv) and [route for B](../data/moves10b.csv) reach two different 20-point sets. No position can exceed 20 because each row holds at most two.

| Height | A | B |
| ---: | --- | --- |
| 9 | 5, 7 | 0, 6 |
| 8 | 1, 6 | 3, 5 |
| 7 | 1, 4 | 5, 8 |
| 6 | 0, 9 | 2, 8 |
| 5 | 2, 6 | 1, 7 |
| 4 | 5, 8 | 2, 9 |
| 3 | 9 | 7 |
| 2 | 2, 4 | 3, 6 |
| 1 | 0, 3 | 1, 4 |
| 0 | 7, 8 | 0, 9 |

The cheapest outside insertion in either position costs two deletions. In A, for example, remove $(7,0)$ and $(8,0)$ and insert $(7,3)$. This cuts the two lines that used to block the site. To see why this is insufficient to reach 20, explore the legal moves at floor 17.

| Start | Reachable size 17 | Size 18 | Size 19 | Size 20 | Total | Successful moves at floor 16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 332 | 29 | 1 | 0 | 362 | 17 |
| B | 379 | 32 | 1 | 0 | 412 | 15 |

For each start, put the position on a queue. For each queued position, toggle each of the 100 sites. Reject a removal below the floor and an insertion making the new point collinear with two current points. Queue every unseen resulting set. By induction on path length, exhausting the queue covers every reachable set. No symmetry reduction is used here. Each start is the only size-19 position in its component. Both walks at floor 16 explicitly attain the maximum. Thus each path deficit is exactly three.

A second argument for A uses only 22 sites. The [Lean file](../FullSquare10.lean) enlarges A by $(7,3),(9,4),(8,9)$. The resulting set $C$ contains three disjoint collinear triples, so every legal subset has at most 19 points. For each outside site $z$, the file proves that any legal subset of $C$ compatible with $z$ has size at most 16. Each of 62 sites has six disjoint obstructions, where an obstruction is a triple in $C$ or a pair in $C$ collinear with $z$. At 14 more sites it suffices to split on which member of one internal triple is missing. Two sites require a second such split. Each branch ends with enough disjoint obstructions. At floor 17 this prevents even the first insertion outside $C$, no matter how long the walk.

The [standalone checker](../check10.py) also enumerates every 20-point board with the optional `--shortest` flag. A maximum has two points on every row and column. Branch on a row or column with the fewest spare choices, selecting the first remaining occupied site in its fixed order and excluding skipped choices in that branch. Remove newly blocked sites. There are 1,135 labelled maxima, and just one shares 11 sites with A. None shares more. Every route from A to any maximum therefore needs at least $19+20-2\cdot11=17$ moves. The route for A attains both the best floor and the shortest length. [classify19.py](../classify19.py) also checks both overlap bounds. For B a unique maximum shares 12 sites and none shares more. The 15-move route for B is therefore shortest too.

## How to prove the exclusion on smaller squares

There is no need to store the graph of all legal positions.

Give the sites a fixed total order. For a site $(x,y)$ let $a=\min(x,n-1-x)$ and $b=\min(y,n-1-y)$. Prefer smaller tuples

$$
(\min(a,b),\max(a,b),y,x).
$$

For two positions of the same size, prefer the one containing the first site where they disagree. In particular all boundary sites come before all interior sites.

**Ascent lemma.** Suppose every legal position $S$ below size $2n$ can reach, without dropping below $s-2$ for $s=|S|$, either a larger position or one of the same size some rotation or reflection of which is preferred to $S$. Then every position can reach a maximum at cost at most two.

Indeed, order positions first by decreasing size and then by preference. Use induction along that finite order. In either case the endpoint, possibly after a symmetry, occurs earlier in the order. Its guaranteed continuation has floor at least $s-2$. Apply the inverse symmetry to every position of that continuation before concatenating. The symmetry itself is never counted as a legal move.

**Reduction.** Three simple observations allow most positions to be handled directly.

1. A noncanonical position can use the empty path and a better orientation. A nonmaximal position can add a point.
2. At an empty site, the pairs of current points blocking that site have disjoint endpoints. Otherwise three current points would lie on one line.
3. If exactly one pair blocks an empty site preferred to either endpoint, delete that endpoint and insert the vacant point. This is an ascent costing only one temporary deletion.

The remaining candidates are canonical, maximal positions of size below $2n$ in which every vacant site has at least two blocking pairs or has one pair with **both** endpoints preferred to the vacant site. There are no assumptions on symmetry of the position itself.

**First enumeration.** [summit.cpp](../src/summit.cpp) adds points in preference order. It records all presently free sites and all sites with exactly one blocker whose pair contains a less preferred endpoint. If a free site is skipped, it must eventually receive two blockers, since any future blocker uses a less preferred point. A new point supplies at most one blocker at a given site. This rules out branches with too few choices left. A boundary that has a better orientation can be discarded before the interior is examined. At each surviving leaf the entire position is checked for canonicity.

**Second enumeration.** [check_summits.cpp](../src/check_summits.cpp) fills the top and bottom rows, then the two outside columns without repeating the corners. It generates every legal interior subset in row-major order for each canonical boundary. This program steps along primitive lines and records whether a vacancy has either two blockers or a pair of more preferred endpoints. It compares the two complete lists of candidates as sorted sets and rejects duplicates.

**Path certificates.** [rise.cpp](../src/rise.cpp) searches using legal $(s-1)$-sets. A swap is realized by a deletion and then an insertion, both above or at the floor $s-2$. A single insertion may produce a preferred $s$-set, and two may produce a larger set. Time or node limits cannot certify an exclusion. Every remaining candidate must have an actual path. The second program reads the move lists, tests each insertion against all pairs using integer determinants, tests the floor after every move, and checks the size gain or the stated symmetry and strict preference. Unresolved inputs are transferred to the next pass and compared exactly.

| Side | Candidates | Reached larger | Reached preferred | Single moves checked |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 2 | 2 | 0 | 6 |
| 4 | 7 | 7 | 0 | 21 |
| 5 | 48 | 37 | 11 | 183 |
| 6 | 515 | 348 | 167 | 1,964 |
| 7 | 5,230 | 3,732 | 1,498 | 20,134 |
| 8 | 77,489 | 54,222 | 23,267 | 291,860 |
| 9 | 1,205,061 | 868,912 | 336,149 | 4,522,604 |

These categories describe the certificates returned by the search. A position can have both types of path. On sides 1 and 2 every subset can be completed by insertions alone. The ascent lemma proves the exclusion through side 9. Position A establishes sharpness.

## Classification one point below the maximum on side 10

A 19-point set has one row with one point and one column with one point. All other rows and columns hold two. [tenlayer.cpp](../src/tenlayer.cpp) encodes the two missing slots using an extra row and column of capacity one, disallowing their intersection. Each real position has one unique completion with those two bookkeeping cells, which participate in no collinearity constraints.

Independently, [tencheck.cpp](../src/tencheck.cpp) fixes the two deficient lines and fills whole rows, enforcing column capacities. The distances of the deficient lines from their nearest parallel boundary can be sorted as $0\leq y\leq x\leq4$ by a square symmetry. The multiplier for labelled counts is eight for unequal distances and four otherwise. The two programs compare the full lists of canonical maximal positions, including A and B.

| Property | Labelled | Up to all eight square symmetries |
| --- | ---: | ---: |
| Legal size 19 | 690,236 | 86,324 |
| Maximal size 19 | 667,536 | 83,483 |
| Deficit three | 16 | 2 |

As a cross-check, the 22,700 nonmaximal positions are exactly the 20 single-point deletions from each of the 1,135 maxima. Each has at most one completion, at the intersection of its two deficient lines.

After removing the orbits of A and B, the move verifier checks 83,481 maximal representatives. It confirms 2,450 size gains and 81,031 strict ascents, comprising 346,402 individual moves. Neither exceptional orbit can occur as the endpoint of such an ascent from a different position. Reversing the path would give a different reachable 19-point position at floor 17, contrary to the component counts. The finite induction therefore applies to the remaining size-19 positions. Each of A and B has eight distinct orientations, and the two orbits are disjoint. This proves Theorem 2.

The [floor-18 search](detour.md#the-floor-18-partition) refines this classification. The exact labelled counts at deficits 0, 1, 2 and 3 are 22,700, 184,876, 482,644 and 16 respectively.

## Reproduction and scope

From the repository root, run the following offline with Python 3.10+, Lean 4.36.0, and a recent 64-bit Clang or GCC with C++20 and 128-bit integers.

```sh
python3 check10.py
python3 check10.py --shortest
lean FullSquare10.lean
python3 minimality.py --through 8
python3 minimality.py
python3 classify19.py
```

The two longer scripts compile their own programs in a temporary directory. The complete side-9 check can take many minutes. `python3 minimality.py --keep my-run` retains the candidates and paths in a fresh directory. Each line in a candidate file contains the occupied cell numbers $x+ny$. In a path file toggle the listed nonnegative cell numbers in order. A final $-1$ marks a gain. A final $-2-g$ marks ascent after symmetry $g$, with bits 1, 2 and 4 selecting transposition, horizontal coordinate reversal and vertical coordinate reversal in that order. A line containing only $-10$ passes the position to the next search.

See [results](../results/smaller-squares.csv), the [Lean axiom report](../results/lean10.txt) and the [earlier work](sources.md). The least size proved here concerns path deficit. The two 10-square examples have first-insertion cost two. The [17-square example](../README.md) answers the stronger first-insertion existence question. The value of the maximum on the 75-square is a separate problem.
