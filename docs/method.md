# How the path bounds are certified

## The question

Let $G_n$ be the set of integer points in $[0,n-1]^2$. A set is **safe** if no three of its points are collinear over the reals. All slopes count. A move adds or deletes exactly one point and must preserve safety. Every site of $G_n$ is available.

A maximal set permits no immediate addition. A maximum has the largest cardinality among all safe sets. For a start $S$ with $s=|S|$, the path deficit $\delta(S)$ is $s$ minus the highest possible minimum cardinality along a path to any maximum. Write $\beta(S)$ for the smallest number of old points one must delete to make a single outside point insertable. We use the definitions and simultaneous repair formula of [Kudriashov and Athanor Lab, §§2–3](https://rstation.ai/problems/no_three_in_line/papers/80).

The [17 × 17 result](../README.md) follows from the first insertion, a concrete path and a row bound. No graph enumeration is needed for that result. The following argument gives the stronger lower bounds on the larger boards.

## Forget the identities of deleted points

For a current set $T$ retain only $A=T\setminus S$. Define $\mu(A)$ to be the smallest number of deletions from $S$ needed to allow all of $A$ simultaneously, with $\mu(A)=\infty$ if $A$ contains a triple.

To compute $\mu(A)$ for safe $A$,

1. Force deletion of every old point on a line through two points of $A$. Call this set $F$.
2. On $S\setminus F$, join two old points by an edge if their line contains a point of $A$.
3. Add the size of a minimum vertex cover of this graph to $|F|$.

Step 1 eliminates exactly the possible triples with two new points. Step 2 records the remaining triples with one new point. All-old and all-new triples are already excluded. Thus every feasible removal contains $F$ and a cover, and every such removal suffices.

## A graph that contains every projected walk

Fix an allowed temporary loss $b$. For each nonempty set $A$ of new sites and for each $x\in A$, join $A$ and $A\setminus\{x\}$ by an undirected edge if and only if

$$
\mu(A)\le |A|+b-1.
$$

Take a genuine walk that stays at size at least $s-b$. A move changing only an old point leaves the projection unchanged. If the projection changes by one new point, the old points on the two sides of that move are identical. At least $\mu(A)$ old points are absent on the side with $A$. The smaller side has size at most $s-\mu(A)+|A|-1$. Comparing this with $s-b$ gives the edge condition.

It follows that the connected component of the empty set in this graph contains **every possible projection along every walk at this floor**. Consecutive projected edges might require different choices of old sites. That can add extra walks, which is harmless for the following exclusion.

- If $\mu(A)\ge |A|$ at every nonempty vertex of the component, even the largest compatible board at each such vertex has size at most $s$. No walk reaches a larger board.
- If every inequality is strict, a different board of size $s$ is impossible as well.
- At $A=\varnothing$ the current set is simply a subset of $S$.

The argument allows arbitrary backtracking and no bound on path length. Only the starting configuration is fixed. The walks have no symmetry restrictions.

## Completed component searches

The floor is **included** throughout the walk. A peer is a nonempty projection with $\mu(A)=|A|$. A gain has $\mu(A)<|A|$. The last column counts projections, not lifts to original boards.

| Start | Floor tested | Vertices including empty | Max new sites | Peers | Gains |
| --- | ---: | ---: | ---: | ---: | ---: |
| [57](../data/start57.csv) | 105 | 176,454 | 18 | 0 | 0 |
| [75 A](../data/start75a.csv) | 138 | 238,779 | 15 | 0 | 0 |
| [75 B](../data/start75b.csv) | 140 | 664,551 | 24 | 1 | 0 |
| [74 layout A](../data/from74-1.csv) | 142 | 27,705 | 10 | 0 | 0 |
| [74 layout B](../data/from74-2.csv) | 142 | 61,391 | 11 | 0 | 0 |
| [76 crop A](../data/from76-1.csv) | 142 | 292,532 | 17 | 0 | 0 |
| [76 crop B](../data/from76-2.csv) | 142 | 60,029 | 10 | 0 | 0 |

For the 57-grid, 112 points at floor 105 means an allowed loss of seven. No gain is possible, so any path to 113 must lose **at least eight**. A [114-point set](../data/finish57.csv) attains the row bound. For 75 A and B, existence of a larger set is enough to bound the path deficit without knowing the exact maximum. In 75 B, deleting $(17,17)$ and $(55,55)$ and inserting $(55,17)$ and $(17,55)$ realizes the unique peer projection. The cheapest first insertion costs two deletions. The loss required to get a net gain is at least seven.

The four 148-point starts may already be maximum. We only assert that reaching a **different** board of size at least 148 from one of them requires visiting size 141 or less.

## Reproduction and failure conditions

[doors.cpp](../src/doors.cpp) groups old points by normalized direction through an outside point, retaining both endpoints of a pair. It handles forced deletions, reduces each leaf by taking its neighbor, and otherwise branches on the two endpoints of an uncovered edge. Replacing a chosen leaf by its neighbor never increases a cover. Sets of new points are stored as sorted coordinate indices in an open-addressed table with full equality tests.

[reservoir.cpp](../src/reservoir.cpp) walks along grid lines in primitive steps to construct its pairs and forced deletions. It solves a vertex cover test by selecting a vertex of degree at least two and branching between deleting it and deleting all its neighbors. Once all remaining edges are disjoint their number is the exact residual cover cost. This implementation uses a different representation and a separate hash table.

Both programs visit every retained state once. They test upward edges at deletion budget $|A|+b$ when appending a new point to $A$, and downward edges at budget $|A|+b-1$ when removing one. They prune with forced vertices plus a matching on the remaining graph. If the resulting lower bound is $L$ and a prospective site has $q$ disjoint blocking pairs completely outside the packed vertices, the enlarged cost is at least $L+q$. In particular, with only $r$ deletions to spare at least one of any $r+1$ pairs must touch the packing. This justifies the inverted index used by the first program for $r<4$. Both programs also test for new collinear triples.

Run [reproduce.py](../reproduce.py) to build both C++ programs, run the small tests, and compare every component. The state limit is one million per case. Reaching that limit or a projection with 32 new sites signals `CUTOFF`. The replay rejects every non-exhausted run. Hashes are used for indexing and reproducibility. No approximate deduplication is used.

Each emitted line consists of $|A|$ followed by the sorted zero-based indices $x+ny$ of the sites of $A$, separated by single spaces with an LF terminator. The empty set is a line containing `0`. The script compares both complete files byte for byte after `LC_ALL=C sort` and checks their SHA-256 digests against [components.csv](../results/components.csv). The [reference log](../results/reference.log) records one run. Timings depend on the machine.

[The small-grid oracle](../src/test_paths.py) enumerates all safe subsets on the 3 × 3 and 4 × 4 squares. It computes $\mu$ directly from the best overlap with each start, avoiding the vertex-cover calculation. It checks the projected components, peers and gains on 84 start/budget combinations per implementation.

## Which parts are formal?

The [proof for side 10](ten.md) gives a second method using a set of 22 allowed sites. [FullSquare10.lean](../FullSquare10.lean) proves the claims about A, including the existence of a 17-move route. The shortest distances, side-length minimality and complete 19-point classification use separate computations.

[FullSquare17.lean](../FullSquare17.lean) is self-contained. `Path` permits nested consecutive sets and proves the lower bound. `Walk` counts genuine one-point changes and witnesses the upper bound. The obstruction uses explicit disjoint-pair hints at all empty sites. Lean checks the hints, the route and the row bound.

[Barrier57.lean](../formal/Barrier57.lean) and [Barrier75.lean](../formal/Barrier75.lean) are optional checks of the first-insertion bounds only, respectively four and three for 57 and 75 A. These two files use `native_decide` for the finite predicates and rely on Lean's compiler. The stronger bounds in the table above are computational proofs with the C++ programs.
