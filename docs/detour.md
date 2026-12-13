# The forced detour

[Illustrated proof](detour.pdf) · [Save the self-contained interactive replay](https://raw.githubusercontent.com/pkim02/no-three-in-line-barriers/main/detour.html) · [Standalone checker for the pair](../same_target.py)

Place 20 points on a 10 × 10 square with no three collinear. Change one site at a time, adding or removing a point and maintaining legality. Call the minimum number of points you must keep the **floor**. All 100 lattice sites are available, even sites absent from both endpoints.

## Two specified maxima

In this note A and B are **20-point boards**. The separate [19-point examples](ten.md) use their own labels. Coordinates start at zero. Each entry below gives the occupied columns in that row.

| Row | Start A | Goal B |
| ---: | :---: | :---: |
| 9 | 4, 5 | 1, 4 |
| 8 | 2, 7 | 1, 7 |
| 7 | 1, 8 | 4, 6 |
| 6 | 3, 6 | 6, 8 |
| 5 | 0, 9 | 0, 9 |
| 4 | 0, 9 | 0, 2 |
| 3 | 3, 6 | 3, 9 |
| 2 | 1, 8 | 5, 8 |
| 1 | 2, 7 | 2, 3 |
| 0 | 4, 5 | 5, 7 |

Both boards are optimal because each row can hold at most two points. Both appear in [Flammenkamp’s collection](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/). A is the first entry of n10_full. B is the transpose of entry 64 of n10_iden. Here we study the walks between these and other previously known boards.

**Theorem 1.** At floor 17 the shortest walks from A to B take 26 moves. There are exactly **36** such walks, all agreeing on moves 4 through 23. At floor 16 the shortest walks take 20 moves and there are **1,612,512** of them.

Encode a cell by $x+10y$. For example, 87 means $(7,8)$. The 36 shortest walks at floor 17 have this form.

1. Remove 63, 21 and 87 in any order.
2. Make the following 20 moves in order, with a plus for insertion and a minus for deletion.

~~~text
+81  -49  +69  -36  +27  -78  +76  -82  +42  -17
+87  -69  +39  -95  +68  -27  +25  -04  +07  -71
~~~

3. Add 13, 74 and 91 in any order.

Thus 87 leaves and returns. Both 69 and 27 enter temporarily. These three sites account for all six moves beyond the 20 forced by the symmetric difference of the endpoints.

**Proof by breadth-first search.** From each legal board try all permitted removals and all insertions that create no triple with an occupied pair. Generate positions one move at a time from A. For a trial length $L$, discard $S$ at depth $j$ only if it was reached earlier or

$$j+|S\mathbin{\triangle} B|> L.$$

Each differing cell must change at least once. A prefix arriving later at the same board cannot belong to a shortest route. Record all predecessors arriving at the earliest time. The number of shortest prefixes reaching each board is the sum of those for its predecessors, with count one at A. Stop after completing the first layer that contains B.

| Floor | Trial length | Boards retained including A and B | First arrival at B | Number of walks |
| ---: | ---: | ---: | ---: | ---: |
| 17 | 26 | 2,416 | 26 | 36 |
| 16 | 20 | 1,002 | 20 | 1,612,512 |

[The short Python program](../same_target.py) uses sets of cells, tests collinearity by integer determinants and compares the complete list of 36 shortest routes with the description above. The [interactive version](../detour.html) uses bit masks. It computes suffix counts backward from B to let you select any shortest route by index. Both searches use labelled positions.

## Every possible destination

Call a walk **monotone** if no site changes more than once. An **escape** from A ends at the first different 20-point board visited.

**Theorem 2.** At floor 17 every escape from A changes at least one site more than once. This includes walks of arbitrary length to any different maximum. The shortest escapes have length 26. At floor 16 the shortest escapes have length 20, which is optimal even without a floor.

A legal 19-point board has exactly one deficient row and one deficient column. Only their intersection could complete it. Distinct maxima therefore cannot share 19 points. A shortest escape never revisits A, and neither can a monotone one. Each such walk starts with two deletions and ends with two additions.

Between these pairs, the walk passes through a sequence of 18-point boards. Two moves take it through size 17 or 19 and back to 18. Returning to the same 18-point board would repeat a toggle and could be removed. Every other pair of moves is an exchange. Removing first always works for an exchange between legal boards. Inserting first works precisely when the union is legal.

[The checker for arbitrary goals](../detour.py) starts at all 190 pairs of deletions from A. For each board it tests all possible finishes by two insertions and generates all legal exchanges. Blocking pairs at a vacant site are disjoint, since otherwise three occupied points would be collinear. So a deletion frees a blocked site exactly when it removes an endpoint of that site’s sole blocking pair. The checker builds line masks by primitive lattice steps and verifies them against all integer determinants.

**Distance.** At floor 17, the first 11 layers, indexed 0 through 10, contain 75,378 distinct boards and no finish. The next layer contains 136,524 more boards and gives the first finishes. A walk of 11 exchanges has $2+2\cdot11+2=26$ moves. The endpoint sets can be counted without identifying rotations or reflections. For path counts, each initial and final pair has two orders. Each exchange has one or two orders under the rule above.

| Sites differing from A | Target maxima reached in 26 moves | Shortest walks |
| ---: | ---: | ---: |
| 20 | 8 | 288 |
| 22 | 24 | 73,344 |
| 24 | 24 | 409,056 |
| **Total** | **56** | **482,688** |

**No monotone escape.** Only delete points originally in A and only add points originally outside A. Every walk obeying those two restrictions changes any site at most once, and all monotone walks obey them. The same exchange search runs to exhaustion, visiting 45,706 distinct 18-point boards. None admits a finish satisfying the restrictions.

**Unrestricted lower bound.** To search for another maximum sharing at least 11 points with A, require two points in every row and column. Choose an unfilled axis and branch according to its first remaining point, excluding earlier candidates. Exclude sites on lines through already chosen pairs. A branch can be dropped if fewer than 11 sites of A remain occupied or available in total. Only A survives. Thus a different maximum differs at 20 or more sites. The floor-16 path to B attains that bound.

## Is A exceptional?

**Theorem 3.** Form a graph whose vertices are the labelled maximum boards on a full square and whose edges mean that a monotone walk losing at most three points exists between the two maxima. On every side through 9 this graph is connected. On side 10 its components are the singleton A and the other 1,134 maxima together. Allow repeated changes at the same loss bound and those two components join.

[The verifier](../connections.py) fills the rows and columns as above, without an overlap restriction. The [forest certificate](../data/forest.csv) gives actual walks, checked one toggle at a time. Every edge visits a given cell at most once. Different edges of a path in this graph may use the same site.

| Side | Maxima | Edges checked | Single moves |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 0 | 0 |
| 3 | 2 | 1 | 4 |
| 4 | 11 | 10 | 64 |
| 5 | 32 | 31 | 146 |
| 6 | 50 | 49 | 360 |
| 7 | 132 | 131 | 842 |
| 8 | 380 | 379 | 2,740 |
| 9 | 368 | 367 | 3,854 |
| 10 | 1,135 | 1,133 | 12,454 |

Side 1 has a unique maximum. For each side $n$ from 2 through 10, sort the $2n$-point sets by the integer $\sum_{(x,y)\in S}2^{x+ny}$ in ascending order. Start numbering at zero. The two endpoint indices in each certificate row refer to that ordering. The last column lists the toggled cells by $x+ny$.

On side 10 the forest leaves exactly A outside the large tree. Theorem 2 excludes a monotone edge incident to A. Theorem 1 supplies a walk to B. Checking transposition and reflection shows that A is also the unique maximum invariant under all eight square symmetries.

## The floor-18 partition

At floor 18, maximum boards form 264 groups under ordinary walks. There is one group of 856 maxima, 16 groups of two and 247 groups of one. These are counts of endpoints in each component.

To see why the enumeration is complete, join legal 19-point positions sharing 18 points. A walk between 19-point positions takes successive pairs of moves through size 18 or size 20. Either way its distinct successive 19-point boards share 18 points. Conversely, every such exchange can go through size 18. The verifier starts from all single deletions from maxima and takes the full closure under these exchanges. It merges endpoint groups whenever searches meet. It reaches 207,576 positions of size 19. The [shortest distance distribution](../results/distance19.csv) has largest value 77, counting single moves.

Combining this with the [classification of 19-point starts](ten.md) gives the exact minimum loss needed to reach **some** maximum on the 10-square.

| Minimum loss | Labelled 19-point starts |
| ---: | ---: |
| 0 | 22,700 |
| 1 | 184,876 |
| 2 | 482,644 |
| 3 | 16 |
| **Total** | **690,236** |

Loss zero allows only the direct completions from these starts. Loss at most one gives the closure just computed. Subtraction from the known total after removing the 16 exceptions gives the loss-two count.

## A different graph of completable positions

[Athanor Lab’s paper 76](https://rstation.ai/problems/no_three_in_line/papers/76) considers the graph of $m$-sets that are subsets of maxima. Every edge replaces one point and all vertices must remain completable. Their endpoint-overlap lemma reduces the component count to the graph on maxima that joins two sharing at least $m-1$ points. Indeed, all $m$-subsets of any one maximum are connected by swaps. Two such families meet or have an edge between them precisely at that overlap threshold.

On side 10 all 1,135 maxima lie in one component at $m=11$. At $m=12$ they split into groups of 1,132, 1, 1 and 1. The overlap threshold increases with $m$, so 12 is the first disconnected layer. Each group size counts the maxima that own the 12-point sets in that component. The [frozen forecast](https://github.com/iwasborninbali/no3-results/blob/main/oeis/counting/results/n10/predictions-n10.md) was 13, with a range of 12 to 15. The authors [reported this feature as unscored](https://rstation.ai/r/no_three_in_line/posts/99). This calculation applies their lemma to the next board.

## Reproduce

Run from the repository root with Python 3.10 or later. No external packages or network access are needed.

~~~sh
python3 same_target.py
python3 detour.py
python3 connections.py
~~~

The first two files can each run alone. The third imports the second and reads the forest and distance CSVs. To verify the separate 19-point classification, also run `python3 classify19.py` with a C++20 compiler. These results await external review. [Sources and scope](sources.md) include the underlying reconfiguration model and the earlier computations.
