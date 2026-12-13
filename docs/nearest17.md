# Four billion routes and two boards at a time

Start at [these 32 points](../data/start17.csv) on the full 17 × 17 square. You may use any site. Add or remove one point at a time and keep every line free of triples. A maximum has 34 points.

**There is exactly one nearest maximum.** Reaching [that board](../data/finish17.csv) takes 34 moves. Every other maximum takes longer. With at least 29 points required throughout, exactly **4,431,029,760** routes attain this distance. At each of moves 12, 14 and 16 there are just **two** possible boards. All counts refer to labelled boards with the start and its orientation fixed.

[Save the interactive replay](https://raw.githubusercontent.com/pkim02/no-three-in-line-barriers/main/routes17.html) and open it in a browser. Choose A or B next to a step to see a route through that board. The page counts the routes between the two displayed endpoints locally, using integer arithmetic.

## Why the endpoint matters

Call the start $S$. If a maximum $U$ shares $h$ sites with $S$, any route to it must make at least

$$
|S\mathbin{\triangle}U|=(32-h)+(34-h)=66-2h
$$

moves. The [walk in the original proof](../data/moves17.csv) reaches $T$ with $h=16$ in 34 moves. To rule out both a shorter route and a different goal at the same distance we must check **all** maxima with $h\ge16$. Only $T$ occurs. This exclusion does not require a floor.

The first-insertion proof in [Three steps back](three-steps-back.pdf) shows that every route to 33 or more must drop to at most 29. The supplied walk attains both the best floor and the shortest possible length. The [Lean theorem](../FullSquare17.lean) checks the first-insertion argument, existence of the walk and maximum size. The endpoint and counting results below use separate finite calculations.

### A search without a catalogue

A 34-point board must have two points in each row and each column. [nearest17.cpp](../src/nearest17.cpp) partitions the possible boards by the first 16 elements of $S\cap U$ in file order. It tests all $\binom{32}{16}=601{,}080{,}390$ choices. It discards skipped elements of $S$ before the sixteenth choice. Every later element of $S$ stays eligible. This last rule is essential to include overlaps above 16.

The open sites exclude chosen points, previously skipped sites and all lines through two chosen points. After taking $p$, the solver removes every line joining $p$ to an earlier choice. The program computes collinearity by an integer determinant. To speed up unions of lines through the prefix it stores the answer for every subset of each of four groups of eight sites.

For a row or column with $t$ selected and $k$ open, stop if $t+k<2$. Otherwise pick an unfinished row or column minimizing $t+k$. A completion needs $2-t$ of its open sites. In a fixed order, the first used site therefore has rank at most

$$
k-(2-t)+1=k+t-1.
$$

Branch on its rank, excluding all earlier open sites. This partitions all completions without duplication. A legal set of 34 selected sites is a solution. The program also rechecks every solution by testing all its triples directly.

The search visited 2,446,131,965 nodes from the 16-site prefixes onward. It found one solution and its overlap was 16. The [run record](../results/nearest17.txt) gives the selected sites as $x+17y$, followed by the node count at each size.

### A separate catalogue comparison

[Achim Flammenkamp's table](https://wwwhomes.uni-bielefeld.de/~achim/no3in/table.html) lists 7,094 symmetry classes and 55,576 labelled boards at side 17. [catalog17.py](../catalog17.py) decodes the four source files, checks each representative by primitive directions, takes all rotations and reflections and removes duplicates. The only board with overlap 16 is entry 255 of n17_iden after a half turn. In the catalogue every other board has overlap at most 14. The stronger bound of 14 in this sentence uses the catalogue. The independent search above suffices for uniqueness.

## Counting without listing all the routes

Each shortest route must change each site of $S\mathbin{\triangle}T$ exactly once. Shared points stay in place, and no site outside the union can occur. At each of 34 steps the only possible operations are to remove a remaining old point or insert a still missing goal point. Reject any insertion completing a triple and any removal going below the floor.

For each board $b$, let $P(b)$ count the prefixes from $S$ and $Q(b)$ the suffixes to $T$. Start with $P(S)=Q(T)=1$ and sum over predecessors and successors, respectively. A board occurs on a complete route precisely when both counts are positive. It occurs only at step $|S\mathbin{\triangle}b|$. Every prefix combines with every suffix, so the number of routes through $b$ is $P(b)Q(b)$. On each layer those products must sum to the total. [paths17.py](../paths17.py) verifies this identity in both nonempty cases.

| Minimum kept | Routes of length 34 | Boards on those routes |
| ---: | ---: | ---: |
| 30 | 0 | 0 |
| 29 | 4,431,029,760 | 1,192 |
| 28 | 92,405,850,743,443,296 | 47,267 |

With a minimum of 29, every shortest route is at 29 on moves 3, 5, 7, 9, 11, 13, 15 and 17. The total number of visits to 29 ranges from 8 to 14.

At each of the three steps below, A still contains $(10,12)$ and B has replaced it with $(16,12)$. Because each site changes once, a route can switch from A to B only. The labels identify different boards at different steps.

| Step | Board | Prefixes | Suffixes | Routes through it |
| ---: | :---: | ---: | ---: | ---: |
| 12 | A | 36 | 61,169,536 | 2,202,103,296 |
| 12 | B | 144 | 15,478,656 | 2,228,926,464 |
| 14 | A | 36 | 45,690,880 | 1,644,871,680 |
| 14 | B | 180 | 15,478,656 | 2,786,158,080 |
| 16 | A | 36 | 30,212,224 | 1,087,640,064 |
| 16 | B | 216 | 15,478,656 | 3,343,389,696 |

Reading those labels in order gives AAA on 1,087,640,064 routes, AAB and ABB on 557,231,616 routes each, and BBB on 2,228,926,464 routes. Each pair of boards in a layer differs at four sites. The hexadecimal masks in the [output](../results/paths17.txt) number the 50 sites of the union by increasing $x+17y$, starting with bit zero.

## Rearranging the routes

Stay with the minimum of 29. An edit reorders at most $w$ consecutive moves in a shortest route, keeping it legal and preserving the minimum. Two routes are in the same class if one can be converted into the other by a chain of such edits.

| Longest block that may change | Classes | Smallest class | Largest class |
| ---: | ---: | ---: | ---: |
| 2 | 2,370 | 5,760 | 51,228,672 |
| 3 | 1,515 | 5,760 | 105,535,488 |
| 4 | 1 | 4,431,029,760 | 4,431,029,760 |

So **four moves suffice and three do not**. In the usual formulation of [shortest path reconfiguration](https://arxiv.org/abs/2112.07499), a block of $w$ moves can change at most $w-1$ consecutive intermediate vertices. The graph here has all legal boards above or at the floor as vertices. The problem of rerouting shortest paths and the idea of [contracting connected classes](https://arxiv.org/abs/1509.06357) predate this example.

### How the class calculation works

Restrict to the boards on complete shortest routes. At a board $b$ compute the classes of prefixes from $S$ to $b$. For each ancestor $a$ at distance less than $w$, remember the map from classes at $a$ to classes at $b$ obtained by appending a segment from $a$ to $b$. Any such choice gives the same class because the entire segment fits inside one edit. Edits before $a$ also remain valid after appending the same segment.

For the induction step, copy the classes from each predecessor $p$ as separate elements labelled by the last edge $p\to b$. Their sizes count disjoint sets of prefixes. For every ancestor $a$ at distance at most $w$, merge the images of each class at $a$ through all applicable predecessors. The maps already computed at the predecessors give these images. Retain the resulting maps for the next step and discard ancestors whose distance has reached $w$.

An edit leaving the last edge unchanged is covered by the induction hypothesis. Any other edit must reach the last move and start at some such $a$. Conversely, every merge represents an allowable change of the segment after a common prefix, possibly preceded by edits within its class. Taking the transitive closure therefore gives exactly the desired components. The program adds the class sizes on merging. It recomputes the full distribution starting at the other endpoint and checks equality.

### One extra point of room

With a minimum of 29, adjacent swaps alone fail. **Allowing intermediate routes to dip to 28 suffices to connect all the original routes by adjacent swaps.** For this check restrict the four-move edits above to those whose starting and ending boards share at least 28 points. There is still just one class. The induction remains valid because every subsegment of a direct path retains every point shared by the two ends of the whole segment.

Within each such segment, move all removals left by swapping an insertion followed by a removal. The new intermediate board is a subset of a legal board and contains every point common to the two ends. Hence it remains legal and has at least 28 points. The removals can now be freely reordered, as can the insertions. This connects any two realizations of that segment by adjacent swaps. We make no claim that all the additional routes at floor 28 are connected.

## Reproduction

From the repository root use Python 3.10 or later and a C++20 compiler. The example flag checks a single prefix shared by the two given endpoints. Run the command without that flag for the full exclusion.

~~~sh
python3 -I -S paths17.py
c++ -std=c++20 -O3 src/nearest17.cpp -o nearest17
./nearest17 data/start17.csv --example
./nearest17 data/start17.csv
~~~

For the optional catalogue comparison, download [n17_dia1](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n17_dia1), [n17_iden](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n17_iden), [n17_rct4](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n17_rct4) and [n17_rot2](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n17_rot2) from Flammenkamp's archive into a directory called catalogue. The checker verifies the source file hashes before decoding.

~~~sh
python3 -I -S catalog17.py catalogue
~~~

See the [prior work and scope](sources.md) and the [catalogue output](../results/catalog17.txt). The claims are for one specified start. The calculations and arguments await external review.
