# No three in line · The smallest square that forces a loss of three

You have 19 points on a 10 × 10 grid. No three may lie on a straight line. Add or remove one point per move, keeping every position legal. **Can you reach 20 without ever dropping below 17?**

For exactly **16 of the 690,236** legal 19-point positions, the answer is **no**. They are the rotations and reflections of the two patterns below. A loss of three is necessary and sufficient in each case. On **every smaller square**, a temporary loss of two always suffices to reach a maximum from any legal start.

[Read the illustrated proof](docs/smallest-square.pdf) · [View the proof in Markdown](docs/ten.md) · [Download the interactive replay](https://raw.githubusercontent.com/pkim02/no-three-in-line-barriers/main/explore.html) · [Check the Lean theorem](FullSquare10.lean) · [A puzzle about two maximum boards](#the-forced-detour) · [Four billion routes](#four-billion-routes)

![The two 19-point starts, each with the only three extra sites that can be used while keeping at least 17 points.](docs/ten.svg)

In A, remove $(7,0)$ and $(8,0)$ and add $(7,3)$. That lets you place a new point. Yet even after arbitrarily many moves at floor 17, the original start is the only reachable 19-point position. There are just 362 reachable positions in all. Lower the floor to 16 and a 17-move path reaches 20. From B the corresponding counts are 412 positions and 15 moves. Both routes are shortest among paths to **any** maximum.

## How to check it

Save [check10.py](check10.py) and run it with Python 3.10 or later. It contains all the data for A and uses no external packages. The first command checks the 362 positions and the successful walk. The second also enumerates all 1,135 possible maximum endpoints.

```sh
python3 check10.py
python3 check10.py --shortest
```

For the interactive proof, save [explore.html](explore.html) locally and open it in a browser. Inspect blocking lines, replay both paths, or try your own moves. The page also includes the examples on 17, 57 and 75.

[FullSquare10.lean](FullSquare10.lean) proves the exact path deficit and first-insertion cost for A with Lean 4.36.0. The [smaller-square exclusion and the 19-point classification](docs/ten.md) are separate computational proofs. Two enumerations agree on the candidate lists, and an independent checker replays every move. The last two commands below compile C++20 programs with GCC or Clang. Allow several minutes for side 9.

```sh
lean FullSquare10.lean
python3 minimality.py
python3 classify19.py
```

## The forced detour

What if you start with **20** and want to reach a **different** optimum? Exactly one of the 1,135 maximum boards on the 10-square forces you to change a site more than once on every escape that keeps at least 17 points. It is the unique maximum unchanged by every rotation and reflection of the square.

[Read the four-page proof](docs/detour.pdf) · [See the argument and data](docs/detour.md) · [Save the interactive replay](https://raw.githubusercontent.com/pkim02/no-three-in-line-barriers/main/detour.html)

Fix the start and goal on page 1. Here is what changes when the minimum number of points you must keep drops by one.

| Minimum kept | Fewest moves | Shortest routes | Sites changed twice on each shortest route |
| ---: | ---: | ---: | ---: |
| 17 | 26 | 36 | 3 |
| 16 | 20 | 1,612,512 | 0 |

At floor 17, **moves 4 through 23 agree across all 36 shortest routes**. You have to remove and replace $(7,8)$ and temporarily use $(9,6)$ and $(7,2)$. Only the order of the first three removals and the order of the last three additions vary. The browser computes the route counts from the two endpoints. You can replay any shortest route by number.

The first check below is a quick standalone test of the fixed pair. The second tests every possible destination. The third checks connectivity for all maxima on sides 2 through 10, including the [full partition at floor 18](docs/detour.md#the-floor-18-partition). It also computes the [completable-set graph](docs/detour.md#a-different-graph-of-completable-positions) from Athanor Lab’s paper 76 for side 10.

~~~sh
python3 same_target.py
python3 detour.py
python3 connections.py
~~~

## When even the first insertion costs three

Place 32 points on a 17 × 17 square. No straight line may contain three of them. You can add or remove **one point per move** and use any site on the square. Can you reach 34 without ever falling below 30?

**For the starting position below, no.** Every route to even 33 must pass through 29 or fewer. A legal 34-move path reaches 34 with a low of 29. The minimum temporary loss is exactly three.

[Read the five-page proof](docs/three-steps-back.pdf) · [Check the Lean theorem](FullSquare17.lean)

![An empty site at (2, 2) is blocked by three disjoint pairs. A plot tracks the point count over the 34 moves.](docs/example.svg)

This answers questions 1 and 2 in §10 of [Athanor Lab's paper on reconfiguration barriers](https://rstation.ai/problems/no_three_in_line/papers/80) on the **full square grid**. The [discussion](https://rstation.ai/r/no_three_in_line/posts/118) asks whether a submaximum maximal set can force a loss of at least three. The same example has at least three blocking pairs at every empty site. The coordinates come from [Achim Flammenkamp's collection](https://wwwhomes.uni-bielefeld.de/achim/no3in/readme.html). The observation is what happens when you put a particular 16 × 16 solution on the larger square.

**Prior work.** [Paper 102, §§3 and 5](https://rstation.ai/problems/no_three_in_line/papers/102) reports measurements that may already include a submaximum configuration with this local blocking property. [See the evidence and its limits](docs/sources.md). We give explicit certificates and make no claim of being first.

The self-contained [Python check for side 17](check17.py) takes only a few seconds.

```sh
python3 check17.py
```

## Why every detour fails at 30

Let $S$ be the [32 starting points](data/start17.csv), with coordinates numbered from zero. A line through two of them blocks every other lattice site on that line. At the site $(2,2)$ the blocking pairs are

- $(1,2)$ and $(4,2)$
- $(2,11)$ and $(2,14)$
- $(5,3)$ and $(11,5)$

The pairs have six different endpoints. In general, if two pairs through an empty site shared a point, three points of $S$ would lie on the same line. The [complete table](data/pairs17.csv) has the following distribution.

| Blocking pairs through a site | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Empty sites | 31 | 64 | 90 | 44 | 20 | 8 |

Consider the **first** insertion of a point outside $S$, however long the preceding walk. Just before it, the board is still a subset of $S$. At least one endpoint of each pair through the new point must be missing. So the board has size at most $32-3=29$.

Conversely, the [34 moves](data/moves17.csv) reach [this 34-point board](data/finish17.csv) without going below 29. Two points in each of 17 rows is the upper bound. The endpoints share 16 points, so at least 16 removals and 18 additions are necessary **between these two endpoints**. The path attains both the required floor and that move count.

## Four billion routes

The endpoint above is the **unique nearest maximum**. An exhaustive search without a catalogue found exactly one maximum sharing at least 16 points with the start. A separate comparison with [Flammenkamp's 55,576 labelled boards](https://wwwhomes.uni-bielefeld.de/~achim/no3in/table.html) agrees. Therefore 34 moves is the shortest distance to **any** maximum.

Keeping at least 29 points, there are **4,431,029,760** shortest routes. At each of steps 12, 14 and 16 they pass through just **two possible boards**. Letting the minimum drop to 28 gives 92,405,850,743,443,296 routes of the same length.

[Read the proof and counts](docs/nearest17.md) · [Save the interactive replay](https://raw.githubusercontent.com/pkim02/no-three-in-line-barriers/main/routes17.html) · [Check the counts](paths17.py)

How much can you change a route by rearranging a few moves at a time? Each edit has to leave a legal 34-move route keeping at least 29 points.

| Maximum number of consecutive moves you can reorder | Groups of mutually reachable routes |
| ---: | ---: |
| 2 | 2,370 |
| 3 | 1,515 |
| 4 | 1 |

Reordering four consecutive moves connects them all. Swapping neighbors also works if the intermediate routes may dip to 28. The first command below checks the counts and the groups from both ends. The last command runs the full search for the nearest maximum.

~~~sh
python3 -I -S paths17.py
c++ -std=c++20 -O3 src/nearest17.cpp -o nearest17
./nearest17 data/start17.csv
~~~

## Formal verification on side 17

With [Lean](https://lean-lang.org/) 4.36.0, run the following from this directory.

```sh
lean FullSquare17.lean
```

The theorem `NoThree.Example17.exact_barrier` proves legality of the start, the obstruction at floor 30, the 34-move walk at floor 29 and the maximum size of 34. The lower bound even allows deleting or inserting several points at once in a single direction. The witness uses exactly one point per move. Lean's [axiom report](results/lean17.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The file uses the standard library and kernel reduction.

## Larger barriers

The first move can seriously underestimate the cost of a whole path. On the 57 × 57 example, four deletions suffice to insert a new point, yet reaching 113 from 112 requires a loss of at least **eight**.

| Square and starting set | Start | Cheapest first insertion | Destination | Every path visits |
| --- | ---: | ---: | --- | ---: |
| [10 A](data/start10.csv) and [10 B](data/start10b.csv) | 19 | 2 | 20 | ≤ 16 |
| [17](data/start17.csv) | 32 | 3 | 33 or 34 | ≤ 29 |
| [57](data/start57.csv) | 112 | 4 | 113 or 114 | ≤ 104 |
| [75 A](data/start75a.csv) | 144 | 3 | 145 or more | ≤ 137 |
| [75 B](data/start75b.csv) | 146 | 2 | 147 or more | ≤ 139 |
| [75, four specified layouts](docs/sources.md) | 148 | 2 or 3 | Any different set of size ≥ 148 | ≤ 141 |

The last four rows give lower bounds on losses. They rely on two C++ enumerations of a graph of sets of newly added sites. Both programs produced the same sets, compared byte for byte after sorting. See the [argument and implementation notes](docs/method.md) and the [component counts and hashes](results/components.csv).

```sh
python3 check_data.py                 # Check coordinates, blocking pairs, route and replay data
python3 reproduce.py --case small     # Test both programs against exhaustive tiny grids
python3 reproduce.py --case start57   # Replay the 57 × 57 bound
python3 reproduce.py                  # Recompute and compare all seven components
```

The replay uses Python 3.9+, a C++17 compiler (GCC or Clang), and POSIX `sort`. It runs sequentially and may take several minutes. The 17 × 17 proof is independent of these programs.

## Scope and credit

These are finite reconfiguration results. They leave the existence of unbounded losses on full squares and the [75 × 75 maximum](https://leapsinbounds.org/constants/no-three-in-line-75/) unresolved. In particular, the 75 × 75 results concern paths out of specified starts and do not provide a 149-point set.

See [sources, exact configuration identifiers and prior work](docs/sources.md). This is an AI-assisted computational research note. The results have not been peer reviewed.
