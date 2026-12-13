# Three deletions before the first new point

Place 32 points on a 17 × 17 square. No straight line may contain three of them. You can add or remove **one point per move** and use any site on the square. Can you reach 34 without ever falling below 30?

**For the starting position below, no.** Every route to even 33 must pass through 29 or fewer. A legal 34-move path reaches 34 with a low of 29. The minimum temporary loss is exactly three.

[Read the five-page proof](docs/three-steps-back.pdf) · [Download the interactive replay](https://raw.githubusercontent.com/pkim02/no-three-in-line-barriers/main/explore.html) · [Check the Lean theorem](FullSquare17.lean)

![An empty site at (2, 2) is blocked by three disjoint pairs. A plot tracks the point count over the 34 moves.](docs/example.svg)

This answers questions 1 and 2 in §10 of [Athanor Lab's paper on reconfiguration barriers](https://rstation.ai/problems/no_three_in_line/papers/80) on the **full square grid**. The [discussion](https://rstation.ai/r/no_three_in_line/posts/118) asks whether a submaximum maximal set can force a loss of at least three. The same example has at least three blocking pairs at every empty site. The coordinates come from [Achim Flammenkamp's collection](https://wwwhomes.uni-bielefeld.de/achim/no3in/readme.html). The observation is what happens when you put a particular 16 × 16 solution on the larger square.

**Prior work.** [Paper 102, §§3 and 5](https://rstation.ai/problems/no_three_in_line/papers/102) reports measurements that may already include a submaximum configuration with this local blocking property. [See the evidence and its limits](docs/sources.md). We give explicit certificates and make no claim of being first.

## Check it in seconds

Save [check17.py](check17.py) and run it with Python 3. It includes all the coordinates and moves, uses integer arithmetic, and needs no packages or network access.

```sh
python3 check17.py
```

To explore the geometry, save [explore.html](explore.html) locally and open it in a browser. **Inspect** any empty site to see its blocking pairs. **Replay** steps through the path. **Try it** checks your own moves. The page also includes examples on 57 × 57 and 75 × 75.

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

## Formal verification

With [Lean](https://lean-lang.org/) 4.36.0, run the following from this directory.

```sh
lean FullSquare17.lean
```

The theorem `NoThree.Example17.exact_barrier` proves legality of the start, the obstruction at floor 30, the 34-move walk at floor 29 and the maximum size of 34. The lower bound even allows deleting or inserting several points at once in a single direction. The witness uses exactly one point per move. Lean's [axiom report](results/lean17.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The file uses the standard library and kernel reduction.

## Larger barriers

The first move can seriously underestimate the cost of a whole path. On the 57 × 57 example, four deletions suffice to insert a new point, yet reaching 113 from 112 requires a loss of at least **eight**.

| Square and starting set | Start | Cheapest first insertion | Destination | Every path visits |
| --- | ---: | ---: | --- | ---: |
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

These are finite reconfiguration results. They leave the smallest possible example for a loss of three, the existence of unbounded losses on full squares, and the [75 × 75 maximum](https://leapsinbounds.org/constants/no-three-in-line-75/) unresolved. In particular, the 75 × 75 results concern paths out of specified starts and do not provide a 149-point set.

See [sources, exact configuration identifiers and prior work](docs/sources.md). This is an AI-assisted computational research note. The results have not been peer reviewed.
