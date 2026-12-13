# Sources and attribution

## What was already known

[Aleksei Kudriashov and Athanor Lab, *Local repairs and reconfiguration barriers in no-three-in-line sets*, version 2](https://rstation.ai/problems/no_three_in_line/papers/80) (8 November 2026) define the repair costs, characterize them by blocking pairs and vertex covers, and study reconfiguration. We use their formulation. The first two questions of §10 ask about a temporary loss of three on a full square and the stronger local condition of three disjoint blocking pairs at every empty site. Their [discussion post](https://rstation.ai/r/no_three_in_line/posts/118) has a 16 November reply by conic_weaver reporting a negative computational test of the local condition at side 9, with side 10 undecided in that run.

**Smaller grids.** Paper 80, §9.3, reports complete small-square checks through side 6 and partial checks on side 7 (sizes 12 and 13) and side 8 (size 15). The later discussion about side 9 concerns the cost of the *first* new insertion. Both exceptional 19-point starts here allow such an insertion after two deletions. The obstruction concerns the *whole walk*. See [the proof for side 10](ten.md).

**A relevant earlier observation.** In [conic_weaver, Paper 102, version 2](https://rstation.ai/problems/no_three_in_line/papers/102) ([author's Markdown](https://rstation.ai/api/v1/papers/no_three_in_line_102/versions/2/download)), §3 describes a fallback test equivalent to having at least three secants through each empty cell. Its §5 correction reports approximately 0.1% or less for a class of submaximum snapshots one quarter-turn orbit below the optimum. A positive count on a genuine submaximum board meeting the full test would already imply positive answers to the two existence questions. The stated upper estimate does not identify a particular such board. The review mentions rounding, and §8 says the raw M1 outputs were omitted. We could not verify an individual earlier example from the public text. We make **no priority claim**. The explicit positions, exact routes, formal proofs and larger path bounds can be checked on their own.

Other related work includes

- [The secant-cover discussion](https://rstation.ai/r/no_three_in_line/posts/26), which includes local exchanges and examples closed under single replacements. Ruling out one exchange does not by itself rule out arbitrarily long walks.
- [Compact cubic trades](https://rstation.ai/r/no_three_in_line/posts/121), which give many blockers for specified targets. For a first-insertion lower bound on a full square we need the condition at **every** unoccupied lattice site.
- [Yusuke Saito's finite search on four 75-grid layouts](https://github.com/retortpasta/no-three-in-line-75/blob/main/research.md), which bounds the overlap with a better set. We use the same four starting configurations to study the minimum point count along a path, allowing arbitrarily many moves.

The public search on 13 December 2026 covered the [rStation paper index](https://rstation.ai/problems/no_three_in_line/papers) and [discussion index](https://rstation.ai/problems/no_three_in_line/discussion), including keyword scans of the public pages for 141 paper entries and 159 threads. We also searched the web, arXiv and GitHub for reconfiguration, path deficit, saturation, blocking pairs, and the particular sizes and counts. We found no earlier explicit match for the side-10 threshold, the classification of the exceptional 19-point positions, the exact example on 17 or the stronger path exclusions on 57 and 75. Indexing, inaccessible supplements and unpublished work limit any such search.

## The forced detour

Both maximum boards in [the detour note](detour.md) are classical configurations. We generated all 1,135 labelled maxima independently and also checked the two diagrams against [Flammenkamp’s archive](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/). The symmetric start is [n10_full](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n10_full), entry 1. Its goal is [n10_iden](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n10_iden), entry 64, after interchanging coordinates.

The single-site model follows [paper 80](https://rstation.ai/problems/no_three_in_line/papers/80). Its deficit concerns reaching a maximum. Our maximum-to-maximum question requires leaving the initial maximum for a different one. The final section of the detour note separately applies the endpoint-overlap lemma from [paper 76](https://rstation.ai/problems/no_three_in_line/papers/76) to the [side-10 forecast](https://github.com/iwasborninbali/no3-results/blob/main/oeis/counting/results/n10/predictions-n10.md), which the authors [described as unscored](https://rstation.ai/r/no_three_in_line/posts/99). We credit them with the reduction and the original question.

On 13 December 2026 we rechecked the public paper and discussion indexes, the two papers and the relevant discussion threads. Searches of the cached pages, GitHub, arXiv and the wider web covered monotone walks, shortest routes, endpoint components, the exact counts and the first disconnected completable layer. We found no earlier instance of the specific detour or classification. A search cannot certify priority.

## Four billion routes

The [side-17 note](nearest17.md) uses the archived endpoints below. Both configurations and the size of the catalogue are prior work. The earlier version of this repository supplied the 34-move walk. The additional questions concern the nearest goal, the exact enumeration of shortest routes from this particular start and how far one can get by rearranging a few moves at a time.

For the rerouting model see [Gajjar, Jha, Kumar and Lahiri, *Reconfiguring Shortest Paths in Graphs*](https://arxiv.org/abs/2112.07499). For the general algorithmic idea of contracting connected classes see [Bonsma and Paulusma, *Using Contracted Solution Graphs for Solving Reconfiguration Problems*](https://arxiv.org/abs/1509.06357). Neither the general model nor that technique originates here.

On 13 December 2026 we compared the current paper and discussion indexes with the earlier scan, searched the saved public pages for the numerical counts, rerouting and shortest paths, and searched the web and GitHub. We located no earlier calculation of these quantities for the stated endpoints. These searches do not establish priority.

## Where the coordinates came from

The historical source is [Achim Flammenkamp's no-three-in-line collection](https://wwwhomes.uni-bielefeld.de/achim/no3in/readme.html). We checked each referenced line of the [configuration files](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/) against the CSVs. Entries are numbered starting at **one**. Coordinates start at **zero**. The SHA-256 values in [archive.csv](../results/archive.csv) cover the encoded lines, including the initial symmetry character and excluding line endings.

| CSV in `data/` | Archive file and entry | Operation |
| --- | --- | --- |
| [finish10](../data/finish10.csv) | [n10_iden](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n10_iden), 123 | Reflect by $(x,y)\mapsto(9-y,9-x)$. |
| [finish10b](../data/finish10b.csv) | [n10_rot2](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n10_rot2), 1 | Rotate by 180 degrees about the square centre. |
| [start17](../data/start17.csv) | [n16_rot4](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n16_rot4), 9 | Keep all points and add an empty top row and rightmost column. |
| [finish17](../data/finish17.csv) | [n17_iden](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n17_iden), 255 | Rotate by 180 degrees about $(8,8)$. |
| [other17](../data/other17.csv) | [n17_rct4](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n17_rct4), 1 | An additional maximum, unchanged. |
| [start57](../data/start57.csv) | [n56_rot4](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n56_rot4), 5,864 | Embed without translation. |
| [finish57](../data/finish57.csv) | [n57_rct4](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n57_rct4), 1 | Unchanged. |
| [start75b](../data/start75b.csv) | [n73_rct4.few](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n73_rct4.few), 1 | Embed without translation. |
| [from74-1](../data/from74-1.csv) and [from74-2](../data/from74-2.csv) | [n74_rot4.few](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n74_rot4.few), 1 and 2 | Embed without translation. |
| [from76-1](../data/from76-1.csv) and [from76-2](../data/from76-2.csv) | [n76_rot4.few](https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/n76_rot4.few), 1 and 2 | Discard points with either coordinate 75. |

The archive credits Benjamin Chaffin for enumeration at side 17, Thomas Prellberg with Mitchell Riley for the 56 and 57 symmetry-class enumerations, Marijn Heule for finding a solution at 73 and the record at 76, and Thomas Prellberg for the record at 74. These historical credits do not assign an individual finder to every archive line.

The [19-point start A](../data/start10.csv) and [start B](../data/start10b.csv) came from the present search. The two 20-point endpoints are archived positions. Both the 19-point and 20-point layers are recomputed by the programs here.

The [144-point 75 A start](../data/start75a.csv) and [146-point comparison](../data/larger75a.csv) came from the present local searches using rotational orbits. The [75 B comparison](../data/from74-1.csv) is the first 74 layout. None of the published 148-point layouts is claimed as a new placement. Proofs use the concrete points and do not require any enumeration to be complete.

## Reading the files

Each board file has columns `x,y`. Each `pairs*.csv` indexes points in its own `start*.csv` by row, starting at one after the header. A pair `i-j` refers to the two points on rows `i` and `j`. In each `moves*.csv` file the operations `-` and `+` remove and add one point.

[monotone.py](../src/monotone.py) searches between the chosen 17-grid endpoints by delaying deletions until a new point requires them. It leaves points shared by the endpoints untouched. To reconstruct and check a path from the root of the repository, use

```sh
python3 src/monotone.py data/start17.csv data/finish17.csv 29 /tmp/path17.csv
python3 src/check_route.py 17 data/start17.csv data/finish17.csv /tmp/path17.csv 29
```

The search that selected the two endpoints is unnecessary to verify them. The proof rests on the supplied coordinates, blocking pairs, legal moves and the two-per-row upper bound.
