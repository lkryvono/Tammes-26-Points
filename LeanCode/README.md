# LeanCode

The Lean proof consists of three libraries. `Tammes` holds the parts that do not depend on the
number of points: 266 modules with 54,296 lines. `N26` is the proof for 26 points: 26 modules with
1,367 lines, which are described below, and 7,660 data modules of the certificates. `N27` is the
proof for 27 points: 29 modules with 1,156 lines and 1,541 data modules. It is part of this
repository because the proof for 26 points uses its result: no 27 points have such large distances.
The data modules are stored in [Certificates](../Certificates), and [unpack.py](../unpack.py) writes
them into the folders `N26` and `N27`. This folder is the source directory of the three libraries:
the module `N26.Main` is the file [N26/Main.lean](N26/Main.lean). The proof ends in
[Showcase26_WithProofs.lean](../Showcase26_WithProofs.lean), which derives the theorem
`Tammes26.tammes_26_points` from `N26.tammes26`.

## The proof for 26 points

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem in terms of inner products (`N26.Tammes26`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `Base` | The cutoff `N26.c0`, the triangulation `N26.faces` of the convex hull of the best configuration and its edges. |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the 46 contacts of the core near the decimal table, and two free points with rational coordinates (`N26.exists_X`). (Section 14) |
| `None` | There are no twenty-seven points at this distance (`N26.none27`), from the theorem `N27.tammes27`. (Section 5) |
| `More`, `Three`, `Degrees` | The degrees of the vertices of the hull: no degree is larger than 8 (`N26.lt_high`), none is smaller than 4 (`N26.four_le`), and at most one vertex has degree 8 (`N26.one_eight`, `N26.degrees`). (Section 5) |
| `Clique` | Every cycle of three edges is a triangle of the hull (`N26.clique`). (Section 5) |
| `StarPrices` | The three prices of the stars for each of the 58 classes of degrees that are searched (`N26.Star.C00.s1`, `N26.Star.C00.s2`, `N26.Star.C00.s3` and so on), and the result that the other 40 classes do not occur (`N26.none`). (Section 6) |
| `Cuts`, `Cuts8` | The two arguments that end the search early never apply to a part of a triangulation that belongs to a configuration at this distance (`N26.nocuts`, and `N26.nocuts8` if there is a vertex of degree 8). (Section 7) |
| `Maps`, `Left`, `Left8` | Two lists of triangulations that contain everything the searches leave: 228,017 with degrees 4 to 7 (`N26.left` without the first one, which is the hull of the best configuration), and 29,067 with a vertex of degree 8 (`N26.left8`). (Sections 6 and 9) |
| `Search` | The search over all triangulations is put together from its two parts (`N26.both_searches`): the hull of a configuration at this distance is one of the triangulations of the lists, up to reflection. The parts are proved in data modules, `N26.search` for the degrees 4 to 7 and `N26.search8` for a vertex of degree 8. (Sections 6 and 9) |
| `CBase` | Definitions for the certificates of single triangulations. The certificates themselves are data modules: no triangulation of the first list except the first one belongs to a configuration at this distance (`N26.out`); 225,360 are excluded by one certificate each, 2,656 by trees of boxes. None of the second list does (`N26.outE`). (Sections 8, 9 and 10) |
| `Ends`, `Near` | A configuration with the first triangulation has a core that lies in the neighbourhood of the core of the best configuration (`N26.near`). (Section 11) |
| `Hole`, `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other core (`N26.local_unique`). `Hole` contains the six diagonals of the two hexagons around the free points. (Sections 12 and 13) |
| `Main`, `Last`, `Final`, `Proof` | The assembly of the proof (`N26.tammes26`). |

The points have the numbers 0 to 25, as in the statement. *At this distance* means: with pairwise
inner products at most `N26.c0`, a rational number slightly above the largest inner product of the
best configuration; every configuration at least as good as the best one has this property. A
*class* is the list of the numbers of vertices of degree 4, 5, 6 and 7. The sections are those of
[analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

## The proof for 27 points

The library `N27` ends with the theorem `N27.tammes27` in [N27/Proof.lean](N27/Proof.lean): it
determines the best configuration of 27 points, whose least distance is smaller than that of 26
points. The proof has the same plan and uses modules with the same names. It is simpler in some
places: the search needs only one price for every vertex, and neither of the two arguments that end
the search early. The modules are the same as in the repository for 27 points.

## The library Tammes

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `LeastDistance`, `Lib` | 3 | Configurations with inner products at most $c$ (`Tammes.Sep`) and congruent configurations; the translation between inner products and angular distances. `Lib` lists the modules of Mathlib that the library imports. |
| Convex hull | `Geo…` | 11 | The convex hull of a configuration that admits no further point: its faces, cut into triangles, form a triangulation of the sphere (`Tammes.IsHull`, `Tammes.exists_hull`). The half angles of a spherical triangle and the sums of the angles at a vertex. |
| One triangle | `Face…` (without `FaceCol…`, `FaceStar…`) | 12 | The angle functions of one side of a spherical triangle, bounds of their second derivatives, and tables of bounds on a grid. A table that passes the checks bounds the functions for all triangles that occur (`Tammes.FaceK.Tab.cov`). |
| Basic inequality | `MainHull`, `MainGrid`, `MainRow`, `MainCol`, `FaceCol…` | 6 | The sum over all triangles of a hull with weights at the vertices and multipliers at the edges (`Tammes.Metric.basic`), and bounds for one triangle from the tables (`Tammes.Grid.Cov.grid`, `Tammes.sum_colours`). |
| Degrees | `Deg…`, `GeoClique…`, `NoneUp` | 19 | Conditions on weights which show that there is no configuration with one more point, that the degrees of the vertices are bounded (`Tammes.mark_hub`, `Tammes.no_pair`), and that every cycle of three edges is a triangle of the hull (`Tammes.IsHull.cliqueP`). `NoneUp`: no $N$ points have a larger least distance than the best configuration of $N$ points (`Tammes.none_of_unique`). |
| Prices of the stars | `Star…` | 16 | The star of a vertex consists of the triangles at this vertex. Lower bounds for the cost of one star, of the stars of two neighbours and of a star with the stars of all neighbours, in terms of the degrees; from them a price for every vertex, and the theorems that the prices exclude a class of degrees or bound its search (`Tammes.Star.slack`, `Tammes.Star.none`, `Tammes.Star.none_sing`). `StarHub` treats a vertex of degree 8 (`Tammes.Star.hub_words`). |
| Search over triangulations | `Gen…`, `Wide…`, `FaceStar…` | 83 | Definitions and theorems for the search over all triangulations with given numbers of vertices of each degree: states with holes, the tables of prices, the lists of triangulations. |
| Early ends of the search | `Cut…` | 3 | The two arguments for a part of a triangulation: the packing of stars, pairs and stars with a second ring (`Tammes.Cut.pack`), and the inequality for the angles with one bound for all unknown triangles (`Tammes.Cut.angle`). |
| Search with four accounts | `Big…` | 32 | The checker that replays the stored search, with three systems of prices and with early ends, and its soundness theorem (`Tammes.Big.W.unit_shut`, `Tammes.Big.W.found_all`). |
| Certificates for one triangulation | `Cert…`, `Code…`, `MainRun`, `MainTree`, `MainEnds`, `MainBlk…` | 38 | A certificate consists of integer weights and shows that a triangulation, or a box of edge lengths of a triangulation, does not occur (`Tammes.SOut.of_cert`, `Tammes.CertK.oneB_sound`, `Tammes.CertK.Blk.one_sound`). Chains and trees of boxes lead to a contradiction or to a neighbourhood of the best configuration (`Tammes.CertK.run_sound`, `Tammes.CertK.split_sound`, `Tammes.CertK.near_of_into`). |
| Local uniqueness | `Loc…` | 35 | Weighted angle sums at the vertices along a path between two configurations: in a neighbourhood of the best configuration there is no other one (`Tammes.Loc.K.Inst.unique`), and in a larger box the edge lengths are improved step by step (`Tammes.Loc.K.Frame.goes_fast`). |
| Existence | `Ref…` | 4 | The best configuration as an exact zero of a system of equations near its decimal approximation (`Tammes.RefK.Data.exists_ref`). |
| Assembly | `Main`, `MainCase`, `MainCases`, `MainDeg` | 4 | Optimality and uniqueness from the parts of the proof (`Tammes.Open.congruent`, `Tammes.OpenCase.end`). |

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The files that define checkers import only the core of Lean, and most of
them have names that end with `K` or `Kernel`. The commands `packed`, `packedB`, `star_table4`,
`blk_steps` and similar ones write number literals and definitions, which the kernel checks like
every other term. No file uses `native_decide` or an additional axiom, and `sorry` occurs only in
[Showcase26.lean](../Showcase26.lean), which states the theorem without its proof.

## Names in the comments

Triangles of the hull are called tiles, triangulations are also called maps, and the best
configuration is called the reference. Some comments name programs and files in `work/…` and
`cert/…`, or a worker with a letter. They tell how a module was written. These programs and files
are not part of the repository, and nothing in the verification depends on them: the kernel checks
everything that the modules state.
