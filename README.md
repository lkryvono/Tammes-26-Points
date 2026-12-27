# The Tammes problem for 26 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for $N=26$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 24 of the 26 points have the same places in all best configurations, up to orthogonal
transformations and relabelling of the points, and that the other two points can be moved in small
regions without changing the least distance. It also says where the points lie: the coordinates of
one best configuration are given up to $10^{-11}$, the least distance is the angle
$41.0376616067\ldots^\circ$, and the 46 pairs of points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 26 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 26 equal caps that do not overlap: their angular
diameter is then $41.0376616067\ldots^\circ$. Of the 24 caps in the fixed places two touch five
others, sixteen touch four, and six touch three. The other two caps lie in holes between them,
which are larger than the caps. The arcs that join the centres of touching caps divide the sphere
into nine triangles, twelve quadrilaterals, one pentagon and two hexagons, and the two free points
lie in the hexagons. There is little room for them: in the hole that belongs to a hexagon, the
centre of a cap cannot be farther than $41.053^\circ$ from all corners, which is only
$0.015^\circ$ more than the least distance. The best configuration given here is the same as its
mirror image, up to a rotation. These last statements are not part of the theorem; they follow
from the table and the list of the pairs below.

![A best configuration of 26 points on the unit sphere, rotating: 26 equal caps around the points, 46 arcs that join the centres of caps that touch, and the two free points in a separate colour.](Visualization/tammes-26-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{25})$ of 26 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 25}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,25$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

The points with the labels 6 and 23 play a special role. The points $z_i$ with
$i\notin\lbrace6,23\rbrace$ of a configuration $Z=(z_0,\ldots,z_{25})$ are called the *core* of
$Z$, and $z_{6}$ and $z_{23}$ are called its *free points*. Let $R(Z)$ be the set of the pairs of
places that are allowed for the free points, that is, the set of all pairs $(y,y')$ of points of
$S^2$ with

```math
\angle(y,y')\ge d(Z),\qquad \angle(y,z_i)\ge d(Z)\quad\text{and}\quad\angle(y',z_i)\ge d(Z)\quad\text{for all}\ i\notin\lbrace6,23\rbrace.
```

For $(y,y')\in R(Z)$ let $Z^{y,y'}$ be the configuration $Z$ with the free points at the places
$y$ and $y'$; the points of the core remain where they are.

Let $X^0=(x^0_0,\ldots,x^0_{25})$ be the following 26 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,25$.

```math
X^0=\left(\begin{array}{rrr}
0.086018890486 & -0.759358119677 & 0.644962011719\\
-0.097313820888 & -0.995195590832 & 0.010759008021\\
-0.429841197671 & -0.327267372004 & 0.841506156844\\
-0.488466470715 & -0.176082348423 & -0.854631799994\\
0.736190529057 & 0.152313177101 & -0.659412011574\\
-0.837000111394 & 0.546910075640 & 0.017893649410\\
0.907428158210 & 0.416283246903 & 0.057292198724\\
0.373781799994 & 0.885789124691 & 0.275072340618\\
0.539214350659 & -0.644398957697 & -0.542215701877\\
0.614291932171 & 0.377062939673 & 0.693158684281\\
-0.694403806213 & 0.294961727497 & 0.656354274176\\
-0.168606283990 & 0.932395703175 & -0.319703258819\\
0.788082409584 & -0.285774241250 & 0.545214818894\\
0.567270861820 & -0.811898154766 & 0.137931706353\\
0.238522710839 & -0.151561044924 & 0.959237283510\\
0.506550031829 & 0.762670233696 & -0.402170585558\\
-0.146150574613 & -0.750594941898 & -0.644396805344\\
-0.600250339167 & 0.481426699430 & -0.638692307301\\
-0.901417422756 & -0.286745548249 & 0.324381905340\\
0.957161342328 & -0.256428102318 & -0.134487148436\\
-0.941115412905 & -0.050196545184 & -0.334338281452\\
-0.054721551836 & 0.479690075498 & 0.875729971643\\
-0.321756326794 & 0.874898991539 & 0.361973232121\\
0.061698256489 & 0.488955523830 & -0.870124026138\\
0.204435733439 & -0.191747542026 & -0.959916095823\\
-0.690967872594 & -0.692592835512 & -0.207071396483
\end{array}\right)
```

Let $K$ be the set of the following 46 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,1),\ (0,2),\ (0,13),\ (0,14),\ (1,13),\ (1,16),\ (1,25),\ (2,10),\ (2,14),\\
(2,18),\ (3,16),\ (3,17),\ (3,20),\ (3,24),\ (4,15),\ (4,19),\ (4,24),\ (5,10),\\
(5,17),\ (5,20),\ (5,22),\ (7,9),\ (7,15),\ (7,22),\ (8,13),\ (8,16),\ (8,19),\\
(8,24),\ (9,12),\ (9,14),\ (9,21),\ (10,18),\ (10,21),\ (11,15),\ (11,17),\ (11,22),\\
(12,13),\ (12,14),\ (12,19),\ (14,21),\ (16,25),\ (17,20),\ (18,20),\ (18,25),\ (20,25),\\
(21,22).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{25})$ of 26 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 26 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to one of the configurations $X^{y,y'}$ with $(y,y')\in R(X)$.
2. All pairs $(y,y')$ of points of $S^2$ with $\lVert y-x_{6}\rVert\le1/10000$ and
   $\lVert y'-x_{23}\rVert\le1/10000$ belong to $R(X)$.
3. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,25$ and $k=0,1,2$.
4. The least distance satisfies $41.0376616067^\circ\lt d(X)\lt41.0376616068^\circ$ and
   $|\cos d(X)-0.754278177120041|\le1.1\cdot10^{-13}$.
5. For $0\le i\lt j\le25$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to
$X^{y,y'}$ with $(y,y')\in R(X)$. So the core is the same in all best configurations, up to
orthogonal transformations and relabelling, and the two free points may be placed wherever their
distances are large enough. The second property says that both free points can really be moved,
independently of each other. The labels 6 and 23 do not occur in $K$: the 46 pairs consist of
points of the core, and they touch each other in every configuration $X^{y,y'}$.

`tammes_26_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase26.lean](Showcase26.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 46 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees. In the definitions below `freeRegion X` is the set $R(X)$, and `moveFreePoints X y z` is
the configuration $X^{y,z}$.

```lean
theorem tammes_26_points :
    ∃ X : Fin 26 → Point,
      IsMaximizerWithFreePoints X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      41.0376616067 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 41.0376616068 ∧
      |Real.cos (leastDistance X) - 0.754278177120041| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 26 → Point` has the members `Y 0`, …, `Y 25`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 26)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 26 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 26 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 26 → Point) (i j : Fin 26) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 26 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 26)),
    ∀ i, Y i = U (Z (σ i))

def core : Set (Fin 26) :=
  {i | i ≠ 6 ∧ i ≠ 23}

def freeRegion (Z : Fin 26 → Point) : Set (Point × Point) :=
  {(y, z) | ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ leastDistance Z ≤ angularDistance y z ∧
    ∀ i ∈ core,
      leastDistance Z ≤ angularDistance y (Z i) ∧ leastDistance Z ≤ angularDistance z (Z i)}

def moveFreePoints (Z : Fin 26 → Point) (y z : Point) : Fin 26 → Point :=
  fun i => if i = 6 then y else if i = 23 then z else Z i

def IsMaximizerWithFreePoints (Z : Fin 26 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y z, ‖y‖ = 1 → ‖z‖ = 1 → ‖y - Z 6‖ ≤ 1 / 10000 → ‖z - Z 23‖ ≤ 1 / 10000 →
    (y, z) ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔
      ∃ y z, (y, z) ∈ freeRegion Z ∧ Congruent Y (moveFreePoints Z y z))
```

<table><tr><td>

**Dependencies:** The proof of `tammes_26_points` in
[Showcase26_WithProofs.lean](Showcase26_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.754279$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 26 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to one of the configurations $X^{y,y'}$ with $(y,y')\in R(X)$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the 24 points of the core.
  An interval form of Newton's method shows that they have a solution near the table $X^0$. For
  the two free points the proof takes points of the sphere with explicit rational coordinates,
  whose distances from the other points are larger than those of the pairs of $K$. This gives the
  configuration $X$ with the properties 2 to 5.
* **No further point.** There are no 27 points on the sphere with distances of at least $d_0$: by
  the theorem for 27 points, which is also proved in this repository, the least distance of 27
  points is less than $40.6776006852^\circ$, and $d_0$ is larger than this. So every point of the
  sphere has a distance of less than $d_0$ from a point of $Y$, and the circle through the corners
  of a face of the convex hull of $Y$ has an angular radius of less than $d_0$. The convex hull,
  with its faces cut into triangles where necessary, is a triangulation of the sphere with 26
  vertices, 72 edges and 48 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that no vertex has more than eight neighbours. Vertices with
  three neighbours and a second vertex with eight need more precise weights, which also
  distinguish such a vertex, its neighbours and the other vertices. Two kinds of triangulations
  are left: every vertex has between four and seven neighbours; or one vertex has eight and all
  others have between four and seven.
* **Closed paths of three edges.** Three vertices that are joined to each other by edges are
  always the corners of one of the triangles. If this is wrong, one considers three such vertices
  for which the angles between the three edges have the smallest possible sum. Then at each of
  them at least three triangles lie between the two edges, and the angle between these edges is
  larger than a right angle. All edges are shorter than $90^\circ$. So by the law of cosines each
  of the three edges is longer than the other two, which is impossible.
* **The costs of the triangles.** The proof assigns a cost to every triangle. The costs are not
  negative, and their sum over all triangles is the same number for all configurations. The
  inequality, applied to a part of the triangulation, gives lower bounds for the cost of all
  triangles at one vertex, at two neighbouring vertices, and at a vertex and all its neighbours.
  These bounds depend only on the numbers of neighbours of the vertices. A second cost is made for
  triangulations with many vertices that have four or seven neighbours. The numbers of the
  vertices with four, five, six and seven neighbours satisfy two linear equations, which have 98
  solutions. Combinations of the bounds show that 40 of the solutions do not occur.
* **The search.** For each of the other 58 solutions a search builds the triangulations triangle
  by triangle. Every vertex has three prices, which depend on the numbers of neighbours of the
  vertex and of its neighbours. The first one comes from the bounds for the costs, the other two
  from prices for the single triangles. For each of the three prices the sum over all vertices has
  a budget, and a partial triangulation whose prices exceed one of the budgets is not continued.
* **Two arguments for a part of a triangulation.** The search also stops when one of two other
  arguments shows that the known part cannot be completed. The first one uses many bounds for the
  costs at the same time: groups of triangles that may overlap get multiples such that no triangle
  is counted too often. The second one is the inequality for a triangulation, applied when only a
  part of the triangles is known. Every known triangle has its own bound, and all unknown
  triangles share one bound, which is corrected by a term for each corner. Neither argument needs
  to know the rest of the triangulation. They end the search in 2,349,665 places.
* **The result of the search.** The finished triangulations are tested once more, with prices for
  the single triangles that depend on the numbers of neighbours of six vertices, the corners of
  the triangle and the vertices opposite to its sides. The inequality remains true if these
  numbers are replaced by any other numbers between four and seven, and most of the finished
  triangulations are excluded by such a replacement. Lean does not trust the program that found
  the steps of the search: the kernel repeats all 768,900,595 steps. Every triangulation that it
  leaves is in a list of 228,017 triangulations, one of which is that of $X$.
* **A vertex with eight neighbours.** For the second kind of triangulations the costs of the
  triangles at this vertex, at its neighbours and at the vertices far away from it leave 1,784
  possibilities for the numbers of neighbours. The search for these possibilities has 59,229,151
  steps and leaves 29,067 triangulations. For each of them, except for two, one inequality with
  weights made for the triangulation shows that no configuration has it; the two others need 14
  inequalities together.
* **The other triangulations.** For 225,360 triangulations of the first list one inequality with
  weights made for the triangulation shows that no configuration has it. For the 2,656 others
  besides that of $X$ several inequalities and case distinctions shorten the possible intervals
  for the lengths of the edges step by step until nothing is left. Together these are 1,466,998
  inequalities. Ten triangulations need 68 per cent of them. By a numerical computation these
  belong to configurations whose least distance is only a little smaller than that of $X$, by
  between $0.003^\circ$ and $0.188^\circ$. In 45 small boxes of two of these triangulations the
  last step uses the angle sums, as in the next paragraph.
* **The triangulation of $X$.** If $Y$ has the triangulation of $X$, then 94,975 inequalities and
  1,039 case distinctions on the length of an edge show that the inner products of $Y$ at the 60
  edges between points of the core lie in one of 148 boxes, that is, in one of 148 lists of
  intervals. In a box the angles at the vertices, which add up to $2\pi$, and bounds for their
  derivatives restrict the inner products at the edges further. It turns out that 146 of the boxes
  are impossible. In the other two, after a relabelling of the points, the inner products of $Y$
  at these edges differ from those of $X$ by at most $87/1000000$.
* **Uniqueness of the core.** The core has a hexagonal hole around each of the free points, which
  is cut into triangles by three diagonals; the angle sums at the corners of the hole determine
  the lengths of these diagonals. The angles at the vertices of the core add up to $2\pi$ in $X$
  and in $Y$. Twenty-one combinations of these equations are linear relations between the
  differences of the inner products at the edges. Since no inner product of $Y$ exceeds
  $\cos d(X)$, the relations force all differences to be zero. So $X$ and $Y$ have the same core,
  up to an orthogonal transformation and the relabelling, and the free points of $Y$ lie at places
  that form a pair in $R(X)$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase26.lean](Showcase26.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase26_WithProofs.lean](Showcase26_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N26/Statement.lean](LeanCode/N26/Statement.lean): the theorem in the form of the
  library, `N26.Tammes26`, with inner products in place of distances.
  [LeanCode/Tammes/LeastDistance.lean](LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N26/Proof.lean](LeanCode/N26/Proof.lean): the end of the proof, `N26.tammes26`.
- [LeanCode/N26/Ref.lean](LeanCode/N26/Ref.lean): the existence of the configuration $X$,
  `N26.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [LeanCode/Tammes/Ref.lean](LeanCode/Tammes/Ref.lean).
- [LeanCode/Tammes/GeoMain.lean](LeanCode/Tammes/GeoMain.lean): the convex hull as a
  triangulation, `Tammes.exists_hull`.
- [LeanCode/Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a
  triangulation, `Tammes.Shows.basic`.
  [LeanCode/Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the functions of
  a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N27/Proof.lean](LeanCode/N27/Proof.lean): the theorem for 27 points, `N27.tammes27`.
  [LeanCode/N26/None.lean](LeanCode/N26/None.lean): therefore no 27 points have distances of at
  least $d_0$ (`N26.none27`). [LeanCode/N26/Three.lean](LeanCode/N26/Three.lean): every vertex has
  at least four neighbours (`N26.four_le`).
  [LeanCode/N26/Degrees.lean](LeanCode/N26/Degrees.lean): the two kinds of triangulations
  (`N26.degrees`).
- [LeanCode/Tammes/GeoCliqueP.lean](LeanCode/Tammes/GeoCliqueP.lean): three vertices that are
  joined to each other are the corners of a triangle, `Tammes.IsHull.cliqueP`.
  [LeanCode/N26/Clique.lean](LeanCode/N26/Clique.lean): this theorem for 26 points, `N26.clique`.
- [LeanCode/Tammes/StarPatch.lean](LeanCode/Tammes/StarPatch.lean): the lower bounds for the costs
  of the triangles at one vertex, at two neighbouring vertices, and at a vertex and its
  neighbours, `Tammes.Star.Hyp.L_ge`, `Tammes.Star.Hyp.D_ge` and `Tammes.Star.Hyp.R_ge`.
  [LeanCode/Tammes/StarSum.lean](LeanCode/Tammes/StarSum.lean): the combination of the bounds for
  all vertices (`Tammes.Star.sum_Ev`).
  [LeanCode/N26/StarPrices.lean](LeanCode/N26/StarPrices.lean): the three prices of the vertices
  for the 58 solutions that are searched (`N26.Star.C00.s1`, `N26.Star.C00.s2`, `N26.Star.C00.s3`
  and so on), and the 40 solutions that do not occur (`N26.none`).
- [LeanCode/Tammes/CutPack.lean](LeanCode/Tammes/CutPack.lean) and
  [LeanCode/Tammes/CutAngle.lean](LeanCode/Tammes/CutAngle.lean): the two arguments for a part of
  a triangulation, `Tammes.Cut.pack` and `Tammes.Cut.angle`.
  [LeanCode/N26/Cuts.lean](LeanCode/N26/Cuts.lean): they never apply to a part of a triangulation
  that belongs to a configuration (`N26.nocuts`).
- [LeanCode/Tammes/BigUnit.lean](LeanCode/Tammes/BigUnit.lean): the search is sound
  (`Tammes.Big.W.unit_shut`). `N26.search` and `N26.search8`: its results for the two kinds. The
  data of the searches are in the folder `LeanCode/N26/B`, which `unpack.py` writes.
- [LeanCode/Tammes/StarHub.lean](LeanCode/Tammes/StarHub.lean): the possible numbers of neighbours
  around a vertex with eight neighbours, `Tammes.Star.hub_words`.
- [LeanCode/Tammes/Cert.lean](LeanCode/Tammes/Cert.lean): a triangulation is excluded by one
  inequality (`Tammes.SOut.of_cert`).
  [LeanCode/Tammes/MainRun.lean](LeanCode/Tammes/MainRun.lean): the steps that shorten the
  intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [LeanCode/Tammes/CertSplit.lean](LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [LeanCode/Tammes/LocQuick.lean](LeanCode/Tammes/LocQuick.lean):
  the restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_quick7`).
- `LeanCode/N26/COut.lean` (written by `unpack.py`): the other triangulations are excluded
  (`N26.out`). [LeanCode/N26/Near.lean](LeanCode/N26/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N26.near`).
- [LeanCode/N26/Loc.lean](LeanCode/N26/Loc.lean): uniqueness in this neighbourhood,
  `N26.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique_two` in
  [LeanCode/Tammes/LocTwo.lean](LeanCode/Tammes/LocTwo.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase26.lean](Showcase26.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase26_WithProofs.lean](Showcase26_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code: the library `Tammes` with the definitions, the checkers and the theorems that do not depend on the number of points (266 modules), the library `N26` with the 26 readable modules of the proof for 26 points, and the library `N27` with the 29 readable modules of the proof for 27 points. The solution for 27 points is part of this repository because the proof for 26 points uses it: it shows that no 27 points have such large distances. |
| [Certificates](Certificates) | The data of the certificates: 9,201 further Lean modules in 68 compressed files, 1144 MB together, for the tables of the functions of a side, the numbers of neighbours, the costs of the triangles, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. |
| [unpack.py](unpack.py) | Writes the data of the certificates into `LeanCode/N26` and `LeanCode/N27` and compares all modules with their SHA-256 values. |
| [Visualization](Visualization) | The animation above, an SVG file of 376 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the data of the certificates and to compile
both showcase files with everything that they import, run

```sh
python3 unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase26.lean` produces one expected `sorry` warning. `Showcase26_WithProofs.lean` imports only
the parts of Mathlib that the library uses, because all of Mathlib and the modules of the proof
together are almost as many files as Linux lets one process map by default (65,530, the value of
`vm.max_map_count`). `unpack.py` compares all modules with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3 and a C compiler
(`cc`, `gcc` or `clang`) and takes eleven minutes on eight processors. `LEAN_NUM_THREADS` is the
number of modules that are compiled at a time.

A complete build on Linux compiles the 9,524 modules of this repository on top of Mathlib in 203.2
hours of CPU time, in 5.1 hours on a changing number of processors, and no module needs more than
43.1 GB of memory. All modules were compiled from the beginning in this way. The kernel of Lean,
which checks every proof, is a part of this. After that, `lake build` as given above ran to its
end, the test of the axioms in `Showcase26_WithProofs.lean` gave only the three standard axioms of
Lean (`propext`, `Classical.choice` and `Quot.sound`), and every compiled definition and theorem
was the same term as in the files with which the proof was first completed. The SHA-256 values of
the modules were equal to those of these files, with one exception: in `Tammes/GenText.lean`,
which makes definitions from stored texts, two lines were added, by which Lean writes no program
code for these definitions. A second pass of the compiled modules through the kernel with the
program `leanchecker` was not made for this case. These figures were measured on a computer
cluster that ran other jobs. The unpacked and compiled repository needs 55.9 GB of disk space,
without Mathlib.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `26` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. The largest difference is the way to the triangulations. The reference proof
excludes most of its 93,084 patterns of the numbers of neighbours, and a program for the
generation of graphs lists all 7,065,347,495 triangulations that belong to the others. Here prices
and the two arguments for a part of a triangulation exclude most triangulations before they are
complete, and no list of all triangulations is needed. The separate search for the largest term of
every triangle is replaced by tables that are common to all triangles, and the steps in the
neighbourhood of the best configuration, with a Taylor expansion at the end, by comparisons of the
angle sums. All weights are new.
