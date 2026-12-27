import Tammes.LeastDistance
import N26.Proof

/-!
# The Tammes problem for 26 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 26`: the greatest possible least distance is the angle `41.0376616067…°`.
Twenty-four of the points have the same places in all best configurations, up to orthogonal
transformations and relabelling; the other two points can be moved in small regions
(`tammes_26_points`).

The definitions and the statement are the same as in `Showcase26.lean`. The proof uses the theorem
`N26.tammes26` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.

This file imports only those parts of Mathlib that the library uses. All of Mathlib and the more
than 9,000 modules of the proof for 26 points together would be almost as many files as Linux lets
one process map by default (`vm.max_map_count`).
-/

noncomputable section

namespace Tammes26

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-six points on the unit sphere. The points have the labels `0, …, 25`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 26 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 26 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 26 → Point) (i j : Fin 26) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 26)` is the type of the permutations of the
labels `0, …, 25`. -/
def Congruent (Y Z : Fin 26 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 26)),
    ∀ i, Y i = U (Z (σ i))

/-! ## The two free points -/

/-- The labels of the 24 points of the rigid core: all labels except 6 and 23. The points with the
labels 6 and 23 are called the free points. -/
def core : Set (Fin 26) :=
  {i | i ≠ 6 ∧ i ≠ 23}

/-- The pairs of places that are allowed for the two free points: the pairs of points `y`, `z` of
the unit sphere whose distance from each other and from every point of the core of `Z` is at least
the least distance of `Z`. -/
def freeRegion (Z : Fin 26 → Point) : Set (Point × Point) :=
  {(y, z) | ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ leastDistance Z ≤ angularDistance y z ∧
    ∀ i ∈ core,
      leastDistance Z ≤ angularDistance y (Z i) ∧ leastDistance Z ≤ angularDistance z (Z i)}

/-- The configuration `Z` with the free points at the places `y` and `z`; the points of the core
remain where they are. -/
def moveFreePoints (Z : Fin 26 → Point) (y z : Point) : Fin 26 → Point :=
  fun i => if i = 6 then y else if i = 23 then z else Z i

/-- `Z` is a configuration with the greatest possible least distance, and it is unique except for
the places of the two free points:

* The free points can really be moved, independently of each other: all pairs of points `y`, `z`
  of the sphere at a (Euclidean) distance of at most `0.0001` from `Z 6` and from `Z 23` belong to
  `freeRegion Z`.
* No configuration has a greater least distance than `Z`, and the configurations `Y` with the same
  least distance are exactly the congruent copies of the configurations that consist of the core
  of `Z` and of a pair of points `y`, `z` of `freeRegion Z`. -/
def IsMaximizerWithFreePoints (Z : Fin 26 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y z, ‖y‖ = 1 → ‖z‖ = 1 → ‖y - Z 6‖ ≤ 1 / 10000 → ‖z - Z 23‖ ≤ 1 / 10000 →
    (y, z) ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔
      ∃ y z, (y, z) ∈ freeRegion Z ∧ Congruent Y (moveFreePoints Z y z))

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-six points with explicit decimal coordinates, which approximate one of the maximizers.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₅]` is the family with the entries
`x₀, …, x₂₅`. -/
def X₀ : Fin 26 → Point :=
  ![!₂[ 0.086018890486, -0.759358119677,  0.644962011719],
    !₂[-0.097313820888, -0.995195590832,  0.010759008021],
    !₂[-0.429841197671, -0.327267372004,  0.841506156844],
    !₂[-0.488466470715, -0.176082348423, -0.854631799994],
    !₂[ 0.736190529057,  0.152313177101, -0.659412011574],
    !₂[-0.837000111394,  0.546910075640,  0.017893649410],
    !₂[ 0.907428158210,  0.416283246903,  0.057292198724],
    !₂[ 0.373781799994,  0.885789124691,  0.275072340618],
    !₂[ 0.539214350659, -0.644398957697, -0.542215701877],
    !₂[ 0.614291932171,  0.377062939673,  0.693158684281],
    !₂[-0.694403806213,  0.294961727497,  0.656354274176],
    !₂[-0.168606283990,  0.932395703175, -0.319703258819],
    !₂[ 0.788082409584, -0.285774241250,  0.545214818894],
    !₂[ 0.567270861820, -0.811898154766,  0.137931706353],
    !₂[ 0.238522710839, -0.151561044924,  0.959237283510],
    !₂[ 0.506550031829,  0.762670233696, -0.402170585558],
    !₂[-0.146150574613, -0.750594941898, -0.644396805344],
    !₂[-0.600250339167,  0.481426699430, -0.638692307301],
    !₂[-0.901417422756, -0.286745548249,  0.324381905340],
    !₂[ 0.957161342328, -0.256428102318, -0.134487148436],
    !₂[-0.941115412905, -0.050196545184, -0.334338281452],
    !₂[-0.054721551836,  0.479690075498,  0.875729971643],
    !₂[-0.321756326794,  0.874898991539,  0.361973232121],
    !₂[ 0.061698256489,  0.488955523830, -0.870124026138],
    !₂[ 0.204435733439, -0.191747542026, -0.959916095823],
    !₂[-0.690967872594, -0.692592835512, -0.207071396483]]

/-- The 46 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. The labels 6 and 23 of the free points do not occur: these points touch no other
point. -/
def contacts : List (Fin 26 × Fin 26) :=
  [(0, 1), (0, 2), (0, 13), (0, 14), (1, 13), (1, 16), (1, 25), (2, 10), (2, 14), (2, 18),
   (3, 16), (3, 17), (3, 20), (3, 24), (4, 15), (4, 19), (4, 24), (5, 10), (5, 17), (5, 20),
   (5, 22), (7, 9), (7, 15), (7, 22), (8, 13), (8, 16), (8, 19), (8, 24), (9, 12), (9, 14),
   (9, 21), (10, 18), (10, 21), (11, 15), (11, 17), (11, 22), (12, 13), (12, 14), (12, 19),
   (14, 21), (16, 25), (17, 20), (18, 20), (18, 25), (20, 25), (21, 22)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (congruent_refl degrees_between dist_eq_iff greatest inner_moved
  least_congruent least_eq le_dist_iff mem_list_of_card room_of_table tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 26) (k : Fin 3) : X₀ i k = (N26.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N26.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 26, i < j → (i, j) ∉ contacts →
    tableInner N26.table i j + 10 ^ 14 < 754278177119941 * 10 ^ 9 := by
  decide +kernel

/-- The inner products of the free points with the other points are smaller than the cosine of the
least distance by more than `10⁻⁴` (integers with the unit `10⁻²⁴`). -/
theorem room₁ : ∀ i : Fin 26, i ≠ 6 →
    tableInner N26.table 6 i + 10 ^ 14 + 10 ^ 20 ≤ 754278177119941 * 10 ^ 9 := by
  decide +kernel

theorem room₂ : ∀ i : Fin 26, i ≠ 23 →
    tableInner N26.table 23 i + 10 ^ 14 + 10 ^ 20 ≤ 754278177119941 * 10 ^ 9 := by
  decide +kernel

theorem room₃ : tableInner N26.table 6 23 + 10 ^ 14 + 2 * 10 ^ 20 ≤
    754278177119941 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 26 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 26 points on the unit sphere, and no such configuration has a greater
  least distance. A configuration `Y` has the same least distance exactly when it consists, up to
  an orthogonal transformation and a relabelling of the points, of the 24 points of the core of
  `X` and of two further points, which form a pair in the region `freeRegion X`.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 25` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `41.0376616067…` degrees, and its cosine is equal to `0.754278177120041`
  up to `1.1 · 10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 46 pairs. -/
theorem tammes_26_points :
    ∃ X : Fin 26 → Point,
      IsMaximizerWithFreePoints X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      41.0376616067 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 41.0376616068 ∧
      |Real.cos (leastDistance X) - 0.754278177120041| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, -, -, all⟩ := N26.tammes26
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 754278177119941) (by push_cast; exact lo) card far h
  have first : inner ℝ (X 0) (X 1) = c := (mem 0 1 (by decide)).mpr (by decide)
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 1) (by decide) first
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 41.0376616067) (d₂ := 41.0376616068)
    (r₁ := 0.7162423123565629) (r₂ := 0.7162423123575886) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  -- the region of the free points in terms of inner products
  have region : ∀ y z, (y, z) ∈ freeRegion X ↔ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ inner ℝ y z ≤ c ∧
      ∀ i, i ≠ 6 → i ≠ 23 → inner ℝ y (X i) ≤ c ∧ inner ℝ z (X i) ≤ c := fun y z => by
    refine and_congr_right fun hy => and_congr_right fun hz => and_congr ?_ ?_
    · rw [least]; exact le_dist_iff h0 h1 hy hz
    · refine forall_congr' fun i => and_imp.trans (forall₂_congr fun _ _ => ?_)
      rw [least]
      exact and_congr (le_dist_iff h0 h1 hy (sep.1 i))
        (le_dist_iff h0 h1 hz (sep.1 i))
  have good : ∀ Y, Tammes.Sep c Y →
      ∃ y z, (y, z) ∈ freeRegion X ∧ Congruent Y (moveFreePoints X y z) := fun Y h => by
    obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := (all Y).mp h
    exact ⟨y, z, (region y z).mpr ⟨h1, h2, h3, h4⟩, h5⟩
  have same : ∀ Y, Tammes.OnSphere Y →
      (∃ y z, (y, z) ∈ freeRegion X ∧ Congruent Y (moveFreePoints X y z)) →
      Tammes.LeastDistance.least Y = Tammes.LeastDistance.least X := by
    rintro Y - ⟨y, z, hy, k⟩
    obtain ⟨h1, h2, h3, h4⟩ := (region y z).mp hy
    have s : Tammes.Sep c (moveFreePoints X y z) :=
      (all _).mpr ⟨y, z, h1, h2, h3, h4, congruent_refl _⟩
    refine (least_congruent k).trans (Eq.trans ?_ least.symm)
    exact least_eq s (a := 0) (b := 1) (by decide) first
  refine ⟨X, ⟨sep.1, fun y z hy hz dy dz => ?_, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_,
    fun i j h => ?_⟩
  · refine (region y z).mpr ⟨hy, hz, ?_, fun i h₁ h₂ => ⟨?_, ?_⟩⟩
    · have p := inner_moved hz dy
      have q := inner_moved (sep.1 6) dz
      have := room_of_table sep.1 coord (by push_cast; exact lo) room₃
      rw [real_inner_comm z (X 6)] at p
      rw [real_inner_comm (X 6) (X 23)] at q
      norm_num at this p q ⊢
      linarith
    · refine (inner_moved (sep.1 i) dy).trans ?_
      have := room_of_table sep.1 coord (by push_cast; exact lo) (room₁ i h₁)
      norm_num at this ⊢
      linarith
    · refine (inner_moved (sep.1 i) dz).trans ?_
      have := room_of_table sep.1 coord (by push_cast; exact lo) (room₂ i h₂)
      norm_num at this ⊢
      linarith
  · exact greatest h0 h1 least good same (a := 0) (b := 1) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes26

end

#print axioms Tammes26.tammes_26_points
