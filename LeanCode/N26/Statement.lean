import Tammes.Model

/-! # The theorem for 26 points

The rational point table is `upstream/26/data/best.txt`, rounded to 23 decimals (Table 1 of the paper).

Two points, number 6 and number 23, are not fixed: they can be moved a little without coming too close to another point. The other 24 points
form the rigid core. -/

namespace N26
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 26 → Fin 3 → ℤ := ![
  ![86018890486, -759358119677, 644962011719], ![-97313820888, -995195590832, 10759008021], ![-429841197671, -327267372004, 841506156844],
  ![-488466470715, -176082348423, -854631799994], ![736190529057, 152313177101, -659412011574], ![-837000111394, 546910075640, 17893649410],
  ![907428158210, 416283246903, 57292198724], ![373781799994, 885789124691, 275072340618], ![539214350659, -644398957697, -542215701877],
  ![614291932171, 377062939673, 693158684281], ![-694403806213, 294961727497, 656354274176], ![-168606283990, 932395703175, -319703258819],
  ![788082409584, -285774241250, 545214818894], ![567270861820, -811898154766, 137931706353], ![238522710839, -151561044924, 959237283510],
  ![506550031829, 762670233696, -402170585558], ![-146150574613, -750594941898, -644396805344], ![-600250339167, 481426699430, -638692307301],
  ![-901417422756, -286745548249, 324381905340], ![957161342328, -256428102318, -134487148436], ![-941115412905, -50196545184, -334338281452],
  ![-54721551836, 479690075498, 875729971643], ![-321756326794, 874898991539, 361973232121], ![61698256489, 488955523830, -870124026138],
  ![204435733439, -191747542026, -959916095823], ![-690967872594, -692592835512, -207071396483]]

/-- `X` with the points `y₁`, `y₂` in place of the points number 6 and 23: the core of `X` and two other points -/
def fill (X : Fin 26 → V) (y₁ y₂ : V) : Fin 26 → V := fun i => if i = 6 then y₁ else if i = 23 then y₂ else X i

/-- There is a configuration `X` of 26 unit vectors with largest inner product `c`; `c` lies in an interval of length `2.01·10⁻¹³`, the coordinates of
`X` are known up to `10⁻¹¹`, exactly 46 pairs have the inner product `c`, and none of these pairs contains one of the points number 6 and 23. The
configurations of 26 unit vectors whose inner products are at most `c` are, up to isometries and the numbering, exactly the following: the 24 points
of `X` other than number 6 and 23 (the core), together with two unit vectors `y₁`, `y₂` whose inner products with the points of the core and with each
other are at most `c`. All of them contain the 46 pairs with inner product `c`; in particular no 26 points have a larger least angle. -/
def Tammes26 : Prop := ∃ (c : ℝ) (X : Fin 26 → V),
  (754278177119941 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (754278177120142 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 26 × Fin 26 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 46 ∧
  (∀ i, i ≠ 6 → ⟪X 6, X i⟫ < c) ∧ (∀ i, i ≠ 23 → ⟪X 23, X i⟫ < c) ∧
  ∀ Y : Fin 26 → V, Sep c Y ↔ ∃ y₁ y₂ : V, ‖y₁‖ = 1 ∧ ‖y₂‖ = 1 ∧ ⟪y₁, y₂⟫ ≤ c ∧
    (∀ i, i ≠ 6 → i ≠ 23 → ⟪y₁, X i⟫ ≤ c ∧ ⟪y₂, X i⟫ ≤ c) ∧ Congruent Y (fill X y₁ y₂)

end N26
