import Tammes.MainCases
import Tammes.GeoMain
import N26.Ref
import N26.Base

/-! # 26 points: the main theorem from the open statements

`Rest26`: what has to be proved. The existence of the reference is in N26/Ref.lean, its local uniqueness in N26/Loc.lean. Written by work/d/next/conv26.py. -/

namespace N26
open Tammes Hull27
open scoped RealInnerProductSpace

/-- `Y` agrees with `X` on the core, after an isometry and a numbering -/
def Core (X Y : Fin 26 → V) : Prop := ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 26)), ∀ i, i ≠ 6 → i ≠ 23 → R (Y (σ i)) = X i

/-- The open statements. `refs`: the triangulations that belong to the reference (`faces` and those with other diagonals), `left`: the other
triangulations that the search leaves. -/
structure Rest26 (refs left : List (List (Triple 26))) : Prop where
  /-- no 27 points -/
  none : SNone 27 c0
  /-- C: the search -/
  search : SSearch c0 (refs ++ left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- D, F: each triangulation of the reference leads to the core of the reference. `Tammes.SNears.toEnd`: from a neighbourhood and local uniqueness. -/
  near : ∀ (c : ℝ) (X : Fin 26 → V), IsX c X → ∀ M ∈ refs, SEnd c0 c M (Core X)

/-- **The main theorem from the open statements.** -/
theorem Rest26.tammes26 {refs left : List (List (Triple 26))} (H : Rest26 refs left) : Tammes26 := by
  refine tammes26_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 754278177120142 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := Core X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_append.mp hM with hM | hM
  · exact H.near c X h M hM
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N26
#print axioms N26.Rest26.tammes26
