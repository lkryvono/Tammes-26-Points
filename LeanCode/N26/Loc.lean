import Tammes.LocTwo
import N26.LocK
import N26.Hole
import N26.Base
import N26.Ref

/-! # 26 points: local uniqueness of the core

A configuration with inner products at most `c` whose inner products on the 60 `edges` of the core differ by at most `87/1000000` from those of the reference (and with
the same orientation of the 36 faces `coreFaces`) agrees with the reference, up to an orthogonal map, on all points except the two free ones, 6 and 23. The hull of the core has 6
further edges in the two hexagons around the free points, which have the edge 4 - 15 in common; their products are determined first, in two passes. At two points of the core
seven triangles meet. Certificate: worker X3; written by work/d/next/{gen7,hole2}.py (worker D). -/

namespace N26
open Tammes
open scoped RealInnerProductSpace

/-- the points of the core -/
def lab24 : Fin 24 → Fin 26 := ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25]
def fin2 (L : List (ℕ × ℕ)) : List (Fin 24 × Fin 24) := L.filterMap fun e => if h : e.1 < 24 ∧ e.2 < 24 then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
def fin3 (L : List (ℕ × ℕ × ℕ)) : List (Triple 24) :=
  L.filterMap fun e => if h : e.1 < 24 ∧ e.2.1 < 24 ∧ e.2.2 < 24 then some (⟨e.1, h.1⟩, ⟨e.2.1, h.2.1⟩, ⟨e.2.2, h.2.2⟩) else none
/-- the 36 faces of the hull of the reference without a free point -/
def coreFaces : List (Triple 26) := faces.filter fun f => f.1 != 6 && f.1 != 23 && f.2.1 != 6 && f.2.1 != 23 && f.2.2 != 6 && f.2.2 != 23

theorem lab24_surj : ∀ i : Fin 26, i ≠ 6 → i ≠ 23 → ∃ j, lab24 j = i := by decide +kernel
theorem lab24_inj : ∀ i j : Fin 24, i ≠ j → lab24 i ≠ lab24 j := by decide +kernel
theorem lab24_table : ∀ (i : Fin 24) (m : Fin 3), table (lab24 i) m = Loc.K.co LocData.inst.T i m := by decide +kernel
theorem lab24_con : ∀ i j : Fin 24, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C →
    (((lab24 i : ℕ), (lab24 j : ℕ)) ∈ contacts ∨ ((lab24 j : ℕ), (lab24 i : ℕ)) ∈ contacts) ∧ i ≠ j := by decide +kernel
theorem lab24_size : ∀ e ∈ fin2 holes.E0, holes.p1 ≤ (holes.one LocData.inst).size e.1 e.2 := by decide +kernel
theorem lab24_edges : ∀ e ∈ fin2 holes.E0, (lab24 e.1, lab24 e.2) ∈ edges := by decide +kernel
theorem lab24_map : (fin3 holes.M0).map (fun f => (lab24 f.1, lab24 f.2.1, lab24 f.2.2)) = coreFaces := by decide +kernel
theorem lab24_faces : ∀ f ∈ fin3 holes.M0, (lab24 f.1, lab24 f.2.1, lab24 f.2.2) ∈ coreFaces := fun f hf => lab24_map ▸ List.mem_map.mpr ⟨f, hf, rfl⟩

/-- **Local uniqueness of the core.** -/
theorem local_unique (c : ℝ) (X : Fin 26 → V) (H : IsX c X) (Y : Fin 26 → V) (hY : Sep c Y) (near : Near edges coreFaces prod (87 / 1000000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 6 → i ≠ 23 → R (Y i) = X i := by
  obtain ⟨R, h⟩ := LocData.inst.unique_two holes loc1 loc2 loc3 holes_ok H lab24 lab24_inj lab24_table lab24_con
    (M := fin3 LocData.inst.M) (by decide +kernel) (E0 := fin2 holes.E0) (by decide +kernel) lab24_size (M0 := fin3 holes.M0) (by decide +kernel)
    (E' := edges) lab24_edges (M' := coreFaces) lab24_faces (by norm_num [LocData.inst, holes]) hY near
  refine ⟨R.symm, fun i h5 h12 => ?_⟩
  obtain ⟨j, rfl⟩ := lab24_surj i h5 h12
  rw [h j, R.symm_apply_apply]

end N26
#print axioms N26.local_unique
