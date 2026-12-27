import N26.Two88_0
import N26.Two88_1
import N26.Clique

/-! # 26 points: the degrees

All degrees are between 4 and 7, or one is 8 and the others are between 4 and 7; every 3-cycle is a tile (`clique`). (As N22/Degrees.lean of worker E.) -/

namespace N26
open Tammes Hull27
variable {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}

theorem one_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a b : Fin 26} (ha : (T.nbr a).card = 8) (hb : (T.nbr b).card = 8) : a = b :=
  TwoData.one_big two88_0 two88_1 c0_lt_one two88_0_rows two88_1_rows two88_0_num two88_1_num ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ H s (fun x u y => clique H s x u y) (four_le H s)
    (le_eight H s) (le_eight H s) ha hb

theorem degrees (H : IsHull T c0 Y R g) (s : Sep c0 Y) : (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) ∨
    ∃ a, (T.nbr a).card = 8 ∧ ∀ v, v ≠ a → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := by
  have hi := le_eight H s
  have lo := four_le H s
  by_cases k : ∃ a, (T.nbr a).card = 8
  · obtain ⟨a, ha⟩ := k
    refine Or.inr ⟨a, ha, fun v hv => ⟨lo v, ?_⟩⟩
    have : (T.nbr v).card ≠ 8 := fun h => hv (one_eight H s h ha)
    have := hi v
    omega
  · refine Or.inl fun v => ⟨lo v, ?_⟩
    have : (T.nbr v).card ≠ 8 := fun e => k ⟨v, e⟩
    have := hi v
    omega
end N26
#print axioms N26.degrees
