import N26.LrB0
import N26.LrB1
import N26.LrB2

/-! # 26 points: the 148 boxes at the ends of the tree of the reference lie in its neighbourhood (worker D, written by work/d/n26/ends26.py)

The boxes are those of cert/work/x3/s26/regrid/main/0.json, in the labels of `faces`. -/

noncomputable section
namespace N26
open Tammes Tammes.Loc.K N26.Lr

/-- the boxes -/
def ends : List ℕ := ends0 ++ (ends1 ++ (ends2))

theorem ends_near : ∀ B ∈ ends, Good B :=
  List.forall_mem_append.mpr ⟨all0, List.forall_mem_append.mpr ⟨all1, all2⟩⟩

theorem c0_lt1 : c0 < 1 := by unfold c0; norm_num
theorem chi_le : chi ≤ c0 := by unfold chi c0; norm_num
/-- **The triangulation of the reference leads to the core of the reference**, from the tree of boxes: `into0` is the theorem about the tree, its boxes at the end have to be among `ends`. -/
theorem near_of {B : ℕ} {Xs : List ℕ} (root : CertK.rootOK 26 B = true) (into0 : CertK.Into c0 faces B Xs) (h : ∀ X ∈ Xs, X ∈ ends)
    (c : ℝ) (X : Fin 26 → V) (hX : IsX c X) : SEnd c0 c faces (Core X) :=
  have cc : c ≤ chi := by
    have h : c ≤ 754278177120142 / 10 ^ 15 := by exact_mod_cast hX.hi
    exact h.trans (by unfold chi; norm_num)
  send_of_into c0_lt1 (CertK.Same.refl _) root into0 (cc.trans chi_le) fun B hB Y σ s r => by
    obtain ⟨τ, hn⟩ := ends_near B (h B hB) Y σ (s.mono cc) r
    obtain ⟨R, k⟩ := local_unique c X hX (Y ∘ τ) (s.comp τ) hn
    exact ⟨R, τ, k⟩

end N26
end
#print axioms N26.near_of
