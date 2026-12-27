import Tammes.Main

/-! # No `N` points at a smaller cutoff, from the theorem for `N` points (worker D) -/

namespace Tammes
open scoped RealInnerProductSpace

/-- If the best configuration of `N` points has the largest inner product `c`, no `N` points have all inner products at most `c' < c`. -/
theorem none_of_unique {N m : ℕ} {c c' : ℝ} {X : Fin N → V} (h : {p : Fin N × Fin N | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = m + 1) (u : ∀ Y : Fin N → V, Sep c Y → Congruent Y X)
    (lt : c' < c) : SNone N c' := by
  intro Z hZ
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero (s := {p : Fin N × Fin N | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}) (by omega)
  obtain ⟨R, σ, k⟩ := u Z ⟨hZ.1, fun i j ne => (hZ.2 i j ne).trans lt.le⟩
  have a := hZ.2 (σ.symm p.1) (σ.symm p.2) (fun e => hp.1.ne (σ.symm.injective e))
  have b := hp.2
  rw [k, k, LinearIsometryEquiv.inner_map_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at a
  linarith
end Tammes
#print axioms Tammes.none_of_unique
