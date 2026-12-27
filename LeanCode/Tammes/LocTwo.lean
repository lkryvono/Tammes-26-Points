import Tammes.LocSeven
import Tammes.LocTwoK

/-! # Local uniqueness for a part of the points, holes in two passes -/

noncomputable section
namespace Tammes.Loc.K
open scoped RealInnerProductSpace

/-- known edges with larger bounds: an edge may be taken from either of two instances with the same table and unit -/
theorem Inst.Kn.mono {D D' : Inst} (hN : D.N = D'.N) (hT : D.T = D'.T) (hq : D.q = D'.q) {Y : Fin D.N → V} {A B : List (ℕ × ℕ)}
    (h : D.Kn Y A) (hB : ∀ e ∈ B, has e.1 e.2 A = true ∧ D.size e.1 e.2 ≤ D'.size e.1 e.2) : D'.Kn (fun i => Y (Fin.cast hN.symm i)) B := by
  have key : ∀ i j, (i, j) ∈ B ∨ (j, i) ∈ B → has i j A = true ∧ D.size i j ≤ D'.size i j := by
    intro i j k
    rcases k with k | k
    · exact hB _ k
    · have := hB _ k
      rw [has_comm, D.size_comm, D'.size_comm]; exact this
  intro i j k
  rw [has_iff] at k
  obtain ⟨u, v⟩ := key i j k
  obtain ⟨a, b, ha, hb, w⟩ := h i j u
  refine ⟨Fin.cast hN a, Fin.cast hN b, ha, hb, ?_⟩
  rw [← hT, ← hq]
  refine (show |⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24| ≤ _ from w).trans (div_le_div_of_nonneg_right (by exact_mod_cast v) (Nat.cast_nonneg _))

/-- `Inst.unique_part7` with the holes filled in two passes -/
theorem Inst.unique_two (D : Inst) (S : TwoPass) {A : List N3} (h1 : D.ok1 = true) (h2 : D.ok27 A = true) (h3 : D.ok37 A = true) (h4 : D.twoOk S = true) {N' : ℕ}
    {table : Fin N' → Fin 3 → ℤ} {K Z : List (ℕ × ℕ)} {lo hi : ℕ} {c : ℝ} {X : Fin N' → V} (hX : RefK.IsRef table K Z lo hi c X) (s : Fin D.N → Fin N')
    (inj : ∀ i j, i ≠ j → s i ≠ s j) (hs : ∀ i m, table (s i) m = co D.T i m)
    (hK : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → (((s i : ℕ), (s j : ℕ)) ∈ K ∨ ((s j : ℕ), (s i : ℕ)) ∈ K) ∧ i ≠ j)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {E0 : List (Fin D.N × Fin D.N)} (hE0 : (E0.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = S.E0) (size0 : ∀ e ∈ E0, S.p1 ≤ (S.one D).size e.1 e.2)
    {M0 : List (Triple D.N)} (hM0 : (M0.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = S.M0)
    {E' : List (Fin N' × Fin N')} (sE : ∀ e ∈ E0, (s e.1, s e.2) ∈ E') {M' : List (Triple N')} (sM : ∀ f ∈ M0, (s f.1, s f.2.1, s f.2.2) ∈ M')
    {del : ℝ} (hdel : del = (S.p1 : ℝ) / D.q) {Y : Fin N' → V} (hY : Sep c Y) (near : Near E' M' (fun i j => (RefK.tp table i j : ℝ) / 10 ^ 24) del Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y (s i) = R (X (s i)) := by
  obtain ⟨n1, e, he, n2⟩ := near
  have q0 : 0 < D.q := by
    simp only [Inst.ok27, Bool.and_eq_true, Nat.blt_eq] at h2
    exact h2.1.1.1.2
  have uX : ∀ i, ‖(fun i => X (s i)) i‖ = 1 := fun i => hX.sph _
  have hT : NearT D.T (fun i => X (s i)) := fun i m => by
    have h := hX.tab (s i) m
    rw [hs] at h; exact h.le
  have hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X (s i), X (s j)⟫ = c ∧ i ≠ j := fun i j h => ⟨by
    rcases (hK i j h).1 with h | h
    · exact hX.con _ _ h
    · rw [real_inner_comm]; exact hX.con _ _ h, (hK i j h).2⟩
  have sY : Sep c (fun i => Y (s i)) := ⟨fun i => hY.1 _, fun i j ij => hY.2 _ _ (inj i j ij)⟩
  have tpg (i j : Fin D.N) : RefK.tp table (s i) (s j) = gr D.T i j := by
    unfold RefK.tp gr
    rw [hs, hs, hs, hs, hs, hs]; rfl
  have kn : (S.one D).Kn (fun i => Y (s i)) S.E0 := by
    rw [← hE0]
    refine Inst.Kn.of_list (D := S.one D) fun f hf => ?_
    have := n1 _ (sE f hf)
    rw [← tpg]
    refine this.trans (hdel.trans_le ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast size0 f hf) (Nat.cast_nonneg _)
  have oM {Z : Fin D.N → V} {t : ℝ} {L : List (Triple D.N)} (h : ∀ f ∈ L, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ L.map (fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))), 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simp only [ex_val]; exact h g hg
  unfold Inst.twoOk at h4
  simp only [Bool.and_eq_true, Bool.or_eq_true, all_iff, Nat.ble_eq] at h4
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, r1⟩, r2⟩, z1⟩, z2⟩ := h4
  have F : KnF (ex fun i => X (s i)) (ex fun i => Y (s i)) e (S.M0.flatMap Inst.rot) := by
    intro g hg
    obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg
    refine KnF.rot ⟨?_, ?_⟩ g hg
    · have q := g0 f hf
      rw [← hM0] at hf
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
      dsimp only at q ⊢
      rw [ex_val, ex_val, ex_val, one_mul]
      exact dt_sound (T := D.T) hT uX g.1 g.2.1 g.2.2 q
    · rw [← hM0] at hf
      exact oM (Z := fun i => Y (s i)) (fun f hf => n2 _ (sM f hf)) f hf
  obtain ⟨kE, kM⟩ := run_sound (D := S.one D) q0 uX hT hC sY he S.S1 _ _ kn F r1
  have kn2 : (S.two D).Kn (fun i => Y (s i)) S.E1 :=
    Inst.Kn.mono (D := S.one D) (D' := S.two D) rfl rfl rfl kE fun f hf => ⟨(has_iff ..).mpr (Or.inl hf), z1 f hf⟩
  have F2 : KnF (ex fun i => X (s i)) (ex fun i => Y (s i)) e (S.M1.flatMap Inst.rot) := by
    intro g hg
    obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg
    refine KnF.rot ⟨?_, kM f hf⟩ g hg
    have q := g1 f hf
    have q1 : f ∈ D.M := by simpa using q.1
    rw [← hM] at q1
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp q1
    have q2 := q.2
    dsimp only at q2 ⊢
    rw [ex_val, ex_val, ex_val, one_mul]
    exact dt_sound (T := D.T) hT uX g.1 g.2.1 g.2.2 q2
  obtain ⟨kE2, kM2⟩ := run_sound (D := S.two D) q0 uX hT hC sY he S.S2 _ _ kn2 F2 r2
  have kD : D.Kn (fun i => Y (s i)) D.E := by
    intro i j k
    have k' := k
    rw [has_iff] at k'
    have z : (has i j S.E1 = true ∧ (S.one D).size i j ≤ D.size i j) ∨ (S.two D).size i j ≤ D.size i j := by
      rcases k' with k' | k'
      · exact z2 _ k'
      · have := z2 _ k'
        rw [has_comm, (S.one D).size_comm, (S.two D).size_comm, D.size_comm]; exact this
    rcases z with ⟨u, v⟩ | v
    · obtain ⟨a, b, ha, hb, w⟩ := kE i j u
      exact ⟨a, b, ha, hb, w.trans (div_le_div_of_nonneg_right (by exact_mod_cast v) (Nat.cast_nonneg _))⟩
    · obtain ⟨a, b, ha, hb, w⟩ := kE2 i j k
      exact ⟨a, b, ha, hb, w.trans (div_le_div_of_nonneg_right (by exact_mod_cast v) (Nat.cast_nonneg _))⟩
  refine D.map7 h1 h2 h3 hM uX hT hC sY kD he fun f hf => ?_
  have := kM2 ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) (hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)
  dsimp only at this
  rwa [ex_val, ex_val, ex_val] at this

end Tammes.Loc.K
#print axioms Tammes.Loc.K.Inst.unique_two
