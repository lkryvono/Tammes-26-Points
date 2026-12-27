import Tammes.RefCase
import N26.RefData
import N26.Statement

/-! # 26 points: the reference configuration exists

`refData` describes the 24 points of the core. The two free points, number 6 and 23, are rational unit vectors near the table.
Everything in `Tammes26` except the uniqueness. -/

noncomputable section
namespace N26
open Finset Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- the 46 contacts -/
def contacts : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 13), (0, 14), (1, 13), (1, 16), (1, 25), (2, 10), (2, 14), (2, 18), (3, 16), (3, 17), (3, 20), (3, 24),
  (4, 15), (4, 19), (4, 24), (5, 10), (5, 17), (5, 20), (5, 22), (7, 9), (7, 15), (7, 22), (8, 13), (8, 16), (8, 19), (8, 24),
  (9, 12), (9, 14), (9, 21), (10, 18), (10, 21), (11, 15), (11, 17), (11, 22), (12, 13), (12, 14), (12, 19), (14, 21), (16, 25), (17, 20),
  (18, 20), (18, 25), (20, 25), (21, 22)]

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 46 contacts, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 26 → V) : Prop := IsRef table contacts [] 754278177119941 754278177120142 c X

/-- the numbers of the points of the core -/
def lab : Fin 24 → Fin 26 := ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25]
/-- the inverse of `lab` -/
def pos : Fin 26 → Fin 24 := ![0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0, 22, 23]

def z6 : V := WithLp.toLp 2 ![343302696947971600000000000000 / 378324932769368240240562356241, 157490331397656800000000000000 / 378324932769368240240562356241, 21675067230631759759437643759 / 378324932769368240240562356241]
def z23 : V := WithLp.toLp 2 ![6598306382535800000000000000 / 106944778637508012038185911261, 52291240259582600000000000000 / 106944778637508012038185911261, -93055221362491987961814088739 / 106944778637508012038185911261]

theorem z6_norm : ‖z6‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z6, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z23_norm : ‖z23‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z23, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z6_tab : ∀ m, |z6 m - (table 6 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 6 = ![907428158210, 416283246903, 57292198724] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z6]
theorem z23_tab : ∀ m, |z23 m - (table 23 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 23 = ![61698256489, 488955523830, -870124026138] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z23]

theorem table_eq : ∀ (i : Fin 24) (m : Fin 3), table (lab i) m = at2 refData.T i m := by decide +kernel
theorem core : ∃ (c : ℝ) (Y : Fin 24 → V), IsRef (fun i => table (lab i)) refData.K [] 754278177119941 754278177120142 c Y :=
  refData.exists_ref refData_ok (N := 24) rfl table_eq

theorem lab_pos : ∀ i : Fin 26, i ≠ 6 → i ≠ 23 → lab (pos i) = i := by decide
theorem con_core : ∀ i j : Fin 26, ((i : ℕ), (j : ℕ)) ∈ contacts → i ≠ 6 ∧ i ≠ 23 ∧ j ≠ 6 ∧ j ≠ 23 ∧ ((pos i : ℕ), (pos j : ℕ)) ∈ refData.K := by decide +kernel
theorem sep_core : ∀ i j : Fin 26, (i < j ∧ ((i : ℕ), (j : ℕ)) ∉ contacts ∧ (i ≠ 6 ∧ i ≠ 23 ∧ j ≠ 6 ∧ j ≠ 23)) →
    pos i < pos j ∧ ((pos i : ℕ), (pos j : ℕ)) ∉ refData.K := by decide +kernel
theorem sep_free : ∀ i j : Fin 26, i < j → (i = 6 ∨ i = 23 ∨ j = 6 ∨ j = 23) → tp table i j ≤ 7542 * 10 ^ 20 := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 26 → V), IsX c X := by
  obtain ⟨c, Y, H⟩ := core
  let X (i : Fin 26) : V := if i = 6 then z6 else if i = 23 then z23 else Y (pos i)
  have x6 : X 6 = z6 := rfl
  have x23 : X 23 = z23 := rfl
  have xc {i : Fin 26} (a : i ≠ 6) (b : i ≠ 23) : X i = Y (pos i) := by simp only [X, if_neg a, if_neg b]
  have sph : OnSphere X := by
    intro i
    by_cases a : i = 6
    · rw [a, x6, z6_norm]
    by_cases b : i = 23
    · rw [b, x23, z23_norm]
    rw [xc a b]; exact H.sph _
  have tab : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
    intro i m
    by_cases a : i = 6
    · rw [a, x6]; exact z6_tab m
    by_cases b : i = 23
    · rw [b, x23]; exact z23_tab m
    have := H.tab (pos i) m
    rw [lab_pos i a b] at this
    rw [xc a b]; exact this
  refine ⟨c, X, H.lo, H.hi, sph, tab, fun i j h => ?_, fun i j ij h _ => ?_⟩
  · obtain ⟨a, b, a', b', k⟩ := con_core i j h
    rw [xc a b, xc a' b']; exact H.con _ _ k
  · by_cases f : i = 6 ∨ i = 23 ∨ j = 6 ∨ j = 23
    · have p := (abs_le.mp (prod_near sph tab i j)).2
      have t : (tp table i j : ℝ) ≤ 7542 * 10 ^ 20 := by exact_mod_cast sep_free i j ij f
      have l := H.lo
      norm_num at p l t ⊢
      linarith
    · push Not at f
      obtain ⟨lt, k⟩ := sep_core i j ⟨ij, h, f⟩
      rw [xc f.1 f.2.1, xc f.2.2.1 f.2.2.2]; exact H.sep _ _ lt k (by simp)

variable {c : ℝ} {X : Fin 26 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.ncard (H : IsX c X) : {p : Fin 26 × Fin 26 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 46 := IsRef.card H id (by decide) (by decide +kernel)
theorem no_contact : ∀ i : Fin 26, ¬ IsRef.In contacts 6 i ∧ ¬ IsRef.In contacts 23 i := by decide
theorem IsX.free (H : IsX c X) : (∀ i, i ≠ 6 → ⟪X 6, X i⟫ < c) ∧ (∀ i, i ≠ 23 → ⟪X 23, X i⟫ < c) :=
  ⟨fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => (no_contact i).1 ((H.pair h.symm (by simp [IsRef.In])).2.mp e),
    fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => (no_contact i).2 ((H.pair h.symm (by simp [IsRef.In])).2.mp e)⟩

/-- the configurations of the theorem have inner products at most `c` -/
theorem IsX.fill (H : IsX c X) {y₁ y₂ : V} (h1 : ‖y₁‖ = 1) (h2 : ‖y₂‖ = 1) (h : ⟪y₁, y₂⟫ ≤ c) (a : ∀ i, i ≠ 6 → i ≠ 23 → ⟪y₁, X i⟫ ≤ c ∧ ⟪y₂, X i⟫ ≤ c) :
    Sep c (fill X y₁ y₂) := by
  have h' : ⟪y₂, y₁⟫ ≤ c := by rwa [real_inner_comm]
  refine ⟨fun i => ?_, fun i j ij => ?_⟩
  · unfold N26.fill; split_ifs
    · exact h1
    · exact h2
    · exact H.sph i
  · unfold N26.fill
    split_ifs with a1 a2 a3 a4 a5 a6 a7 a8
    · exact absurd (a1.trans a2.symm) ij
    · exact h
    · exact (a j a2 a3).1
    · exact h'
    · exact absurd (a4.trans a6.symm) ij
    · exact (a j a5 a6).2
    · rw [real_inner_comm]; exact (a i a1 a4).1
    · rw [real_inner_comm]; exact (a i a1 a4).2
    · exact H.sepc.2 i j ij

theorem _root_.Tammes.Congruent.sep {N : ℕ} {c : ℝ} {X Y : Fin N → V} (h : Congruent Y X) (s : Sep c X) : Sep c Y := by
  obtain ⟨R, σ, e⟩ := h
  refine ⟨fun i => by rw [e, LinearIsometryEquiv.norm_map]; exact s.1 _, fun i j ij => ?_⟩
  rw [e, e, LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)

/-- The theorem follows from the uniqueness of the core: a configuration `Y` with inner products at most `c` agrees with `X` on the core, after an
isometry and a numbering. -/
theorem tammes26_of_unique (u : ∀ (c : ℝ) (X : Fin 26 → V), IsX c X → ∀ Y : Fin 26 → V, Sep c Y →
    ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 26)), ∀ i, i ≠ 6 → i ≠ 23 → R (Y (σ i)) = X i) : Tammes26 := by
  obtain ⟨c, X, H⟩ := exists_X
  refine ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.ncard, H.free.1, H.free.2, fun Y => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨R, σ, e⟩ := u c X H Y s
    have p {i j : Fin 26} (ij : i ≠ j) : ⟪R (Y (σ i)), R (Y (σ j))⟫ ≤ c := by
      rw [LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)
    refine ⟨R (Y (σ 6)), R (Y (σ 23)), by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, p (by decide),
      fun i a b => ?_, R.symm, σ.symm, fun i => ?_⟩
    · rw [← e i a b]; exact ⟨p (Ne.symm a), p (Ne.symm b)⟩
    · have : N26.fill X (R (Y (σ 6))) (R (Y (σ 23))) (σ.symm i) = R (Y i) := by
        unfold N26.fill
        split_ifs with a b
        · rw [← a, Equiv.apply_symm_apply]
        · rw [← b, Equiv.apply_symm_apply]
        · rw [← e _ a b, Equiv.apply_symm_apply]
      rw [this, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y₁, y₂, h1, h2, h, a, cg⟩
    exact cg.sep (H.fill h1 h2 h a)

end N26
#print axioms N26.tammes26_of_unique
