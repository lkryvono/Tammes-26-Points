import N26.Link444
import N26.Link555f
import N26.Link566f
import N26.Link577f
import N26.Link666f
import N26.Link677f
import N26.Link777f
import N26.Link778f
import N26.Two33_0

/-! # 26 points: all degrees are at least 4

Not two vertices of degree 3 (N26/Two33_0.lean), and no triple of degrees around one (N26/Link*.lean). -/

namespace N26
open Tammes Hull27

def links : List (LinkData × List (ℕ × ℕ × ℕ)) := [(link444, words444), (link555f, words555f), (link566f, words566f), (link577f, words577f), (link666f, words666f), (link677f, words677f), (link777f, words777f), (link778f, words778f)]
theorem links_rows : ∀ d ∈ links, ∀ r ∈ d.1.rows, Holds c0 r := by
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨link444_rows, link555f_rows, link566f_rows, link577f_rows, link666f_rows, link677f_rows, link777f_rows, link778f_rows⟩
theorem links_num : ∀ d ∈ links, d.1.Pre ∧ d.1.lo = 4 ∧ d.1.hi = 8 ∧ ∀ k ∈ d.2, d.1.Num 26 (LinkData.kf k.1 k.2.1 k.2.2) := by
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨link444_num, link555f_num, link566f_num, link577f_num, link666f_num, link677f_num, link777f_num, link778f_num⟩
/-- the triples with the information whether the 3-cycles are used -/
def triples3 : List (Bool × List (ℕ × ℕ × ℕ)) := [(false, words444), (true, words555f), (true, words566f), (true, words577f), (true, words666f), (true, words677f), (true, words777f), (true, words778f)]
theorem cov3b : ((List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun c => (decide (a < 4) || decide (b < a) || decide (c < b)) ||
    triples3.any fun d => d.2.elem (a, b, c) && (!d.1 || decide (5 ≤ a))) = true := by decide +kernel
theorem cov3 (a : ℕ) (a1 : a ≤ 8) (a2 : 4 ≤ a) (b : ℕ) (b1 : b ≤ 8) (b2 : a ≤ b) (c : ℕ) (c1 : c ≤ 8) (c2 : b ≤ c) : ∃ d ∈ triples3, (a, b, c) ∈ d.2 ∧ (d.1 = true → 5 ≤ a) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cov3b a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem] at h
  rcases h with h | ⟨d, hd, h1, h2⟩
  · omega
  · refine ⟨d, hd, h1, fun e => ?_⟩
    rcases h2 with h2 | h2
    · rw [e] at h2; cases h2
    · exact h2
theorem cov : ∀ a ≤ 8, 4 ≤ a → ∀ b ≤ 8, a ≤ b → ∀ c ≤ 8, b ≤ c → ∃ d ∈ links, (a, b, c) ∈ d.2 ∧ (d.1.full = true → 5 ≤ a) := fun a a1 a2 b b1 b2 c c1 c2 => by
  obtain ⟨d, hd, h⟩ := cov3 a a1 a2 b b1 b2 c c1 c2
  have e : triples3 = links.map fun d => (d.1.full, d.2) := rfl
  rw [e] at hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  exact ⟨x, hx, h⟩

variable {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 26) : (T.nbr v).card ≤ 8 := Nat.lt_succ_iff.mp (lt_high H s v)

theorem one_three (H : IsHull T c0 Y R g) (s : Sep c0 Y) (a b : Fin 26) (ha : (T.nbr a).card = 3) (hb : (T.nbr b).card = 3) : a = b :=
  two33_0.one_three c0_lt_one (by norm_num) two33_0_rows two33_0_num ⟨rfl, rfl, rfl, rfl⟩ H s (le_eight H s) a b ha hb

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 26) : 4 ≤ (T.nbr v).card := by
  have a := LinkData.no_three c0_lt_one (by norm_num) links links_rows links_num cov cliqueTiles cliqueNum H s (le_eight H s) (one_three H s) v
  have := H.reg.degree v
  omega

end N26
#print axioms N26.four_le
