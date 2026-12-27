import N26.Ends
import N26.KB0
import N26.Final

/-! # 26 points: the triangulation of the reference leads to its core (worker D)

The tree of boxes `into0` (worker F, from worker X3's tree) ends in boxes of N26/Ends.lean. -/

namespace N26
open Tammes Tammes.CertK

theorem faces0 : triples 26 K0.F = faces := by decide +kernel
theorem near (c : ℝ) (X : Fin 26 → V) (hX : IsX c X) : SEnd c0 c faces (Core X) := near_of K0.root (faces0 ▸ into0) (by decide +kernel) c X hX

end N26
#print axioms N26.near
