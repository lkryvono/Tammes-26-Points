import N26.Three

/-! # 26 points: every 3-cycle of edges is a tile -/

namespace N26
open Tammes Hull27
variable {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}

/-- no separating triangles -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x :=
  H.cliqueP s (four_le H s) cliqueTiles cliqueNum

end N26
#print axioms N26.clique
