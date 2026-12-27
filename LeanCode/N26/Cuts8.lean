import Tammes.BigEightC
import N26.CG16
import N26.CG32
import N26.Base

/-! # The cuts of the search of 26 from a vertex of degree 8 are sound (worker E) -/

noncomputable section
namespace N26
open Tammes Tammes.Big.C Hull27.Atlas

/-- the test ANGLE with the grids of 16 and 32 parts -/
abbrev K8 : List ℕ → ℕ → Bool := cutK8 26 CG16.G CG32.G

theorem nocuts8 {T : Hull27.Atlas 26} {h : Fin 26} (I : Tammes.Star.Geo c0 T) (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    Tammes.Big.W.NoCut K8 T ∧ Tammes.Big.W.NoCut K8 (Tammes.Wide.flip T) :=
  Tammes.Big.C.nocuts8 (by norm_num) (by norm_num) CG16.ok CG32.ok I h8 reg
end N26
end
