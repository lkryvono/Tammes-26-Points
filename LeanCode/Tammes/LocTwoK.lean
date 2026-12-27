import Tammes.LocHoleK
import Tammes.LocSevenK

/-! # Holes in two passes (Init only)

For 26 points the two hexagons around the free points have a common edge, and the last two diagonals of the core are known only after four others. The passes use the
same instance with other bounds: `one` gives the first diagonals with a small bound, `two` all diagonals; the certificate itself (`D`) needs them only up to `D.pd`. -/

namespace Tammes.Loc.K

/-- the data of the two passes: `E0, M0`: known edges and faces; `p1, d1, G1`, `p2, d2, G2`: bounds (unit `1 / D.q`) and diagonals of the passes; `E1, M1`: known after the first pass -/
structure TwoPass where
  E0 : List (Nat × Nat)
  M0 : List N3
  p1 : Nat
  d1 : Nat
  G1 : List (Nat × Nat)
  E1 : List (Nat × Nat)
  M1 : List N3
  S1 : List Step
  p2 : Nat
  d2 : Nat
  G2 : List (Nat × Nat)
  S2 : List Step

@[reducible] def TwoPass.one (S : TwoPass) (D : Inst) : Inst := { D with p := S.p1, pd := S.d1, Dg := S.G1, E := S.E1, M := S.M1 }
@[reducible] def TwoPass.two (S : TwoPass) (D : Inst) : Inst := { D with p := S.p2, pd := S.d2, Dg := S.G2 }

def Inst.twoOk (D : Inst) (S : TwoPass) : Bool :=
  all (fun f => lt gap (dt D.T f.1 f.2.1 f.2.2)) S.M0 && all (fun f => D.M.elem f && lt gap (dt D.T f.1 f.2.1 f.2.2)) S.M1
    && (S.one D).run S.E0 (S.M0.flatMap Inst.rot) S.S1 && (S.two D).run S.E1 (S.M1.flatMap Inst.rot) S.S2
    && all (fun e => Nat.ble ((S.one D).size e.1 e.2) ((S.two D).size e.1 e.2)) S.E1
    && all (fun e => (has e.1 e.2 S.E1 && Nat.ble ((S.one D).size e.1 e.2) (D.size e.1 e.2)) || Nat.ble ((S.two D).size e.1 e.2) (D.size e.1 e.2)) D.E

end Tammes.Loc.K
