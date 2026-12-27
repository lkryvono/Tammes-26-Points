import N26.Near
import N26.Left
import N26.Left8
import N26.COut
import N26.CE

/-! # 26 points: what is open after the certificates (worker D)

The certificates exclude the triangulations of `left` and `left8`, the triangulation of the reference leads to its core. Open are only the two searches; "no 27 points" is the theorem
for 27 points. -/

namespace N26
open Tammes Hull27

theorem tammes26_searches (h27 : N27.Tammes27) (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) : Tammes26 :=
  tammes26_rest h27 search search8 (Ends.cons near (.of_out out)) (.of_out outE)

end N26
#print axioms N26.tammes26_searches
