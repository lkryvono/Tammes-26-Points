import N26.Last
import N26.B.All
import N26.B.Search8
import N27.Proof

/-! # 26 points: the theorem

`tammes26_searches` (N26/Last.lean) contains everything except the two searches; `search` (N26/B/All.lean) and `search8` (N26/B/Search8.lean) are these. "No 27 points with the
distance of the reference" follows from the theorem for 27 points. -/

namespace N26

/-- **Tammes' problem for 26 points** -/
theorem tammes26 : Tammes26 := tammes26_searches N27.tammes27 search search8

end N26
#print axioms N26.tammes26
