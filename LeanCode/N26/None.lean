import Tammes.NoneUp
import N26.Base
import N27.Statement

/-! # 26 points: no 27 points at this cutoff, from the theorem for 27 points -/

namespace N26
open Tammes

theorem none27 (h : N27.Tammes27) : SNone 27 c0 := by
  obtain ⟨c, X, lo, -, -, -, n, u⟩ := h
  exact none_of_unique (m := 51) n u (lt_of_lt_of_le (by unfold c0; norm_num) lo)

end N26
#print axioms N26.none27
