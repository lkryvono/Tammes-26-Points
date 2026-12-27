import Tammes.GenBlocks
import N26.B.MapsE4
import N26.Base

/-! # The 29067 triangulations with 26 vertices that the search from a vertex of degree 8 leaves (written by work/C/n26/mkall26.py) -/

noncomputable section
namespace N26
open Tammes Tammes.Gen
/-- the number of triangulations with a vertex of degree 8 -/
abbrev nH8 : Nat := 29067
/-- the block `b` -/
abbrev HB8 : Nat → Nat := HBe4
/-- the triangulations with a vertex of degree 8 -/
def left8 : List (List (Triple 26)) := mapsB 26 HB8 0 nH8
end N26
end
