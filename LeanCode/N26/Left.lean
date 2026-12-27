import Tammes.GenBlocks
import N26.Maps
import N26.Base

/-! # The 228017 triangulations with 26 vertices that the search leaves (written by work/C/n26/mkall26.py)

Number 0 is the triangulation `N26.faces` of the reference. The others are to be excluded one by one. -/

set_option maxRecDepth 100000
noncomputable section
namespace N26
open Tammes Tammes.Gen

/-- the triangulations 1 to 228016 -/
def left : List (List (Triple 26)) := mapsB 26 HB 1 (nH - 1)
theorem map0 : mapOf 26 (hullB 26 HB 0) = faces := by decide +kernel
theorem all_maps : mapsB 26 HB 0 nH = faces :: left := mapsB_cons map0

end N26
end
