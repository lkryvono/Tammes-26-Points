import Tammes.LocSevenK
import N26.LocData

/-! # The three kernel checks of the local certificate for 26 points (24 points of the core) -/

namespace N26
open Tammes.Loc.K
theorem loc1 : LocData.inst.ok1 = true := by decide +kernel
theorem loc2 : LocData.inst.ok27 LocData.acute = true := by decide +kernel
theorem loc3 : LocData.inst.ok37 LocData.acute = true := by decide +kernel
end N26
