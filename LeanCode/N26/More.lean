import Tammes.DegSat
import Tammes.GeoClique3
import N26.T32
import N26.Base

/-! # 26 points: no vertex of degree at least 9, bounds for the angles of a tile

Written by work/d/next/two/lean.py from the integers of worker X1 (cert/work/x1/third/n26). -/

namespace N26
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a vertex of degree at least 9 -/
def high : TagData := .of [-414, -293, -283, -306] [-28981607, -21627493, -20883220, -22585736] [[0, 34], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 5], [0, 6, 3, 10], [0, 0, 0, 7], [0, 0, 0, 23]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -110696), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36888),
  ((-1000, 0, 0, 242), (-1000, 0, 0, 0), (0, 0, 0, 0), -4345628)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
/-- one evaluation of the packed check proves the tile bounds of a list of rows -/
theorem rows_hold {L : List Row} (h : rowsOK (tbOf 33 T32.rows) L = true) : ∀ r ∈ L, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) h
theorem holds : ∀ r ∈ high.rows1 ++ geoRows, Holds c0 r := rows_hold (by decide +kernel)

variable {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}

theorem lt_high (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 26) : (T.nbr v).card < 9 :=
  lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (lam := 21627493) (mU := 9114918) (m := 9511302) (k0 := 9) (by decide +kernel) H s v

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ h)

theorem cliqueTiles : CliqueTiles c0 (((36888 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((242 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((-4345628 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  have h := geo_ok
  simp only [geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2
theorem cliqueNum : CliqueNumP c0 (((36888 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) := by constructor <;> norm_num [c0]

end N26
#print axioms N26.lt_high
#print axioms N26.cliqueTiles
