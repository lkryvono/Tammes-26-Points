import N26.Star.Rows
import N26.Star.OppH
import N26.Opp
import Tammes.StarPrice4
import N26.Star.C00
import N26.Star.C01
import N26.Star.C02
import N26.Star.C03
import N26.Star.C04
import N26.Star.C05
import N26.Star.C06
import N26.Star.C07
import N26.Star.C08
import N26.Star.C09
import N26.Star.C10
import N26.Star.C11
import N26.Star.C12
import N26.Star.C13
import N26.Star.C14
import N26.Star.C15
import N26.Star.C16
import N26.Star.C17
import N26.Star.C18
import N26.Star.C19
import N26.Star.C20
import N26.Star.C21
import N26.Star.C22
import N26.Star.C23
import N26.Star.C24
import N26.Star.C25
import N26.Star.C26
import N26.Star.C27
import N26.Star.C28
import N26.Star.C29
import N26.Star.C30
import N26.Star.C31
import N26.Star.C32
import N26.Star.C33
import N26.Star.C34
import N26.Star.C35
import N26.Star.C36
import N26.Star.C37
import N26.Star.C38
import N26.Star.C39
import N26.Star.C40
import N26.Star.C41
import N26.Star.C42
import N26.Star.C43
import N26.Star.C44
import N26.Star.C45
import N26.Star.C46
import N26.Star.C47
import N26.Star.C48
import N26.Star.C49
import N26.Star.C50
import N26.Star.C51
import N26.Star.C52
import N26.Star.C54
import N26.Star.C55
import N26.Star.C56
import N26.Star.C57
import N26.Star.C58
import N26.Star.C59
import N26.Star.C60
import N26.Star.C61
import N26.Star.C65
import N26.Star.C66
import N26.Star.C67
import N26.Star.C68
import N26.Star.C69
import N26.Star.C70
import N26.Star.C74
import N26.Star.C75
import N26.Star.C76

/-! # The prices of the stars for 26 points (written by work/face/star/genglue.py)

For each class of numbers of degrees that is searched, `N26.Star.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N26/Star/T<i>.lean are prices of stars (`StarsP`) for every hull.
`X1`: prices with parts of neighbouring stars (data of X4), `X2`, `X3`: shares of the tiles (data of X1). `none`: the prices exclude the other classes. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N26
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK

theorem geo (Y : Fin 26 → V) (T : Atlas 26) (R g : Fin 26 → Fin 26 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

namespace Star
theorem prices2 (T : Atlas 26) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact Opp.prices H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 26) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (OppH.prices H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C00.X1 [0, 12, 14, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C00.X2 [0, 12, 14, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C00.X3 [0, 12, 14, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C01.X1 [0, 13, 12, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C01.X2 [0, 13, 12, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C01.X3 [0, 13, 12, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C02.X1 [0, 14, 10, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C02.X2 [0, 14, 10, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C02.X3 [0, 14, 10, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C03.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C03.X1 [0, 15, 8, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C03.fin C03.words
theorem C03.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C03.X2 [0, 15, 8, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C03.sy2 C03.fc2 C03.sc2 (by decide +kernel)
theorem C03.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C03.X3 [0, 15, 8, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C03.sy3 C03.fc3 C03.sc3 (by decide +kernel)
theorem C04.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C04.X1 [0, 16, 6, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C04.fin C04.words
theorem C04.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C04.X2 [0, 16, 6, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C04.sy2 C04.fc2 C04.sc2 (by decide +kernel)
theorem C04.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C04.X3 [0, 16, 6, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C04.sy3 C04.fc3 C04.sc3 (by decide +kernel)
theorem C05.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C05.X1 [0, 17, 4, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C05.fin C05.words
theorem C05.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C05.X2 [0, 17, 4, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C05.sy2 C05.fc2 C05.sc2 (by decide +kernel)
theorem C05.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C05.X3 [0, 17, 4, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C05.sy3 C05.fc3 C05.sc3 (by decide +kernel)
theorem C06.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C06.X1 [0, 18, 2, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C06.fin C06.words
theorem C06.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C06.X2 [0, 18, 2, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C06.sy2 C06.fc2 C06.sc2 (by decide +kernel)
theorem C06.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C06.X3 [0, 18, 2, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C06.sy3 C06.fc3 C06.sc3 (by decide +kernel)
theorem C07.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C07.X1 [0, 19, 0, 7] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C07.fin C07.words
theorem C07.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C07.X2 [0, 19, 0, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C07.sy2 C07.fc2 C07.sc2 (by decide +kernel)
theorem C07.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C07.X3 [0, 19, 0, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C07.sy3 C07.fc3 C07.sc3 (by decide +kernel)
theorem C08.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C08.X1 [1, 10, 15, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C08.fin C08.words
theorem C08.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C08.X2 [1, 10, 15, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C08.sy2 C08.fc2 C08.sc2 (by decide +kernel)
theorem C08.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C08.X3 [1, 10, 15, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C08.sy3 C08.fc3 C08.sc3 (by decide +kernel)
theorem C09.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C09.X1 [1, 11, 13, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C09.fin C09.words
theorem C09.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C09.X2 [1, 11, 13, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C09.sy2 C09.fc2 C09.sc2 (by decide +kernel)
theorem C09.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C09.X3 [1, 11, 13, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C09.sy3 C09.fc3 C09.sc3 (by decide +kernel)
theorem C10.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C10.X1 [1, 12, 11, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C10.fin C10.words
theorem C10.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C10.X2 [1, 12, 11, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C10.sy2 C10.fc2 C10.sc2 (by decide +kernel)
theorem C10.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C10.X3 [1, 12, 11, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C10.sy3 C10.fc3 C10.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C11.X1 [1, 13, 9, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C11.X2 [1, 13, 9, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C11.X3 [1, 13, 9, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)
theorem C12.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C12.X1 [1, 14, 7, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C12.fin C12.words
theorem C12.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C12.X2 [1, 14, 7, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C12.sy2 C12.fc2 C12.sc2 (by decide +kernel)
theorem C12.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C12.X3 [1, 14, 7, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C12.sy3 C12.fc3 C12.sc3 (by decide +kernel)
theorem C13.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C13.X1 [1, 15, 5, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C13.fin C13.words
theorem C13.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C13.X2 [1, 15, 5, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C13.sy2 C13.fc2 C13.sc2 (by decide +kernel)
theorem C13.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C13.X3 [1, 15, 5, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C13.sy3 C13.fc3 C13.sc3 (by decide +kernel)
theorem C14.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C14.X1 [1, 16, 3, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C14.fin C14.words
theorem C14.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C14.X2 [1, 16, 3, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C14.sy2 C14.fc2 C14.sc2 (by decide +kernel)
theorem C14.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C14.X3 [1, 16, 3, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C14.sy3 C14.fc3 C14.sc3 (by decide +kernel)
theorem C15.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C15.X1 [1, 17, 1, 7] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C15.fin C15.words
theorem C15.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C15.X2 [1, 17, 1, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C15.sy2 C15.fc2 C15.sc2 (by decide +kernel)
theorem C15.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C15.X3 [1, 17, 1, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C15.sy3 C15.fc3 C15.sc3 (by decide +kernel)
theorem C16.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C16.X1 [2, 8, 16, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C16.fin C16.words
theorem C16.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C16.X2 [2, 8, 16, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C16.sy2 C16.fc2 C16.sc2 (by decide +kernel)
theorem C16.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C16.X3 [2, 8, 16, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C16.sy3 C16.fc3 C16.sc3 (by decide +kernel)
theorem C17.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C17.X1 [2, 9, 14, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C17.fin C17.words
theorem C17.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C17.X2 [2, 9, 14, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C17.sy2 C17.fc2 C17.sc2 (by decide +kernel)
theorem C17.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C17.X3 [2, 9, 14, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C17.sy3 C17.fc3 C17.sc3 (by decide +kernel)
theorem C18.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C18.X1 [2, 10, 12, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C18.fin C18.words
theorem C18.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C18.X2 [2, 10, 12, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C18.sy2 C18.fc2 C18.sc2 (by decide +kernel)
theorem C18.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C18.X3 [2, 10, 12, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C18.sy3 C18.fc3 C18.sc3 (by decide +kernel)
theorem C19.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C19.X1 [2, 11, 10, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C19.fin C19.words
theorem C19.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C19.X2 [2, 11, 10, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C19.sy2 C19.fc2 C19.sc2 (by decide +kernel)
theorem C19.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C19.X3 [2, 11, 10, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C19.sy3 C19.fc3 C19.sc3 (by decide +kernel)
theorem C20.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C20.X1 [2, 12, 8, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C20.fin C20.words
theorem C20.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C20.X2 [2, 12, 8, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C20.sy2 C20.fc2 C20.sc2 (by decide +kernel)
theorem C20.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C20.X3 [2, 12, 8, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C20.sy3 C20.fc3 C20.sc3 (by decide +kernel)
theorem C21.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C21.X1 [2, 13, 6, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C21.fin C21.words
theorem C21.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C21.X2 [2, 13, 6, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C21.sy2 C21.fc2 C21.sc2 (by decide +kernel)
theorem C21.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C21.X3 [2, 13, 6, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C21.sy3 C21.fc3 C21.sc3 (by decide +kernel)
theorem C22.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C22.X1 [2, 14, 4, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C22.fin C22.words
theorem C22.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C22.X2 [2, 14, 4, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C22.sy2 C22.fc2 C22.sc2 (by decide +kernel)
theorem C22.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C22.X3 [2, 14, 4, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C22.sy3 C22.fc3 C22.sc3 (by decide +kernel)
theorem C23.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C23.X1 [2, 15, 2, 7] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C23.fin C23.words
theorem C23.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C23.X2 [2, 15, 2, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C23.sy2 C23.fc2 C23.sc2 (by decide +kernel)
theorem C23.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C23.X3 [2, 15, 2, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C23.sy3 C23.fc3 C23.sc3 (by decide +kernel)
theorem C25.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C25.X1 [3, 6, 17, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C25.fin C25.words
theorem C25.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C25.X2 [3, 6, 17, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C25.sy2 C25.fc2 C25.sc2 (by decide +kernel)
theorem C25.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C25.X3 [3, 6, 17, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C25.sy3 C25.fc3 C25.sc3 (by decide +kernel)
theorem C26.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C26.X1 [3, 7, 15, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C26.fin C26.words
theorem C26.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C26.X2 [3, 7, 15, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C26.sy2 C26.fc2 C26.sc2 (by decide +kernel)
theorem C26.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C26.X3 [3, 7, 15, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C26.sy3 C26.fc3 C26.sc3 (by decide +kernel)
theorem C27.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C27.X1 [3, 8, 13, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C27.fin C27.words
theorem C27.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C27.X2 [3, 8, 13, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C27.sy2 C27.fc2 C27.sc2 (by decide +kernel)
theorem C27.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C27.X3 [3, 8, 13, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C27.sy3 C27.fc3 C27.sc3 (by decide +kernel)
theorem C28.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C28.X1 [3, 9, 11, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C28.fin C28.words
theorem C28.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C28.X2 [3, 9, 11, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C28.sy2 C28.fc2 C28.sc2 (by decide +kernel)
theorem C28.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C28.X3 [3, 9, 11, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C28.sy3 C28.fc3 C28.sc3 (by decide +kernel)
theorem C29.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C29.X1 [3, 10, 9, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C29.fin C29.words
theorem C29.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C29.X2 [3, 10, 9, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C29.sy2 C29.fc2 C29.sc2 (by decide +kernel)
theorem C29.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C29.X3 [3, 10, 9, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C29.sy3 C29.fc3 C29.sc3 (by decide +kernel)
theorem C30.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C30.X1 [3, 11, 7, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C30.fin C30.words
theorem C30.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C30.X2 [3, 11, 7, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C30.sy2 C30.fc2 C30.sc2 (by decide +kernel)
theorem C30.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C30.X3 [3, 11, 7, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C30.sy3 C30.fc3 C30.sc3 (by decide +kernel)
theorem C31.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C31.X1 [3, 12, 5, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C31.fin C31.words
theorem C31.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C31.X2 [3, 12, 5, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C31.sy2 C31.fc2 C31.sc2 (by decide +kernel)
theorem C31.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C31.X3 [3, 12, 5, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C31.sy3 C31.fc3 C31.sc3 (by decide +kernel)
theorem C32.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C32.X1 [3, 13, 3, 7] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C32.fin C32.words
theorem C32.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C32.X2 [3, 13, 3, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C32.sy2 C32.fc2 C32.sc2 (by decide +kernel)
theorem C32.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C32.X3 [3, 13, 3, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C32.sy3 C32.fc3 C32.sc3 (by decide +kernel)
theorem C34.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C34.X1 [4, 4, 18, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C34.fin C34.words
theorem C34.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C34.X2 [4, 4, 18, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C34.sy2 C34.fc2 C34.sc2 (by decide +kernel)
theorem C34.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C34.X3 [4, 4, 18, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C34.sy3 C34.fc3 C34.sc3 (by decide +kernel)
theorem C35.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C35.X1 [4, 5, 16, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C35.fin C35.words
theorem C35.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C35.X2 [4, 5, 16, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C35.sy2 C35.fc2 C35.sc2 (by decide +kernel)
theorem C35.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C35.X3 [4, 5, 16, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C35.sy3 C35.fc3 C35.sc3 (by decide +kernel)
theorem C36.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C36.X1 [4, 6, 14, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C36.fin C36.words
theorem C36.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C36.X2 [4, 6, 14, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C36.sy2 C36.fc2 C36.sc2 (by decide +kernel)
theorem C36.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C36.X3 [4, 6, 14, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C36.sy3 C36.fc3 C36.sc3 (by decide +kernel)
theorem C37.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C37.X1 [4, 7, 12, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C37.fin C37.words
theorem C37.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C37.X2 [4, 7, 12, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C37.sy2 C37.fc2 C37.sc2 (by decide +kernel)
theorem C37.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C37.X3 [4, 7, 12, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C37.sy3 C37.fc3 C37.sc3 (by decide +kernel)
theorem C38.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C38.X1 [4, 8, 10, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C38.fin C38.words
theorem C38.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C38.X2 [4, 8, 10, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C38.sy2 C38.fc2 C38.sc2 (by decide +kernel)
theorem C38.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C38.X3 [4, 8, 10, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C38.sy3 C38.fc3 C38.sc3 (by decide +kernel)
theorem C39.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C39.X1 [4, 9, 8, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C39.fin C39.words
theorem C39.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C39.X2 [4, 9, 8, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C39.sy2 C39.fc2 C39.sc2 (by decide +kernel)
theorem C39.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C39.X3 [4, 9, 8, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C39.sy3 C39.fc3 C39.sc3 (by decide +kernel)
theorem C40.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C40.X1 [4, 10, 6, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C40.fin C40.words
theorem C40.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C40.X2 [4, 10, 6, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C40.sy2 C40.fc2 C40.sc2 (by decide +kernel)
theorem C40.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C40.X3 [4, 10, 6, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C40.sy3 C40.fc3 C40.sc3 (by decide +kernel)
theorem C41.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C41.X1 [4, 11, 4, 7] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C41.fin C41.words
theorem C41.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C41.X2 [4, 11, 4, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C41.sy2 C41.fc2 C41.sc2 (by decide +kernel)
theorem C41.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C41.X3 [4, 11, 4, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C41.sy3 C41.fc3 C41.sc3 (by decide +kernel)
theorem C44.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C44.X1 [5, 2, 19, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C44.fin C44.words
theorem C44.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C44.X2 [5, 2, 19, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C44.sy2 C44.fc2 C44.sc2 (by decide +kernel)
theorem C44.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C44.X3 [5, 2, 19, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C44.sy3 C44.fc3 C44.sc3 (by decide +kernel)
theorem C45.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C45.X1 [5, 3, 17, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C45.fin C45.words
theorem C45.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C45.X2 [5, 3, 17, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C45.sy2 C45.fc2 C45.sc2 (by decide +kernel)
theorem C45.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C45.X3 [5, 3, 17, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C45.sy3 C45.fc3 C45.sc3 (by decide +kernel)
theorem C46.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C46.X1 [5, 4, 15, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C46.fin C46.words
theorem C46.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C46.X2 [5, 4, 15, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C46.sy2 C46.fc2 C46.sc2 (by decide +kernel)
theorem C46.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C46.X3 [5, 4, 15, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C46.sy3 C46.fc3 C46.sc3 (by decide +kernel)
theorem C47.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C47.X1 [5, 5, 13, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C47.fin C47.words
theorem C47.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C47.X2 [5, 5, 13, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C47.sy2 C47.fc2 C47.sc2 (by decide +kernel)
theorem C47.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C47.X3 [5, 5, 13, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C47.sy3 C47.fc3 C47.sc3 (by decide +kernel)
theorem C48.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C48.X1 [5, 6, 11, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C48.fin C48.words
theorem C48.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C48.X2 [5, 6, 11, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C48.sy2 C48.fc2 C48.sc2 (by decide +kernel)
theorem C48.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C48.X3 [5, 6, 11, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C48.sy3 C48.fc3 C48.sc3 (by decide +kernel)
theorem C49.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C49.X1 [5, 7, 9, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C49.fin C49.words
theorem C49.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C49.X2 [5, 7, 9, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C49.sy2 C49.fc2 C49.sc2 (by decide +kernel)
theorem C49.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C49.X3 [5, 7, 9, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C49.sy3 C49.fc3 C49.sc3 (by decide +kernel)
theorem C50.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C50.X1 [5, 8, 7, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C50.fin C50.words
theorem C50.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C50.X2 [5, 8, 7, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C50.sy2 C50.fc2 C50.sc2 (by decide +kernel)
theorem C50.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C50.X3 [5, 8, 7, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C50.sy3 C50.fc3 C50.sc3 (by decide +kernel)
theorem C51.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C51.X1 [5, 9, 5, 7] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C51.fin C51.words
theorem C51.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C51.X2 [5, 9, 5, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C51.sy2 C51.fc2 C51.sc2 (by decide +kernel)
theorem C51.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C51.X3 [5, 9, 5, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C51.sy3 C51.fc3 C51.sc3 (by decide +kernel)
theorem C55.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C55.X1 [6, 1, 18, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C55.fin C55.words
theorem C55.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C55.X2 [6, 1, 18, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C55.sy2 C55.fc2 C55.sc2 (by decide +kernel)
theorem C55.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C55.X3 [6, 1, 18, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C55.sy3 C55.fc3 C55.sc3 (by decide +kernel)
theorem C56.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C56.X1 [6, 2, 16, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C56.fin C56.words
theorem C56.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C56.X2 [6, 2, 16, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C56.sy2 C56.fc2 C56.sc2 (by decide +kernel)
theorem C56.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C56.X3 [6, 2, 16, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C56.sy3 C56.fc3 C56.sc3 (by decide +kernel)
theorem C57.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C57.X1 [6, 3, 14, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C57.fin C57.words
theorem C57.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C57.X2 [6, 3, 14, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C57.sy2 C57.fc2 C57.sc2 (by decide +kernel)
theorem C57.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C57.X3 [6, 3, 14, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C57.sy3 C57.fc3 C57.sc3 (by decide +kernel)
theorem C58.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C58.X1 [6, 4, 12, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C58.fin C58.words
theorem C58.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C58.X2 [6, 4, 12, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C58.sy2 C58.fc2 C58.sc2 (by decide +kernel)
theorem C58.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C58.X3 [6, 4, 12, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C58.sy3 C58.fc3 C58.sc3 (by decide +kernel)
theorem C59.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C59.X1 [6, 5, 10, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C59.fin C59.words
theorem C59.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C59.X2 [6, 5, 10, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C59.sy2 C59.fc2 C59.sc2 (by decide +kernel)
theorem C59.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C59.X3 [6, 5, 10, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C59.sy3 C59.fc3 C59.sc3 (by decide +kernel)
theorem C60.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C60.X1 [6, 6, 8, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C60.fin C60.words
theorem C60.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C60.X2 [6, 6, 8, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C60.sy2 C60.fc2 C60.sc2 (by decide +kernel)
theorem C60.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C60.X3 [6, 6, 8, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C60.sy3 C60.fc3 C60.sc3 (by decide +kernel)
theorem C61.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C61.X1 [6, 7, 6, 7] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C61.fin C61.words
theorem C61.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C61.X2 [6, 7, 6, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C61.sy2 C61.fc2 C61.sc2 (by decide +kernel)
theorem C61.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C61.X3 [6, 7, 6, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C61.sy3 C61.fc3 C61.sc3 (by decide +kernel)
theorem C66.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C66.X1 [7, 1, 15, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C66.fin C66.words
theorem C66.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C66.X2 [7, 1, 15, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C66.sy2 C66.fc2 C66.sc2 (by decide +kernel)
theorem C66.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C66.X3 [7, 1, 15, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C66.sy3 C66.fc3 C66.sc3 (by decide +kernel)
theorem C67.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C67.X1 [7, 2, 13, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C67.fin C67.words
theorem C67.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C67.X2 [7, 2, 13, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C67.sy2 C67.fc2 C67.sc2 (by decide +kernel)
theorem C67.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C67.X3 [7, 2, 13, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C67.sy3 C67.fc3 C67.sc3 (by decide +kernel)
theorem C68.s1 : StarsP (Tammes.Star.Geo (nv := 26) c0) C68.X1 [7, 3, 11, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C68.fin C68.words
theorem C68.s2 : StarsP (Tammes.Star.Geo (nv := 26) c0) C68.X2 [7, 3, 11, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C68.sy2 C68.fc2 C68.sc2 (by decide +kernel)
theorem C68.s3 : StarsP (Tammes.Star.Geo (nv := 26) c0) C68.X3 [7, 3, 11, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C68.sy3 C68.fc3 C68.sc3 (by decide +kernel)
end Star

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 14, 0], [0, 13, 12, 1], [0, 14, 10, 2], [0, 15, 8, 3], [0, 16, 6, 4], [0, 17, 4, 5], [0, 18, 2, 6], [0, 19, 0, 7], [1, 10, 15, 0], [1, 11, 13, 1], [1, 12, 11, 2], [1, 13, 9, 3], [1, 14, 7, 4], [1, 15, 5, 5], [1, 16, 3, 6], [1, 17, 1, 7], [2, 8, 16, 0], [2, 9, 14, 1], [2, 10, 12, 2], [2, 11, 10, 3], [2, 12, 8, 4], [2, 13, 6, 5], [2, 14, 4, 6], [2, 15, 2, 7], [3, 6, 17, 0], [3, 7, 15, 1], [3, 8, 13, 2], [3, 9, 11, 3], [3, 10, 9, 4], [3, 11, 7, 5], [3, 12, 5, 6], [3, 13, 3, 7], [4, 4, 18, 0], [4, 5, 16, 1], [4, 6, 14, 2], [4, 7, 12, 3], [4, 8, 10, 4], [4, 9, 8, 5], [4, 10, 6, 6], [4, 11, 4, 7], [5, 2, 19, 0], [5, 3, 17, 1], [5, 4, 15, 2], [5, 5, 13, 3], [5, 6, 11, 4], [5, 7, 9, 5], [5, 8, 7, 6], [5, 9, 5, 7], [6, 1, 18, 1], [6, 2, 16, 2], [6, 3, 14, 3], [6, 4, 12, 4], [6, 5, 10, 5], [6, 6, 8, 6], [6, 7, 6, 7], [7, 1, 15, 3], [7, 2, 13, 4], [7, 3, 11, 5]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[2, 16, 0, 8], [3, 14, 1, 8], [4, 12, 2, 8], [4, 13, 0, 9], [5, 10, 3, 8], [5, 11, 1, 9], [6, 0, 20, 0], [6, 8, 4, 8], [6, 9, 2, 9], [6, 10, 0, 10], [7, 0, 17, 2], [7, 4, 9, 6], [7, 5, 7, 7], [7, 6, 5, 8], [7, 7, 3, 9], [7, 8, 1, 10], [8, 0, 14, 4], [8, 1, 12, 5], [8, 2, 10, 6], [8, 3, 8, 7], [8, 4, 6, 8], [8, 5, 4, 9], [8, 6, 2, 10], [8, 7, 0, 11], [9, 0, 11, 6], [9, 1, 9, 7], [9, 2, 7, 8], [9, 3, 5, 9], [9, 4, 3, 10], [9, 5, 1, 11], [10, 0, 8, 8], [10, 1, 6, 9], [10, 2, 4, 10], [10, 3, 2, 11], [10, 4, 0, 12], [11, 0, 5, 10], [11, 1, 3, 11], [11, 2, 1, 12], [12, 0, 2, 12], [12, 1, 0, 13]]

theorem classes_all : ∀ a b c d, a + b + c + d = 26 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 12 := by omega
  have hd : d ≤ 13 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 26 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide

/-- the prices of the stars exclude the other classes -/
theorem none : ∀ N ∈ rest, ∀ T : Atlas 26, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C24.fin rfl Star.C24.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C33.fin rfl Star.C33.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C42.fin rfl Star.C42.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C43.fin rfl Star.C43.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C52.fin rfl Star.C52.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 310612464) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C54.fin rfl Star.C54.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 391967647) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 92350544) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C65.fin rfl Star.C65.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C69.fin rfl Star.C69.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C70.fin rfl Star.C70.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 173705726) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C74.fin rfl Star.C74.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C75.fin rfl Star.C75.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C76.fin rfl Star.C76.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 255060909) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 336416092) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 36798988) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G

end N26
end
