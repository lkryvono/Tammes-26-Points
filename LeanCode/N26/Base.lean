import Tammes.MainHull
import Tammes.RefCase
import N26.Statement

/-! # 26 points: the constants that all parts use

The number `c0`, the triangulation of the hull of the reference (positively oriented, in the numbering of the table) and its edges in the core. The points number 6 and 23 are free.
Written by work/d/next/first26.py from the table of N26/Statement.lean. -/

namespace N26
open Tammes

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 754279 / 1000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num
theorem c_le_c0 {c : ℝ} (h : c ≤ 754278177120142 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- the 48 triangles of the hull of the reference; the points number 6 and 23 are free -/
def faces : List (Triple 26) := [(0, 1, 13), (0, 2, 1), (0, 12, 14), (0, 13, 12), (0, 14, 2), (1, 2, 18), (1, 8, 13), (1, 16, 8), (1, 18, 25), (1, 25, 16),
  (2, 10, 18), (2, 14, 21), (2, 21, 10), (3, 16, 25), (3, 17, 23), (3, 20, 17), (3, 23, 24), (3, 24, 16), (3, 25, 20), (4, 6, 19),
  (4, 8, 24), (4, 15, 6), (4, 19, 8), (4, 23, 15), (4, 24, 23), (5, 10, 22), (5, 11, 17), (5, 17, 20), (5, 18, 10), (5, 20, 18),
  (5, 22, 11), (6, 7, 9), (6, 9, 12), (6, 12, 19), (6, 15, 7), (7, 11, 22), (7, 15, 11), (7, 21, 9), (7, 22, 21), (8, 16, 24),
  (8, 19, 13), (9, 14, 12), (9, 21, 14), (10, 21, 22), (11, 15, 23), (11, 23, 17), (12, 13, 19), (18, 20, 25)]

/-- the 60 edges of the hull between points of the core (12 more edges contain a free point) -/
def edges : List (Fin 26 × Fin 26) := [(0, 1), (0, 2), (0, 12), (0, 13), (0, 14), (1, 2), (1, 8), (1, 13), (1, 16), (1, 18), (1, 25), (2, 10), (2, 14), (2, 18), (2, 21), (3, 16), (3, 17), (3, 20),
  (3, 24), (3, 25), (4, 8), (4, 15), (4, 19), (4, 24), (5, 10), (5, 11), (5, 17), (5, 18), (5, 20), (5, 22), (7, 9), (7, 11), (7, 15), (7, 21), (7, 22), (8, 13),
  (8, 16), (8, 19), (8, 24), (9, 12), (9, 14), (9, 21), (10, 18), (10, 21), (10, 22), (11, 15), (11, 17), (11, 22), (12, 13), (12, 14), (12, 19), (13, 19), (14, 21), (16, 24),
  (16, 25), (17, 20), (18, 20), (18, 25), (20, 25), (21, 22)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 26) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

end N26
