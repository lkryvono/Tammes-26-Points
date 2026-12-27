import N26.B.Maps9

/-! # The list of the triangulations that the search leaves, in blocks of 128 (written by work/C/n26/mkall26.py), Init only

`HB b`: the triangulations `128 b, …, 128 b + 127`. -/

noncomputable section
namespace N26
/-- the number of triangulations; number 0 is the reference -/
abbrev nH : Nat := 228017
/-- the block `b` -/
abbrev HB : Nat → Nat := HB9
end N26
end
