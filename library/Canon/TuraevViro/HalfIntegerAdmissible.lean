/-
Admissible triples and 6-tuples of half-integer colours at a level.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Defs

/-!
# Admissible triples and 6-tuples of half-integer colours

In the convention in which the colours of the Turaev–Viro state sums at a level `r ≥ 3` are the
half-integers `0, 1/2, 1, …, (r - 2)/2`, the three colours around a triangle have to form an
admissible triple and the six colours on the edges of a tetrahedron an admissible 6-tuple.  (In the
other convention the colours are the integers `0, …, r - 2`, twice these.)

## Main definitions

* `TuraevViro.HalfInteger.IsAdmissibleTriple r i j k`: the triple `(i, j, k)` of rational numbers
  is an admissible triple of colours at the level `r`.
* `TuraevViro.HalfInteger.IsAdmissibleSixTuple r i j k l m n`: the 6-tuple `(i, j, k, l, m, n)` is
  admissible at the level `r`.
-/

namespace TuraevViro

namespace HalfInteger

/-- The triple `(i, j, k)` of rational numbers is an admissible triple of colours at the level
`r`: each of `i`, `j`, `k` lies in the set `I_r = {0, 1/2, 1, …, (r - 2)/2}` of colours, that is,
it is `a / 2` for a natural number `a ≤ r - 2`; the three satisfy the triangle inequalities
`k ≤ i + j`, `i ≤ j + k` and `j ≤ k + i`; the sum `i + j + k` is an integer; and
`i + j + k ≤ r - 2`.

See more: chen-yang-volume-conjectures-rt-tv p.4
See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: the bound `a ≤ r - 2` on a colour `a / 2` is written `a + 2 ≤ r`; the source has `r ≥ 3`, and for smaller `r` the same conditions are kept, so that only `(0, 0, 0)` is admissible at `r = 2` and no triple is for `r ≤ 1`. -/
def IsAdmissibleTriple (r : ℕ) (i j k : ℚ) : Prop :=
  (∃ a b c : ℕ, (a + 2 ≤ r ∧ b + 2 ≤ r ∧ c + 2 ≤ r) ∧ i = a / 2 ∧ j = b / 2 ∧ k = c / 2) ∧
    (k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i) ∧ (∃ s : ℤ, i + j + k = s) ∧ i + j + k ≤ r - 2

/-- The 6-tuple `(i, j, k, l, m, n)` of rational numbers is an admissible 6-tuple of colours at
the level `r`: each of the four triples `(i, j, k)`, `(j, l, n)`, `(i, m, n)` and `(k, l, m)` is an
admissible triple of colours at the level `r`; in particular the six entries lie in
`I_r = {0, 1/2, 1, …, (r - 2)/2}`.  These are the triples of colours on the four faces of a
tetrahedron whose edges carry `i, j, k` around one face and `l, m, n` on the edges opposite to
those of `i, j, k`.

See more: chen-yang-volume-conjectures-rt-tv p.4
See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: the source has `r ≥ 3`; for smaller `r` the same conditions are kept, as for triples. -/
def IsAdmissibleSixTuple (r : ℕ) (i j k l m n : ℚ) : Prop :=
  IsAdmissibleTriple r i j k ∧ IsAdmissibleTriple r j l n ∧ IsAdmissibleTriple r i m n ∧
    IsAdmissibleTriple r k l m

end HalfInteger

end TuraevViro
