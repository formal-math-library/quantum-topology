import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Circular

/-!
# Noncrossing families of chords

A chord joins two points of a circle.  Whether two chords cross depends only on the cyclic order of
their ends, so the notion is written for the points of any set with a circular order (Mathlib's
`CircularOrder`), such as the circle itself, the corners of a polygon or the points of a line, the
line being closed up at infinity.  A chord is an unordered pair of points.

## Main definitions

* `Published2.NoncrossingChords.IsNoncrossing c`: no two chords of the family `c` have alternating
  ends.
-/

namespace Published2.NoncrossingChords

/-- A family of chords of a circle is **noncrossing** when no two of its chords have alternating
ends: for a chord of the family with the ends `a` and `b` and another one with the ends `x` and `y`
it never happens that `x` lies strictly between `a` and `b` on the way from `a` to `b` around the
circle, and `y` strictly between `b` and `a` on the way on from `b` to `a`.

See more: standard notion (Kreweras, Sur les partitions non croisées d'un cycle, 1972)
See more: cdm-vassiliev-book p.116
Convention: chords may have common ends and may be repeated; such chords do not cross. The circle is any set with a circular order. -/
def IsNoncrossing {ι α : Type*} [CircularOrder α] (c : ι → Sym2 α) : Prop :=
  ∀ i j a b x y, c i = s(a, b) → c j = s(x, y) → sbtw a x b → ¬ sbtw b y a

end Published2.NoncrossingChords
