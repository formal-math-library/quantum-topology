/-
The bigon as two bigons glued along an edge of each.
-/
import Canon.Skein.Bigon

/-!
# Two bigons glued to a bigon

Two copies of the bigon, the right edge of the first glued to the left edge of the second, form a
bigon again.  The two glued edges become its middle arc, the ideal arc that joins its two ideal
points, and cutting the bigon open along this arc gives the two copies back.  The cut defines the
coproduct of the stated skein algebra of the bigon.

## Main definition

* `Published2.BigonCut.gluing`: the projection of the two bigons onto the glued bigon.
-/

open Set

namespace Published2.BigonCut

/-- The **gluing of two bigons** along the right edge of the first and the left edge of the second,
as the projection from their disjoint union onto the glued surface, which is a bigon again.  The
bigon is the strip `[0, 1] × ℝ` of `Skein.Bigon.orientation`; the first copy covers its left half
`[0, 1/2] × ℝ` and the second copy its right half `[1/2, 1] × ℝ`, and the two glued edges cover the
middle line `{1/2} × ℝ`.

See more: korinman-stated-skein-survey p.7
See more: costantino-le-stated-skein p.20
Convention: a gluing is determined only up to diffeomorphism; here both copies are compressed to half their width and keep the second coordinate. -/
noncomputable def gluing : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ :=
  Sum.elim (Skein.Bigon.IsCoproduct.half 0) (Skein.Bigon.IsCoproduct.half 1)

end Published2.BigonCut
