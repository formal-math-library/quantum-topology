/-
The orientation of a manifold glued along collars.
-/
import Canon.Lemmas.Links2.CollarGluing.Orientation

/-!
# The orientation of a manifold glued along collars

Let the oriented manifolds `X` and `X'` be glued along a common boundary piece `Y` by means of
collars.  If the two collars induce opposite orientations on `Y`, then the orientations of `X` and
`X'` fit together to an orientation of the glued manifold.

## Main definitions

* `Published2.CollarGluing.orientation`: the orientation of the glued manifold.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-- The **orientation of the manifold `X ∪_Y X'` glued from two oriented manifolds** along collars:
the only orientation for which the inclusions of `X` and of `X'` preserve orientation.  It exists
when, for an orientation of `Y`, the collar `[0, ∞) × Y → X` reverses and the collar
`[0, ∞) × Y → X'` preserves the product orientation, so that the two boundary pieces are identified
by a map that reverses their boundary orientations.

See more: standard textbooks
Convention: the reversing collar is the one of `X`; when it is the one of `X'`, reverse the orientation of `Y`. -/
def orientation (c : CollarGluing I J X X' Y) {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I X'} {oY : Manifold.Orientation J Y}
    (hl : (BordismB.halfLine.prod oY).Reverses o c.left)
    (hr : (BordismB.halfLine.prod oY).Preserves o' c.right) : Manifold.Orientation I c.Space :=
  (c.existsUnique_orientation hl hr).choose

end Published2.CollarGluing
