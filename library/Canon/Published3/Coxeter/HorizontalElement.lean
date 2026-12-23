/-
The horizontal elements below a Coxeter element of an affine Coxeter group.
-/
import Canon.GarsideBaxter.CoxeterInterval
import Canon.Published3.Coxeter.HorizontalRoot

/-!
# Horizontal elements

An irreducible affine Coxeter group acts on a Euclidean space `E` by isometries.  The space `E` is
an affine hyperplane of the dual `V*` of the canonical representation `V`, and a Coxeter element
`w` translates a line of `E`, its axis.  An element of the interval `[1, w]` is horizontal if it
moves all points of `E` at right angles to the axis.

## Main definition

* `Published3.Coxeter.IsHorizontalElement M w u`: the element `u` of `[1, w]` is horizontal.
-/

namespace Published3.Coxeter

/-- The element `u` of the interval `[1, w]` below the Coxeter element `w` of an irreducible affine
Coxeter group is **horizontal**: it moves every point `f` in a direction orthogonal to the axis of
`w`, that is, the linear form `u f - f` on the canonical representation vanishes on the vectors in
the direction of the axis.

See more: paolini-salvetti-proof-k-i p.16
Convention: a point is a linear form on the canonical representation, given by its values on the simple roots; the Euclidean space is a hyperplane of the space of these forms and spans it; that `u` is elliptic is not asked, since an element of `[1, w]` that moves all points in this way fixes a point. -/
def IsHorizontalElement {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    (w u : M.Group) : Prop :=
  u ∈ GarsideBaxter.reflectionInterval M.toCoxeterSystem w ∧
    ∀ f : B → ℝ, ∀ v ∈ axisDirection M w, (M.dualTitsRepresentation u f - f) ⬝ᵥ v = 0

end Published3.Coxeter
