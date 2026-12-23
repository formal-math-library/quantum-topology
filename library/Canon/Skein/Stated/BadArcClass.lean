import Canon.Skein.ReducedStated

/-!
# Bad arcs as elements of the stated skein algebra

At a boundary puncture `p` of an oriented surface, an arc around `p` joins the two boundary edges
that meet at `p`.  With the state `-` on the edge that follows `p` along the oriented boundary and
the state `+` on the edge that precedes it, the class of this stated arc in the stated skein
algebra is the bad arc of `p`.  The stated tangles of this kind are the bad arcs of
`Skein.StatedTangle.IsBadArc`; this file names their classes.

## Main definitions

* `Skein.StatedSkein.IsBadArc o R r x`: the element `x` of the stated skein algebra is the bad arc
  of a boundary puncture.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The element `x` of the stated skein algebra of the oriented surface `S` is the *bad arc* of a
boundary puncture `p` of `S`: the class `α(p)^{-+}` of an arc `α(p)` around `p`, from the boundary
edge `a` that follows `p` along the oriented boundary to the edge `b` that precedes it, with the
state `-` at its end on `a` and the state `+` at its end on `b`.  The stated arcs in question are
the stated tangles `T` with `Skein.StatedTangle.IsBadArc o T`, and `x` is the class of one of
them.

Convention: the boundary is oriented outward normal first, so the edge `a` that follows the puncture is the one leaving it; the arc cuts off no half-disc; if `a = b`, heights increase along the edge, so the end with state `-` is the lower one.

See more: korinman-stated-skein-survey p.6
See more: korinman-unicity-reduced-stated p.4 -/
def StatedSkein.IsBadArc (x : StatedSkein o R r) : Prop :=
  ∃ T : StatedTangle I (I.boundary S) ℤˣ, T.IsBadArc o ∧ x = StatedSkein.mk o R r T

end Skein
