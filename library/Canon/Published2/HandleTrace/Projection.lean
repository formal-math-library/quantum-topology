/-
The 4-ball with 2-handles attached: the attaching map and the projection onto the trace.
-/
import Canon.Kirby.Trace

/-!
# The projection onto the trace of a framed link

A framed link in `S³ = ∂B⁴` gives disjoint solid tori `t i : S¹ × D² → S³`, one for each component.
The trace of the link is the 4-ball with a handle `D² × D²` attached along each solid torus.  As a
topological space it is a quotient of the disjoint union of the ball and the handles: the attaching
map says to which point of the ball each point of the parts `∂D² × D²` of the handles is glued.

## Main definitions

* `Published2.HandleTrace.attachingMap t`: the attaching map of the handles.
* `Published2.HandleTrace.proj t`: the projection of the ball and the handles onto the trace.
-/

open Metric

noncomputable section

namespace Published2.HandleTrace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The **attaching map** of the 2-handles of a trace, from the disjoint union of their attaching
regions `∂D² × D²` to the 4-ball: it sends the point `(a, b)` of the `i`-th handle, where `a` lies
on the circle, to the point `t i (a, b)` of the boundary sphere of the ball.

See more: piergallini-bobtcheva-four-dimensional-2 p.22
See more: lyubashenko-invariants-mcg p.51
Convention: defined for all maps `t i` of solid tori to the sphere, as `Kirby.Trace` is; for a framed link they are embeddings with disjoint images. -/
def attachingMap (p : Fin m × Circle × closedBall (0 : ℂ) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨t p.1 (p.2.1, p.2.2), sphere_subset_closedBall (Subtype.prop _)⟩

/-- The **projection onto the trace** of a framed link: the map from the disjoint union of the
4-ball and of the handles `D² × D²` onto the 4-ball with the handles attached.

See more: lyubashenko-invariants-mcg p.51
See more: standard textbooks
Convention: defined for all maps `t i` of solid tori to the sphere, as `Kirby.Trace` is; for a framed link they are embeddings with disjoint images. -/
def proj : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → Kirby.Trace t :=
  Sum.elim (Kirby.Trace.ball t) fun p => Kirby.Trace.handle t p.1 (p.2.1, p.2.2)

end Published2.HandleTrace

end
