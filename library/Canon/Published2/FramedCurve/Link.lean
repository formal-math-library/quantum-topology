/-
Framed links over a set of parameters.
-/
import Canon.Published2.FramedCurve.Band

/-!
# Framed links over a set of parameters

A framed link in a manifold is given by finitely many closed curves, each with a vector field along
it.  Over a set of parameters, that is of points of the circles which these curves parametrise, the
conditions of a framed link are asked there only.  So one can speak of the embedded arcs of a framed
link, and of a family of closed curves that is a framed link away from some crossings.

## Main definitions

* `Published2.FramedCurve.IsFramedLinkOn I T ν K`: the framed closed curves `ν i`, of period `T`,
  form a framed link over the set `K` of parameters.
-/

open scoped Manifold ContDiff

namespace Published2.FramedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*}

/-- The closed curves of tangent vectors `ν i : ℝ → TM`, all of period `T`, form a **framed link
over the set** `K` of parameters `(i, t)`.  At every parameter of `K` the `i`-th curve is framed at
the time `t`: it is smooth there, and the velocity of its curve of base points and the vector `ν i
t` are linearly independent.  The base points at two parameters of `K` are distinct, unless these
are the same point of the same circle: the curve is the same and the times differ by a multiple of
`T`.  If `T` is positive and `K` consists of all parameters, this is a framed link, a disjoint union
of embedded circles with a vector field that is nowhere tangent to them.

See more: cdm-vassiliev-book p.32
See more: le-murakami-universal-vk p.5
Convention: the source's case is that of a positive period `T`, all parameters and finitely many curves in `ℝ³`; the framing is a nowhere tangent field, no metric being given; the curves are closed also outside `K`; for `T = 0` they need not be closed. -/
def IsFramedLinkOn (T : ℝ) (ν : ι → ℝ → TangentBundle I M) (K : Set (ι × ℝ)) : Prop :=
  (∀ i, Function.Periodic (ν i) T) ∧ (∀ p ∈ K, IsFramedAt I (ν p.1) p.2) ∧
    ∀ p ∈ K, ∀ q ∈ K, (ν p.1 p.2).proj = (ν q.1 q.2).proj →
      p.1 = q.1 ∧ ∃ k : ℤ, q.2 - p.2 = k * T

end Published2.FramedCurve
