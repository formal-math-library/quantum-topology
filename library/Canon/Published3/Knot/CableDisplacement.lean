/-
Cables of a framed knot.
-/
import Canon.Knot.Framed
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Cables of a framed knot

Run through a framed knot several times, and move every point by a small multiple of the vector of
the framing, which is turned about the knot while the laps are run through.  The result is again a
knot, a cable of the framed knot.

## Main definition

* `Published3.IsFramedCable K p q C`: the knot `C` is the `(p, q)`-cable of the framed knot `K`.
-/

namespace Published3

open scoped Manifold Matrix

/-- The vector of the framing of `K` at the parameter `t`, turned through the angle `α` in the plane
perpendicular to the knot.  If the vector does not lie in this plane, its projection to the plane is
turned. -/
noncomputable def turnedFraming (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (α t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let T := deriv (K.toFun 0) t
  let v := (ℝ ∙ T)ᗮ.starProjection (K.framing 0 t)
  Real.cos α • v + Real.sin α • ‖T‖⁻¹ • WithLp.toLp 2 (T.ofLp ⨯₃ v.ofLp)

/-- The knot `C` is **the `(p, q)`-cable of the framed knot `K`** for coprime integers `p ≠ 0` and
`q`: the curve `θ ↦ K (p θ) + ε v(θ)`, where `v(θ)` is the vector of the framing at the parameter
`p θ`, turned about the knot by the angle `q θ`.  The distance `ε > 0` is so small that this curve
is a knot for every positive distance up to `ε`.

See more: cdm-vassiliev-book p.263
Convention: the framing is turned by the right-hand rule about the direction of the knot; the cables for different distances are isotopic knots, and all of them are allowed. -/
def IsFramedCable (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (p q : ℤ)
    (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  p ≠ 0 ∧ IsCoprime p q ∧ ∃ (ε : ℝ) (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) _ 1),
    0 < ε ∧ F ε = C ∧ ∀ δ ∈ Set.Ioc 0 ε, ∀ θ,
      F δ 0 θ = K.toFun 0 (p * θ) + δ • turnedFraming K (q * θ) (p * θ)

end Published3
