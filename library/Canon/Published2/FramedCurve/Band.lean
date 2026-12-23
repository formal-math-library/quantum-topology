/-
Framed curves in a manifold, at one time and on a set of times.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Framed curves

A map `ν` from the line to the tangent bundle of a manifold is a curve in the manifold, the curve
of base points, with a vector attached at each of its points.  It is a framed curve, or a band,
where it is smooth, the curve of base points is immersed and the vector is not tangent to it.

## Main definitions

* `Published2.FramedCurve.IsFramedAt I ν t`: the condition at one time `t`.
* `Published2.FramedCurve.IsFramedOn I ν s`: the condition on a set `s` of times, such as a closed
  interval, with derivatives taken within `s`.
-/

open scoped Manifold ContDiff

namespace Published2.FramedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The curve of tangent vectors `ν : ℝ → TM` is a **framed curve at the time** `t`: it is smooth
at `t`, and the velocity at `t` of the curve of its base points and the vector `ν t` are linearly
independent.  So the curve of base points is immersed at `t`, and the vector is not tangent to it.

See more: standard textbooks
Convention: smooth at `t` means of class `C^m` near `t` for every `m`; the framing is a vector field along the curve that is not tangent to it, no metric being given. -/
def IsFramedAt (ν : ℝ → TangentBundle I M) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ) I.tangent ∞ ν t ∧
    LinearIndependent ℝ ![(mfderiv 𝓘(ℝ) I (fun r ↦ (ν r).proj) t (1 : ℝ) : E), ((ν t).2 : E)]

/-- The curve of tangent vectors `ν : ℝ → TM` is a **framed curve on the set** `s` of times: it is
smooth on `s`, and at every time `t` of `s` the velocity of the curve of its base points and the
vector `ν t` are linearly independent.  For a closed interval `s` this is a framed arc, or band.

See more: standard textbooks
Convention: smoothness and velocity are taken within `s`, so one-sidedly at the ends of an interval; a set with an isolated time carries no framed curve, as the velocity there counts as zero. -/
def IsFramedOn (ν : ℝ → TangentBundle I M) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ) I.tangent ∞ ν s ∧ ∀ t ∈ s, LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ) I (fun r ↦ (ν r).proj) s t (1 : ℝ) : E), ((ν t).2 : E)]

end Published2.FramedCurve
