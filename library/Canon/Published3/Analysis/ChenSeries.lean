/-
Iterated integrals of a one-form with values in a Banach algebra along a curve, their generating
series, and the transport of a flat form along a continuous path.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Homotopy.Path

/-!
# Chen's iterated integrals

Let `Ω` be a one-form on a manifold `M` with values in a Banach algebra `A`.  The iterated
integrals of `Ω` along a piecewise smooth curve `γ` are the integrals of the products
`Ω(s₁) Ω(s₂) ⋯ Ω(sₖ)` over the times `a < s₁ < s₂ < ⋯ < sₖ < t`.  The iterated integrals of all
orders, each with its power of a formal variable `X`, make up the series of the curve.  If `dΩ = 0`
and `Ω ∧ Ω = 0`, that is, if the connection `X Ω` is flat, curves that are homotopic with fixed ends
have the same series, and so the connection has a transport along every continuous path.

## Main definitions

* `Published3.iteratedIntegral I Ω γ a k t`: the iterated integral of order `k`, from the time `a`
  to the time `t`.
* `Published3.chenSeries I Ω γ a t`: the generating series of the iterated integrals.
* `Published3.IsParallelTransport I Ω γ T`: the series `T` is the transport of the connection `X Ω`
  along the continuous path `γ`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [NormedRing A]
  [NormedAlgebra ℝ A]

/-- The **iterated integral** of order `k` along the curve `γ`, from the time `a` to the time `t`,
of the one-form `Ω` on the manifold `M` with values in the algebra `A`.  It is `1` for `k = 0`, and
for `k + 1` it is the integral over `s` from `a` to `t` of the iterated integral of order `k` up to
the time `s`, multiplied on the right by the value of `Ω` on the velocity `γ'(s)`.  So it is the
integral of `Ω(γ'(s₁)) Ω(γ'(s₂)) ⋯ Ω(γ'(sₖ))` over the times `a < s₁ < s₂ < ⋯ < sₖ < t`.

See more: simpson-1992-higgs-local-systems p.77; simpson-1992-higgs-local-systems p.76
Convention: sources differ on the order of the factors; here, as in Chen's `∫ Ω|Ω|⋯|Ω`, the earliest time stands on the left.  The notion is for a complete algebra and a piecewise smooth curve; otherwise the value is that of the formula, with Mathlib's integral and derivative. -/
noncomputable def iteratedIntegral (Ω : (x : M) → TangentSpace I x →L[ℝ] A) (γ : ℝ → M) (a : ℝ) :
    ℕ → ℝ → A
  | 0, _ => 1
  | k + 1, t => ∫ s in a..t, iteratedIntegral Ω γ a k s * Ω (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))

/-- The **Chen series** of the one-form `Ω` along the curve `γ`, from the time `a` to the time `t`:
the formal power series `1 + (∫ Ω) X + (∫ Ω|Ω) X² + ⋯` whose coefficient of degree `k` is the
iterated integral of order `k`.

See more: simpson-1992-higgs-local-systems p.76; bar-natan-vassiliev-invariants p.21
Convention: the terms are kept apart by a formal variable `X` that commutes with the algebra, so no convergence is needed: the series is the holonomy of the connection `X Ω`, homogeneous of degree one.  Sources differ on the order of the factors; here the earliest time stands on the left. -/
noncomputable def chenSeries (Ω : (x : M) → TangentSpace I x →L[ℝ] A) (γ : ℝ → M) (a t : ℝ) :
    PowerSeries A :=
  PowerSeries.mk fun k => iteratedIntegral I Ω γ a k t

/-- The formal power series `T` is the **parallel transport** along the continuous path `γ` of the
connection `X Ω`, for a one-form `Ω` on the manifold `M` and a formal variable `X`: it is the Chen
series, from the time `0` to the time `1`, of every smooth path that is homotopic to `γ` with fixed
ends.  All these paths have the same series if the connection `X Ω` is flat, that is, if `dΩ = 0`
and `Ω ∧ Ω = 0`.

See more: simpson-1992-higgs-local-systems p.76; bar-natan-vassiliev-invariants p.21; cdm-vassiliev-book p.278
Convention: sources differ on the order of the factors; here, as in Simpson's series `1 + ∫ η + ∫ η|η + ⋯` of the transport, the earliest time stands on the left, and the other two sources have the opposite order.  If the Chen series of the smooth paths in the class of `γ` differ, which does not happen when `X Ω` is flat, there is no transport along `γ`. -/
def IsParallelTransport [IsManifold I ∞ M] (Ω : (x : M) → TangentSpace I x →L[ℝ] A) {x y : M}
    (γ : Path x y) (T : PowerSeries A) : Prop :=
  ∀ β : Path x y, β.Homotopic γ → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ β.extend (Set.Icc 0 1) →
    chenSeries I Ω β.extend 0 1 = T

end Published3
