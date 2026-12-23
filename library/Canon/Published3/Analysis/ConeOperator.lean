/-
The cone operator on differential forms, used in the proof of the Poincaré lemma.
-/
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The cone operator on differential forms

The Poincaré lemma says that a closed form on a region that is star-shaped about the origin is
exact. Its proof writes down a primitive: the form is contracted with the position vector and
integrated along the rays from the origin.

## Main definitions

* `Published3.coneOperator ω`: the primitive that the cone over the origin gives.

As in Mathlib, a differential `n`-form on a normed space `E` is a function from `E` to the
continuous alternating maps in `n` vectors of `E`.
-/

noncomputable section

namespace Published3

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

/-- The **cone operator** (radial homotopy operator) of the Poincaré lemma. It takes an
`(n + 1)`-form `ω` to the `n`-form whose value at the point `x` on the vectors `v₁, …, vₙ` is
`∫₀¹ tⁿ ω(t x)(x, v₁, …, vₙ) dt`. If `ω` is closed, the exterior derivative of this `n`-form is `ω`.

Original citation: Spivak, Calculus on Manifolds.
See more: Kycia, The Poincare lemma, antiexact forms, and fermionic quantum harmonic oscillator,
arXiv:1908.02349, §1, Definition 1, eq. (5)
Convention: the form may take values in any normed space and is given on all of `E`; at a point `x` only its values on the segment from `0` to `x` matter, so the operator applies to forms on star-shaped regions. -/
def coneOperator (ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) : E [⋀^Fin n]→L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, t ^ n • (ω (t • x)).curryLeft x

end Published3
