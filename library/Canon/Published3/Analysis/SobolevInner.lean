/-
The Sobolev inner products of integer order.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sobolev inner products

The Sobolev inner product of order `k` of two functions on a region of `ℝⁿ`, such as the unit cube,
is the sum of the `L²` inner products of the functions and of their iterated partial derivatives of
order at most `k`.

## Main definitions

* `Published3.sobolevInner μ v k f h`: this inner product; the region is given by its measure `μ`
  and the directions of the partial derivatives by the vectors `v i`.
-/

namespace Published3

open MeasureTheory

/-- The Sobolev inner product of order `k` of the functions `f` and `h`: the sum of the integrals of
`⟪∂_{i₁} ⋯ ∂_{iₘ} f, ∂_{i₁} ⋯ ∂_{iₘ} h⟫` over all `m ≤ k` and all sequences `i₁, …, iₘ`. Here `∂ᵢ`
is the derivative along the vector `v i`, and `μ` is the measure of the region, such as the volume
of the unit cube. The square of the norm of the Sobolev space `H^k` is the value for `h = f`.

Original citation: Adams, Fournier, Sobolev Spaces.
See more: standard notion (Hunter, Notes on Partial Differential Equations, §3.5, after Definition 3.23)
Convention: derivatives are the classical ones, for smooth functions whose derivatives of order at most k are square integrable; an integral that does not exist counts as 0; a mixed derivative is counted once for each order of its directions, which gives a norm equivalent to that of the sum over multi-indices. -/
noncomputable def sobolevInner {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] (μ : Measure E)
    (v : ι → E) : ℕ → (E → F) → (E → F) → ℝ
  | 0, f, h => ∫ x, inner ℝ (f x) (h x) ∂μ
  | k + 1, f, h => ∫ x, inner ℝ (f x) (h x) ∂μ +
      ∑ i, sobolevInner μ v k (fun x => fderiv ℝ f x (v i)) fun x => fderiv ℝ h x (v i)

end Published3
