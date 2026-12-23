/-
The pointwise norm of a differential form on a Riemannian manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The norm of a differential form

A Riemannian metric on a manifold gives a norm on the differential forms of degree `k` at every
point.  For an orthonormal basis `e₁, …, eₙ` of the tangent space, with dual basis `e¹, …, eⁿ`, the
forms `e^{i₁} ∧ … ∧ e^{iₖ}` with `i₁ < … < iₖ` are orthonormal for it.

## Main definition

* `Published3.Manifold.formNormSq g η`: the squared norm `|η|²` of the form `η`, a function on the
  manifold.
-/

open Module
open scoped Manifold ContDiff Bundle

noncomputable section

namespace Published3.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **pointwise squared norm** `|η|²` of a differential form `η` of degree `k` on a Riemannian
manifold, with values in `ℝ`, `ℂ` or any real inner product space: at the point `x` it is the sum of
the numbers `‖η (e_{i₁}, …, e_{iₖ})‖²` with `i₁ < … < iₖ`, for an orthonormal basis `e` of the
tangent space at `x`.  The basis does not matter.  On an oriented manifold a real form satisfies
`η ∧ ⋆η = |η|² vol`.

Original citation: Warner, Foundations of Differentiable Manifolds and Lie Groups.
See more: standard notion (Michor, Topics in Differential Geometry, 25.11)
Convention: the sum is written over all `k`-tuples of indices and divided by `k!`. -/
def formNormSq (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M) : ℝ :=
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin (finrank ℝ (TangentSpace I x)),
    ‖η x (stdOrthonormalBasis ℝ (TangentSpace I x) ∘ f)‖ ^ 2

end Published3.Manifold

end
