/-
The inner product of differential forms on an oriented Riemannian manifold.
-/
import Canon.Manifold.Dolbeault
import Canon.Manifold.HodgeStar
import Canon.Manifold.Integral

/-!
# The inner product of differential forms

On an oriented Riemannian manifold `M` the product `α ∧ ⋆β` of two forms of the same degree is the
pointwise inner product of `α` and `β` times the volume form.  Its integral over `M` is the `L²`
inner product of the two forms.

## Main definition

* `Published3.formInner g o α β`: the inner product of the forms `α` and `β`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- The **inner product** `⟨α, β⟩ = ∫_M α ∧ ⋆β` of two real differential forms of degree `k` on a
manifold `M` with the Riemannian metric `g` and the orientation `o`.

See more: kitayama-survey-thurston-norm p.19
Convention: the manifold may have any dimension; meant for smooth forms on a compact manifold, or more generally for continuous forms one of which has compact support. -/
def formInner (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) {k : ℕ}
    (α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral I o
    (Manifold.wedgeForms α (Manifold.hodgeStar g o (finrank ℝ E - k) β))

end Published3
