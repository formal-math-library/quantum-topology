import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.BallChart
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest

/-!
# The weights of reductions in the thickening of a graph

A graph model with a vertex has a chart of space in its open thickening, so there the closure test
applies: a reduction weighs the inverse of the matrix of the closed up matchings of its row.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

open Encircling (SplitTangle Reduces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) [Nonempty Γ.Vertex]
  {K : Type*} [Field K] {A : Kˣ}

open Classical in
/-- In the open thickening of a graph with a vertex the reductions of a row weigh the inverse of
the matrix of its closed up matchings. -/
theorem sum_reduces_eq_gramMatrix_inv (hA : Injective (aeval (R := ℤ) (A : K)))
    (hempty : SkeinModule.mk (o.restrict Γ.regionOpens) K A (.emptyLink I Γ.regionOpens) ≠ 0)
    (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) (hxb : ∀ i, |x i| < 1 / 16) (q : K[X]) (ι : Type)
    [Fintype ι] (coef : ι → K) (T : ι → SplitTangle x)
    (h : Reduces (o.restrict Γ.regionOpens) A x q coef T) (D D' : PlanarMatching 0 n) :
    (∑ i, if (T i).lowerMatching = D ∧ (T i).upperMatching = D' then
      coef i * (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) ^ (T i).circles else 0) =
      q.eval (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) *
        (TL.gramMatrix (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) n)⁻¹ D D' := by
  obtain ⟨φ₀, hφ₀, -⟩ := Γ.exists_ballChart (Classical.arbitrary Γ.Vertex) (z := 0) (by simp)
  rw [← Finset.sum_filter]
  refine h.sum_coef_eq hφ₀ hempty (Encircling.isUnit_det_gramMatrix ?_ n) hx hxb D D'
  have := TL.injective_aeval_loopValue_of_transcendental hA
  rwa [show -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 = -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2) by ring] at this

end Canon.Skein.GraphModel
