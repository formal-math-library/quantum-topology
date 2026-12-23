/-
Differential forms that are exact on an open set.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Exact forms on an open set

## Main definitions

* `Published3.IsExactFormOn I U η`: on `U` the form `η` is the exterior derivative of a form that is
  smooth there.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- The form `η` of degree `k + 1` on a manifold is **exact on the open set** `U`: there is a form
of degree `k` that is smooth on `U` and has the exterior derivative `η` there.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: standard notion (Robbin, Salamon, Introduction to Differential Topology (14 August 2018), Section
5.2.2, after Lemma 5.2.6; Etingof, Lie groups and Lie algebras, arXiv:2201.09397; Cohen, Bundles,
Homotopy, and Manifolds)
Convention: forms are given on the whole manifold, and their values outside `U` play no part; for a set `U` that is not open the condition is put at its points, where the form of degree `k` is smooth as a form on the manifold. -/
def IsExactFormOn (U : Set M) (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) : Prop :=
  ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
    Manifold.IsSmoothFormOn I U ζ ∧ ∀ x ∈ U, Manifold.extDeriv I ζ x = η x

end Published3
