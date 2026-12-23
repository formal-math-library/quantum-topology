/-
The coexact forms of the Hodge decomposition.
-/
import Canon.Published3.Manifold.Codifferential

/-!
# Coexact forms

On an oriented Riemannian manifold the codifferentials of the smooth forms are the coexact forms.
On a closed manifold they are one of the three summands of the Hodge decomposition, next to the
harmonic forms and the exact forms.

## Main definition

* `Published3.coexactForms g o k`: the space of the coexact forms of degree `k`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The space of the **coexact forms** of degree `k` on an oriented Riemannian manifold: the
codifferentials `δη` of the smooth forms `η` of degree `k + 1`.

See more: standard notion (Cappell–DeTurck–Gluck–Miller, Cohomology of harmonic forms on Riemannian manifolds
with boundary, arXiv:math/0508372, Section 2 (after Kodaira, 1949); Cannas da Silva, Symplectic
Geometry, arXiv:math/0505366; Moore, Lecture Notes on Seiberg-Witten Invariants)
Convention: written as the linear span of the forms `δη`, which form a linear subspace already; meant for closed manifolds, where every smooth form is square-integrable. -/
def coexactForms (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (k : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :=
  Submodule.span ℝ (codifferential g o '' {η | Manifold.IsSmoothForm I η})

end Published3

end
