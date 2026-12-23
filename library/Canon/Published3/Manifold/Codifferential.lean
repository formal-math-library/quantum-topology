import Canon.Manifold.DifferentialForm
import Canon.Manifold.HodgeStar

/-!
# The codifferential

On an oriented Riemannian manifold the Hodge star turns the exterior derivative `d` into an operator
`δ` that lowers the degree of a differential form by one. On a closed manifold it is the adjoint of
`d` for the inner product of forms.

## Main definitions

* `Published3.codifferential g o η`: the form `δη`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **codifferential** `δη = (-1)^(nk + 1) ⋆ d ⋆ η` of a form `η` of degree `k + 1` on an
oriented Riemannian manifold of dimension `n`, a form of degree `k`. In even dimension it is
`-⋆ d ⋆ η`.

Original citation: Warner, Foundations of Differentiable Manifolds and Lie Groups.
See more: Nicolaescu, Lectures on the Geometry of Manifolds (version of 24 May 2025), Definition 4.1.49
(sign from Lemma 4.1.48); Cannas da Silva, Symplectic Geometry, arXiv:math/0505366; Moore, Lecture
Notes on Seiberg-Witten Invariants
Convention: the sign makes `δ` the adjoint of `d`, so that on one-forms of Euclidean space it is minus the divergence; `δ` of a function, which is zero, is not among the values; meant for smooth forms, as for a form that is not differentiable the derivative `d` reads zero. -/
def codifferential (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] V) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V :=
  (-1 : ℝ) ^ (finrank ℝ E * k + 1) • Manifold.hodgeStar g o k
    (Manifold.extDeriv I (Manifold.hodgeStar g o (finrank ℝ E - (k + 1)) η))

end Published3
