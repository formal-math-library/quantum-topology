/-
The Hodge Laplacian and the harmonic forms of an oriented Riemannian manifold.
-/
import Canon.Published3.Manifold.Codifferential

/-!
# Harmonic forms

On an oriented Riemannian manifold the exterior derivative `d` and the codifferential `δ` give the
Laplacian `dδ + δd`, which keeps the degree of a differential form.  A form is harmonic when its
Laplacian vanishes.  On a closed manifold these are the forms with `dη = 0` and `δη = 0`; on an open
manifold there are more of them, as every harmonic function shows that is not locally constant.

## Main definitions

* `Published2.HodgeTheory.hodgeLaplacian g o η`: the form `dδη + δdη`.
* `Published2.HodgeTheory.IsHarmonic g o η`: the form `η` is harmonic.

## See more

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, chapter 6
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.HodgeTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Manifold.Orientation I M) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **Hodge Laplacian** `dδη + δdη` of a differential form `η` on an oriented Riemannian
manifold, a form of the same degree.  The codifferential of a function is zero, so that on functions
the Laplacian is `δd`; on Euclidean space it is minus the sum of the second partial derivatives.

Original citation: Warner, Foundations of Differentiable Manifolds and Lie Groups.
See more: Redden, Harmonic forms on principal bundles, arXiv:0810.4578, Section 2; Moore, Lecture Notes
on Seiberg-Witten Invariants; McMullen, Riemann Surfaces
Convention: meant for smooth forms, as for a form that is not differentiable the derivative `d` reads zero. -/
def hodgeLaplacian : {k : ℕ} → ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) →
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V
  | 0, η => Published3.codifferential g o (Manifold.extDeriv I η)
  | _ + 1, η => Manifold.extDeriv I (Published3.codifferential g o η) +
      Published3.codifferential g o (Manifold.extDeriv I η)

/-- A differential form `η` on an oriented Riemannian manifold is **harmonic** when it is smooth and
its Laplacian `dδη + δdη` vanishes.

Original citation: Warner, Foundations of Differentiable Manifolds and Lie Groups.
See more: Schnell, Complex Manifolds; Redden, Harmonic forms on principal bundles, arXiv:0810.4578,
Section 2
Convention: a standard treatment has closed manifolds; here the manifold may be open, where a harmonic form need be neither closed nor coclosed. -/
structure IsHarmonic {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) : Prop where
  /-- The form is smooth. -/
  isSmoothForm : Manifold.IsSmoothForm I η
  /-- The Laplacian of the form vanishes. -/
  hodgeLaplacian_eq_zero : hodgeLaplacian g o η = 0

end Published2.HodgeTheory

end
