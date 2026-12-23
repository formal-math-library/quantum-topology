/-
Co-closed differential forms.
-/
import Canon.Published3.Manifold.Codifferential

/-!
# Co-closed differential forms

On an oriented Riemannian manifold a differential form is co-closed when its codifferential
vanishes.  The co-closed one-forms are the Coulomb slice of gauge theory, and they serve as
perturbations of the Seiberg-Witten equations.

## Main definition

* `Published3.IsCoclosedForm g o η`: the form `η` is co-closed.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A differential form `η` on an oriented Riemannian manifold is **co-closed** when it is smooth
and its codifferential `δη` vanishes.  The codifferential of a function is zero, so that every
smooth function is co-closed.

See more: standard notion (Cappell–DeTurck–Gluck–Miller, Cohomology of harmonic forms on Riemannian manifolds
with boundary, arXiv:math/0508372, Sections 1 and 2; Cannas da Silva, Symplectic Geometry,
arXiv:math/0505366) -/
def IsCoclosedForm [FiniteDimensional ℝ E]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) :
    {k : ℕ} → ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) → Prop
  | 0, η => Manifold.IsSmoothForm I η
  | _ + 1, η => Manifold.IsSmoothForm I η ∧ codifferential g o η = 0

end Published3
