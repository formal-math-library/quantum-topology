/-
Tests for the parallel sections as cohomology of degree zero, and for their gauge invariance.
-/
import Canon.Gauge.TwistedCohomology.Sanity
import Canon.Published2.GaugeTheory.GaugeGroup
import Canon.Published2.GaugeTheory.ZerothCohomology

/-!
# Tests for parallel sections and cohomology of degree zero

The class of a parallel section in the cohomology of degree zero is that of the closed form which it
defines; on the flat torus of dimension three the parallel sections for the flat `SU(2)`-connection
`θ J dx₀` form a line when `sin θ ≠ 0`.  A gauge transformation `g` maps parallel sections by
`f ↦ g⁻¹ f g`, compatibly with products of gauge transformations.
-/

namespace Published2.GaugeTheory.ZerothCohomologySanity

open Gauge Gauge.TwistedCohomologySanity Matrix SU2Rep
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-! ### Cohomology of degree zero -/

/-- Value. The isomorphism sends a parallel section to the class of the form of degree zero that it
defines. -/
theorem parallelSectionsEquivCohomology_apply (A : Connection I M G) (f : parallelSections A)
    (η : LinearMap.ker (A.covariantExtDerivLinear 0)) (h : ∀ x, η.1.1 x ![] = f.1 x) :
    parallelSectionsEquivCohomology A f = Submodule.Quotient.mk η :=
  congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun x =>
    ContinuousAlternatingMap.ext fun v => (h x).symm.trans
      (congrArg (η.1.1 x) (Subsingleton.elim ![] v)))))

/-- Example. On the flat torus of dimension three, for the flat `SU(2)`-connection `θ J dx₀` with
`sin θ ≠ 0`, where `J` is the diagonal matrix of entries `i`, `-i`, the parallel sections are the
constant multiples of `J`. -/
theorem finrank_parallelSections_flatTorus {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (A : Connection (𝓡 3) (Manifold.FlatTorus 3) (specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : Manifold.FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      v 0 • (θ • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))) :
    Module.finrank ℝ (parallelSections A) = 1 :=
  (parallelSectionsEquivCohomology A).finrank_eq.trans (finrank_zero_flatTorus hθ A hA)

/-! ### Gauge equivalent connections -/

section Conjugation

variable [CompleteSpace 𝔸]

/-- Value. The isomorphism for a gauge transformation `g` sends `f` to `g⁻¹ f g`. -/
theorem mul_conjParallelSections_apply (g : GaugeTransformation I M G) {A A' : Connection I M G}
    (h : g.Carries A A') (f : parallelSections A) (x : M) :
    g x * (conjParallelSections g h f).1 x = f.1 x * g x := by
  show g x * (Ring.inverse (g x) * f.1 x * g x) = _
  rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ (g.isUnit' x)]

attribute [local instance] gaugeGroup in
/-- Property. The isomorphism for a product of gauge transformations is the composite of the
isomorphisms for the factors. -/
theorem conjParallelSections_mul {g g' : GaugeTransformation I M G} {A A' A'' : Connection I M G}
    (h : g.Carries A A') (h' : g'.Carries A' A'') (h'' : (g * g').Carries A A'')
    (f : parallelSections A) :
    conjParallelSections (g * g') h'' f =
      conjParallelSections g' h' (conjParallelSections g h f) := by
  refine Subtype.ext (funext fun x => ((g * g').isUnit' x).mul_left_cancel ?_)
  rw [mul_conjParallelSections_apply]
  show f.1 x * (g x * g' x) = g x * g' x * _
  rw [mul_assoc (g x), mul_conjParallelSections_apply, ← mul_assoc (g x),
    mul_conjParallelSections_apply, mul_assoc]

end Conjugation

end

end Published2.GaugeTheory.ZerothCohomologySanity
