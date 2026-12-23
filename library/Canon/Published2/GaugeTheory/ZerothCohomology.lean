/-
Parallel sections as cohomology of degree zero, and their gauge invariance.
-/
import Canon.Lemmas.Links2.Gauge.Conjugation
import Canon.Published2.GaugeTheory.ParallelSections

/-!
# Parallel sections and cohomology of degree zero

Let `A` be a connection on the trivial principal `G`-bundle over a manifold `M`, for a group `G` of
matrices.  The parallel sections of the adjoint bundle are the cohomology `H⁰(M, d_A)` of the
covariant derivative complex.  A gauge transformation that carries `A` to `A'` maps the parallel
sections for `A` isomorphically to those for `A'`, by conjugation.

## Main definitions

* `Published2.GaugeTheory.parallelSectionsEquivCohomology A`: the isomorphism of the space of the
  parallel sections with `H⁰(M, d_A)`.
* `Published2.GaugeTheory.conjParallelSections g h`: the isomorphism `f ↦ g⁻¹ f g` of the spaces of
  parallel sections of two gauge equivalent connections.
-/

noncomputable section

namespace Published2.GaugeTheory

set_option maxSynthPendingDepth 3

open Gauge
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

omit [IsManifold I ∞ M] in
private theorem zeroForm_eq (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸) :
    η = fun x => .constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (η x ![]) :=
  funext fun x => ContinuousAlternatingMap.ext fun v => congrArg (η x) (Subsingleton.elim v ![])

private theorem covariantExtDeriv_zeroForm_iff (A : Connection I M G) {f : M → 𝔸}
    (hf : ∀ x, MDifferentiableAt I 𝓘(ℝ, 𝔸) f x) :
    A.covariantExtDeriv (fun x => .constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) = 0 ↔
      ∀ (x : M) (v : TangentSpace I x),
        mvfderiv I f x v + (A x ![v] * f x - f x * A x ![v]) = 0 := by
  have h : ∀ (x : M) (v : TangentSpace I x),
      A.covariantExtDeriv (fun x => .constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)) x ![v] =
        mvfderiv I f x v + (A x ![v] * f x - f x * A x ![v]) := fun x v =>
    congrArg₂ (· + ·) (Manifold.extDeriv_constOfIsEmpty_apply f x (hf x) v)
      (Manifold.wedgeOne_apply_zero (commutator 𝔸) A.toFun _ x v)
  constructor
  · intro h0 x v
    rw [← h, h0]
    rfl
  · intro h0
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw, h, h0]
    rfl

/-- A parallel section as a closed form of degree zero of the covariant derivative complex. -/
private def closedFormEquiv (A : Connection I M G) :
    parallelSections A ≃ₗ[ℝ] LinearMap.ker (A.covariantExtDerivLinear 0) where
  toFun f := ⟨⟨fun x => .constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f.1 x),
    (Manifold.isSmoothForm_constOfIsEmpty_iff f.1).2 f.2.1.1, fun x _ => f.2.1.2 x⟩,
    (covariantExtDeriv_zeroForm_iff A (fun x => (f.2.1.1 x).mdifferentiableAt (by simp))).2 f.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun η := ⟨fun x => η.1.1 x ![], by
    have h : η.1.1 = fun x => .constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (η.1.1 x ![]) :=
      zeroForm_eq η.1.1
    have h1 : (fun x => η.1.1 x ![]) ∈ infinitesimalGauge I M G :=
      ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff _).1 (h ▸ η.1.2.1), fun x => η.1.2.2 x ![]⟩
    exact ⟨h1, (covariantExtDeriv_zeroForm_iff A (fun x => (h1.1 x).mdifferentiableAt (by simp))).1
      (h ▸ LinearMap.mem_ker.1 η.2)⟩⟩
  left_inv _ := rfl
  right_inv η := Subtype.ext (Subtype.ext (zeroForm_eq η.1.1).symm)

private theorem comap_coboundaries_zero (A : Connection I M G) :
    (A.coboundaries 0).comap ((lieAlgebraForms I M G 0).subtype ∘ₗ
      (LinearMap.ker (A.covariantExtDerivLinear 0)).subtype) = ⊥ :=
  eq_bot_iff.2 fun η hη =>
    have h : (η : lieAlgebraForms I M G 0).1 = 0 := (Submodule.mem_bot ℝ).1 hη
    (Submodule.mem_bot ℝ).2 (Subtype.ext (Subtype.ext h))

/-- **The parallel sections are the cohomology of degree zero.**  The linear isomorphism from the
parallel sections of the adjoint bundle to `H⁰(M, d_A)` that sends a section to its class as a form
of degree zero.

See more: standard textbooks
See more: standard notion (de Rham cohomology with values in a flat bundle: in degree zero it is the space of the parallel sections) -/
def parallelSectionsEquivCohomology (A : Connection I M G) :
    parallelSections A ≃ₗ[ℝ] A.twistedCohomology 0 :=
  (closedFormEquiv A).trans (Submodule.quotEquivOfEqBot _ (comap_coboundaries_zero A)).symm

private theorem conj_mem_parallelSections [CompleteSpace 𝔸] {A A' : Connection I M G} {g u : M → 𝔸}
    (hg : ContMDiff I 𝓘(ℝ, 𝔸) ∞ g) (hu : ContMDiff I 𝓘(ℝ, 𝔸) ∞ u) (hgG : ∀ x, g x ∈ G)
    (huG : ∀ x, u x ∈ G) (hgu : ∀ x, g x * u x = 1) (hug : ∀ x, u x * g x = 1)
    (h : ∀ (x : M) (v : TangentSpace I x), g x * A' x ![v] = A x ![v] * g x + mvfderiv I g x v)
    {f : M → 𝔸} (hf : f ∈ parallelSections A) :
    (fun x => u x * f x * g x) ∈ parallelSections A' := by
  refine ⟨⟨contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
    (hu.prodMk_space hf.1.1)).prodMk_space hg), fun x =>
    inverse_mul_mul_mem_span (hgG x) (huG x) (hgu x) (hug x) (hf.1.2 x)⟩, fun x v => ?_⟩
  rw [mvfderiv_conj_apply ((hf.1.1 x).mdifferentiableAt (by simp))
    ((hg x).mdifferentiableAt (by simp)) ((hu x).mdifferentiableAt (by simp)) (.of_forall hug)
    (hgu x) (h x v)
    ((eq_neg_of_add_eq_zero_left (hf.2 x v)).trans (neg_sub _ _))]
  abel

/-- **Gauge equivalent connections have isomorphic parallel sections.**  If the gauge transformation
`g` carries the connection `A` to `A'`, then `f ↦ g⁻¹ f g` is a linear isomorphism from the parallel
sections of the adjoint bundle for `A` to those for `A'`.

See more: standard textbooks
Convention: the inverse is Mathlib's `Ring.inverse`, taken only at invertible elements; the algebra is complete, as every algebra of matrices is, and there the inverse of a smooth map is smooth. -/
def conjParallelSections [CompleteSpace 𝔸] (g : GaugeTransformation I M G) {A A' : Connection I M G}
    (h : g.Carries A A') : parallelSections A ≃ₗ[ℝ] parallelSections A' where
  toFun f := ⟨fun x => Ring.inverse (g x) * f.1 x * g x,
    conj_mem_parallelSections g.smooth' (contMDiff_ringInverse g.smooth' g.isUnit') g.mem'
      g.inverse_mem' (fun x => Ring.mul_inverse_cancel _ (g.isUnit' x))
      (fun x => Ring.inverse_mul_cancel _ (g.isUnit' x)) (mul_apply_of_carries h) f.2⟩
  map_add' _ _ := Subtype.ext (funext fun x => by
    show Ring.inverse (g x) * _ * g x = Ring.inverse (g x) * _ * g x + Ring.inverse (g x) * _ * g x
    rw [← add_mul, ← mul_add]
    rfl)
  map_smul' c f := Subtype.ext (funext fun x => by
    show Ring.inverse (g x) * (c • f.1 x) * g x = c • (Ring.inverse (g x) * f.1 x * g x)
    rw [mul_smul_comm, smul_mul_assoc])
  invFun f := ⟨fun x => g x * f.1 x * Ring.inverse (g x),
    conj_mem_parallelSections (contMDiff_ringInverse g.smooth' g.isUnit') g.smooth' g.inverse_mem'
      g.mem' (fun x => Ring.inverse_mul_cancel _ (g.isUnit' x))
      (fun x => Ring.mul_inverse_cancel _ (g.isUnit' x)) (inverse_mul_apply_of_carries h) f.2⟩
  left_inv f := Subtype.ext (funext fun x => by
    show g x * (Ring.inverse (g x) * f.1 x * g x) * Ring.inverse (g x) = f.1 x
    rw [← mul_assoc, Ring.mul_inverse_cancel_right _ _ (g.isUnit' x),
      Ring.mul_inverse_cancel_left _ _ (g.isUnit' x)])
  right_inv f := Subtype.ext (funext fun x => by
    show Ring.inverse (g x) * (g x * f.1 x * Ring.inverse (g x)) * g x = f.1 x
    rw [← mul_assoc, Ring.inverse_mul_cancel_right _ _ (g.isUnit' x),
      Ring.inverse_mul_cancel_left _ _ (g.isUnit' x)])

end Published2.GaugeTheory
