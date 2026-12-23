/-
Tests for the Dirichlet energy over hyperbolic 3-space.
-/
import Canon.Lemmas.Links2.HalfSpaceDerivative
import Canon.Published2.AdjointMetric.Sanity
import Canon.Published2.DirichletEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the Dirichlet energy

For a constant metric this is the Dirichlet energy of maps into a Euclidean space: it vanishes on
constant maps, the logarithm of the height has a differential of norm one, and the inner product of
a map with itself is its energy.  The isometries of hyperbolic 3-space, acting on the map and on the
metric, preserve the energy and the inner product.  For the metric of the adjoint bundle the squared
norm of the differential is that of Matsushima and Murakami.
-/

noncomputable section

namespace Published2.DirichletEnergySanity

open AdjointMetric DirichletEnergy FlatForm HalfSpaceDerivative Hyperbolic MeasureTheory
open scoped ENNReal Manifold MatrixGroups RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : UpperHalfSpace → F →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- The inner product of the differentials of two maps with known derivatives in coordinates. -/
theorem pairing_eq {U V : ℂ × ℝ → F} {L L' : ℂ × ℝ →L[ℝ] F} {p : UpperHalfSpace}
    (hU : HasFDerivAt U L (p.z, p.t)) (hV : HasFDerivAt V L' (p.z, p.t)) :
    pairing B (fun p => U (p.z, p.t)) (fun p => V (p.z, p.t)) p =
      p.t ^ 2 * (B p (L (1, 0)) (L' (1, 0)) + B p (L (Complex.I, 0)) (L' (Complex.I, 0)) +
        B p (L (0, 1)) (L' (0, 1))) := by
  simp only [pairing, (fderiv_extend U p).trans hU.fderiv, (fderiv_extend V p).trans hV.fderiv]

/-- Example. A constant map has no energy. -/
theorem energy_const (S : Set UpperHalfSpace) (c : F) : energy B S (fun _ => c) = 0 := by
  have h (p : UpperHalfSpace) : pairing B (fun _ => c) (fun _ => c) p = 0 := by
    simpa using pairing_eq B (hasFDerivAt_const c (p.z, p.t)) (hasFDerivAt_const c (p.z, p.t))
  simp [energy, h]

/-- The differential of a multiple of the logarithm of the height. -/
theorem hasFDerivAt_log (e : F) (p : UpperHalfSpace) :
    HasFDerivAt (fun q : ℂ × ℝ => Real.log q.2 • e)
      ((p.t⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight e) (p.z, p.t) :=
  ((hasFDerivAt_snd (𝕜 := ℝ) (p := (p.z, p.t))).log p.t_pos.ne').smul_const e

/-- Value. The differentials of two multiples of the logarithm of the height have the inner product
of the factors. -/
theorem pairing_log (e e' : F) (p : UpperHalfSpace) :
    pairing B (fun p => Real.log p.t • e) (fun p => Real.log p.t • e') p = B p e e' := by
  refine (pairing_eq B (hasFDerivAt_log e p) (hasFDerivAt_log e' p)).trans ?_
  have := p.t_pos.ne'
  simp
  field_simp

/-- Value. The logarithm of the height has a differential of norm one, so that its energy is the
volume. -/
theorem energy_log (S : Set UpperHalfSpace) (e : E) :
    energy (fun _ => innerₗ E) S (fun p => Real.log p.t • e) =
      ENNReal.ofReal (‖e‖ ^ 2) * volume S := by
  simp [energy, pairing_log]

/-- Value. The horizontal coordinate, in both directions of the plane, has the energy density `2
t²`. -/
theorem energy_z (S : Set UpperHalfSpace) :
    energy (fun _ => innerₗ ℂ) S (fun p => p.z) = ∫⁻ p in S, ENNReal.ofReal (2 * p.t ^ 2) := by
  have h (p : UpperHalfSpace) :
      pairing (fun _ => innerₗ ℂ) (fun p => p.z) (fun p => p.z) p = 2 * p.t ^ 2 := by
    refine (pairing_eq _ (hasFDerivAt_fst (𝕜 := ℝ) (p := (p.z, p.t))) hasFDerivAt_fst).trans ?_
    simp
    ring
  simp [energy, h]

/-- Value. The logarithm of the height and a horizontal coordinate are orthogonal, and two multiples
of the logarithm have the inner product of the factors times the volume. -/
theorem energyInner_log (S : Set UpperHalfSpace) (e e' : ℂ) :
    energyInner (fun _ => innerₗ ℂ) S (fun p => Real.log p.t • e) (fun p => p.z) = 0 ∧
      energyInner (fun _ => innerₗ ℂ) S (fun p => Real.log p.t • e) (fun p => Real.log p.t • e') =
        ⟪e, e'⟫ * (volume S).toReal := by
  have h (p : UpperHalfSpace) :
      pairing (fun _ => innerₗ ℂ) (fun p => Real.log p.t • e) (fun p => p.z) p = 0 := by
    refine (pairing_eq _ (hasFDerivAt_log e p) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p.z, p.t)))).trans
      ?_
    simp
  constructor
  · simp only [energyInner, h, integral_zero]
  · simp only [energyInner, pairing_log, innerₗ_apply_apply, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul]
    exact mul_comm _ _

/-- Property. The isometries of hyperbolic 3-space preserve the inner product of the differentials.
-/
theorem pairing_comp (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : UpperHalfSpace → F)
    (p : UpperHalfSpace) :
    pairing (B ∘ f) (u ∘ f) (v ∘ f) p = pairing B u v (f p) := by
  have h := sum_comp f p ((B (f p)).compl₁₂
    (fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0)
      ((f p).z, (f p).t)).toLinearMap
    (fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) v 0)
      ((f p).z, (f p).t)).toLinearMap)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  simp only [pairing, fderiv_extend_comp]
  exact h

/-- Property. The isometries of hyperbolic 3-space preserve the energy. -/
theorem energy_image (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (S : Set UpperHalfSpace)
    (u : UpperHalfSpace → F) : energy B (f '' S) u = energy (B ∘ f) S (u ∘ f) := by
  unfold energy
  simp only [pairing_comp]
  exact ((UpperHalfSpace.measurePreserving_isometryEquiv f).setLIntegral_comp_emb
    f.toHomeomorph.measurableEmbedding (fun p => ENNReal.ofReal (pairing B u u p)) S).symm

/-- Property. The isometries of hyperbolic 3-space preserve the inner product. -/
theorem energyInner_image (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (S : Set UpperHalfSpace)
    (u v : UpperHalfSpace → F) :
    energyInner B (f '' S) u v = energyInner (B ∘ f) S (u ∘ f) (v ∘ f) := by
  unfold energyInner
  simp only [pairing_comp]
  exact (UpperHalfSpace.measurePreserving_isometryEquiv f).setIntegral_image_emb
    f.toHomeomorph.measurableEmbedding (fun p => pairing B u v p) S

/-- The squared norm of the differential of a map into a Euclidean space. -/
theorem pairing_euclidean (u : UpperHalfSpace → E) (p : UpperHalfSpace) :
    pairing (fun _ => innerₗ E) u u p = p.t ^ 2 *
      (‖fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0) (p.z, p.t)
          (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0) (p.z, p.t)
          (Complex.I, 0)‖ ^ 2 +
        ‖fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0) (p.z, p.t)
          (0, 1)‖ ^ 2) := by
  simp only [pairing, innerₗ_apply_apply, real_inner_self_eq_norm_sq]

/-- Property. The inner product of a map into a Euclidean space with itself is its energy. -/
theorem energyInner_self [CompleteSpace E] (S : Set UpperHalfSpace) (u : UpperHalfSpace → E) :
    energyInner (fun _ => innerₗ E) S u u = (energy (fun _ => innerₗ E) S u).toReal := by
  borelize E
  have hc : Measurable fun p : UpperHalfSpace => (p.z, p.t) :=
    UpperHalfSpace.continuous_coords.measurable
  have hm (v : ℂ × ℝ) : Measurable fun p : UpperHalfSpace =>
      ‖fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0) (p.z, p.t) v‖ ^ 2 :=
    ((measurable_fderiv_apply_const ℝ _ v).comp hc).norm.pow_const 2
  have hp : Measurable (pairing (fun _ => innerₗ E) u u) := by
    rw [funext (pairing_euclidean u)]
    exact (hc.snd.pow_const 2).mul (((hm _).add (hm _)).add (hm _))
  refine integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => ?_)
    hp.aestronglyMeasurable
  rw [pairing_euclidean]
  positivity

attribute [local instance] halfSpaceChart

/-- Property. For the metric of the adjoint bundle the squared norm of the differential `η` of a map
`u` is that of Matsushima and Murakami for the adjoint representation `ρ`.  The representation space
is identified with matrices by `L`, and its norm is the Frobenius norm. -/
theorem pairing_adjointMetric (ρ : SL(2, ℂ) →* F →L[ℝ] F) (L : F →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hL : ∀ v, ‖v‖ ^ 2 = (L v * (L v).conjTranspose).trace.re)
    (hρ : ∀ g v, L (ρ g v) = g.1 * L v * (g⁻¹).1) (u : UpperHalfSpace → F)
    (η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin 1]→L[ℝ] F)
    (hη : ∀ (x : UpperHalfSpace) (v : ℂ × ℝ), η x (fun _ => v) =
      fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0) (x.z, x.t) v)
    (x : UpperHalfSpace) :
    normSq ρ η x = pairing (fun p => (adjointMetric p).compl₁₂ L L) u u x := by
  obtain ⟨g, hg, h⟩ := HalfSpaceTests.exists_normSq_eq ρ (k := 1) x
  have h1 (v : ℂ × ℝ) : ‖ρ g⁻¹ (η x fun _ => (x.t • v : ℂ × ℝ))‖ ^ 2 = x.t ^ 2 * adjointMetric x
      (L (fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0) (x.z, x.t) v))
      (L (fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0) (x.z, x.t) v)) := by
    have h2 := AdjointMetricSanity.adjointMetric_smul_base g
    have h3 : g • UpperHalfSpace.mk 0 1 one_pos = x := hg
    rw [h3] at h2
    rw [hη, map_smul, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hL, hρ, inv_inv, h2]
  rw [h, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp, Fin.sum_univ_three]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h1 (1, 0)) (h1 (Complex.I, 0))) (h1 (0, 1))).trans
    ?_
  rw [← mul_add, ← mul_add]
  rfl

end Published2.DirichletEnergySanity

end
