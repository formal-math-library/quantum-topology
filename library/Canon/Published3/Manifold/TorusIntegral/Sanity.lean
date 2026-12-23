/-
Tests of the integral over a parametrised torus.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Manifold.Integral
import Canon.Published3.Manifold.TorusIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Tests for the integral over a parametrised torus

The integral is the one over the flat torus, vanishes on exact forms and is `4 π²` for the product
of the angles on the product of two circles.
-/

namespace Published3

namespace TorusIntegralTests

open Set MeasureTheory Manifold
open scoped ContDiff

/-- The integral of the area form of the plane over the unit square is one. -/
theorem torusIntegral_square {η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ p v, η p v = (v 0).1 * (v 1).2 - (v 1).1 * (v 0).2) :
    torusIntegral 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) id η = 1 := by
  have h : ∀ p, pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (N := ℝ × ℝ) id η p
      ![(1, 0), (0, 1)] = 1 := fun p =>
    (congrArg (fun ζ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![(1, 0), (0, 1)]) (congrFun (pullback_id
      (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) η) p)).trans (by simp [hη])
  refine (integral_congr_ae (ae_of_all _ h)).trans ?_
  rw [setIntegral_const, Icc_prod_eq, Measure.volume_eq_prod, Measure.real, Measure.prod_prod]
  simp

/-- For the standard parametrisation of the flat torus the integral is that over the oriented
manifold. -/
theorem torusIntegral_flatTorus {η : (x : FlatTorus 2) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 2) η) : torusIntegral (𝓡 2) (fun p => FlatTorus.proj !₂[p.1, p.2]) η =
      Manifold.integral (𝓡 2) (FlatTorus.orientation 2) η := by
  have hc : Continuous (FlatTorus.pullback η) := ((FlatTorus.isSmoothForm_iff η).1 hη).continuous
  have h : Manifold.integral (𝓡 2) (FlatTorus.orientation 2) η =
      ∫ z in {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        FlatTorus.pullback η z (fun i => EuclideanSpace.single i (1 : ℝ)) := by
    unfold Manifold.integral
    rw [dif_pos finrank_euclideanSpace_fin.symm]
    exact chartSum_flatTorus 2 hc (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)))
      (chartPartition (𝓡 2) (FlatTorus 2)).1.toPartitionOfUnity id
      (chartPartition_isSubordinate (𝓡 2))
  obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ p : ℝ × ℝ, L p = !₂[p.1, p.2] :=
    ⟨(ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm,
      fun p => rfl⟩
  have hm : MeasurePreserving L volume volume := by
    rw [show ⇑L = WithLp.toLp 2 ∘ MeasurableEquiv.finTwoArrow.symm from funext hL]
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hd : ∀ p, pullback 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => FlatTorus.proj !₂[p.1, p.2]) η p
      ![(1, 0), (0, 1)] = FlatTorus.pullback η (L p) fun i => EuclideanSpace.single i (1 : ℝ) := by
    intro p
    have e : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (FlatTorus.proj ∘ L) p
        (L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      have h1 := ((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero :
        MDifferentiableAt (𝓡 2) (𝓡 2) _ (L p)).hasMFDerivAt
      rw [FlatTorus.mfderiv_proj] at h1
      exact h1.comp p L.hasMFDerivAt
    have h' : (fun p : ℝ × ℝ => FlatTorus.proj !₂[p.1, p.2]) = FlatTorus.proj ∘ L :=
      funext fun p => congrArg FlatTorus.proj (hL p).symm
    rw [pullback_apply, h', e.mfderiv]
    show FlatTorus.pullback η !₂[p.1, p.2] (fun i => L ((![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) i)) = _
    rw [hL p]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hL]
  have hs : (Icc 0 1 : Set (ℝ × ℝ)) =ᵐ[volume] L ⁻¹' {z | ∀ i, z i ∈ Ico (0 : ℝ) 1} := by
    have : L ⁻¹' {z | ∀ i, z i ∈ Ico (0 : ℝ) 1} = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
      ext p
      simp [hL, Fin.forall_fin_two]
    rw [this, Icc_prod_eq]
    exact (Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc).symm
  rw [h, ← hm.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding, torusIntegral,
    setIntegral_congr_set hs]
  exact integral_congr_ae (ae_of_all _ hd)

/-- For a map with periods the integral of an exact form is zero. -/
theorem torusIntegral_extDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {F : ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F) (h₁ : ∀ p, F (p + (1, 0)) = F p)
    (h₂ : ∀ p, F (p + (0, 1)) = F p) {ζ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hζ : IsSmoothForm I ζ) : torusIntegral I F (Manifold.extDeriv I ζ) = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ,
    pullback 𝓘(ℝ, ℝ × ℝ) I F ζ = β := ⟨_, rfl⟩
  have hs : ContDiff ℝ ∞ β := (isSmoothForm_self_iff β).1 (hβ ▸ hζ.pullback hF)
  have hp : ∀ c, (∀ p, F (p + c) = F p) → ∀ p, β (p + c) = β p := by
    intro c hc p
    have h := congrFun (pullback_comp (f := fun p : ℝ × ℝ => p + c) (hF.mdifferentiable (by simp))
      (differentiable_id.add_const c).mdifferentiable ζ) p
    rw [show F ∘ (fun p : ℝ × ℝ => p + c) = F from funext hc, hβ] at h
    rw [h]
    have hm : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p => p + c) p = ContinuousLinearMap.id ℝ _ := by
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      rfl
    ext v
    show β (p + c) v = β (p + c) fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p => p + c) p (v i)
    rw [hm]
    rfl
  have hd : ∀ (v : ℝ × ℝ) p, HasFDerivAt (fun p => β p ![v]) (fderiv ℝ (fun p => β p ![v]) p) p :=
    fun v p => (((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![v]).contDiff.comp hs).differentiable
      (by simp) p).hasFDerivAt
  have hi : ∀ p, pullback 𝓘(ℝ, ℝ × ℝ) I F (Manifold.extDeriv I ζ) p ![(1, 0), (0, 1)] =
      fderiv ℝ (fun p => β p ![(0, 1)]) p (1, 0) +
        (-fderiv ℝ (fun p => β p ![(1, 0)]) p) (0, 1) := by
    intro p
    rw [← extDeriv_pullback hζ hF, hβ]
    exact (extDeriv_oneForm_apply (hs.differentiable (by simp) p) _ _).trans (sub_eq_add_neg _ _)
  rw [torusIntegral]
  refine (integral_congr_ae (ae_of_all _ hi)).trans ?_
  have hc : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun p => β p ![v] := fun v =>
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![v]).contDiff.comp hs
  have hc' : ∀ v w : ℝ × ℝ, Continuous fun p => fderiv ℝ (fun p => β p ![v]) p w := fun v w =>
    ((hc v).continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le (fun p => β p ![(0, 1)])
    (fun p => -β p ![(1, 0)]) _ _ 0 1 zero_le_one ∅ countable_empty (hc _).continuous.continuousOn
    (hc _).continuous.neg.continuousOn (fun p _ => hd _ p) (fun p _ => (hd _ p).neg)
    (((hc' _ _).add (hc' _ _).neg).continuousOn.integrableOn_compact isCompact_Icc)]
  have e₁ : ∀ y : ℝ, β (1, y) = β (0, y) := fun y => by simpa using hp _ h₁ (0, y)
  have e₂ : ∀ x : ℝ, β (x, 1) = β (x, 0) := fun x => by simpa using hp _ h₂ (x, 0)
  simp [e₁, e₂]

/-- The integral of the product of the forms of the angles over the product of two unit circles is
`4 π²`. -/
theorem torusIntegral_clifford {η : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ z v, η z v = ((v 0).1 / z.1).im * ((v 1).2 / z.2).im -
      ((v 1).1 / z.1).im * ((v 0).2 / z.2).im) :
    torusIntegral 𝓘(ℝ, ℂ × ℂ) (M := ℂ × ℂ) (fun p => (Complex.exp (2 * Real.pi * p.1 * Complex.I),
      Complex.exp (2 * Real.pi * p.2 * Complex.I))) η = 4 * Real.pi ^ 2 := by
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I))
      (Complex.exp (2 * Real.pi * t * Complex.I) * (2 * Real.pi * Complex.I)) t := fun t => by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi : ℂ)).mul_const
      Complex.I).cexp
  have hi : ∀ p : ℝ × ℝ, pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) (M := ℝ × ℝ) (N := ℂ × ℂ)
      (fun p => (Complex.exp (2 * Real.pi * p.1 * Complex.I),
        Complex.exp (2 * Real.pi * p.2 * Complex.I))) η p ![(1, 0), (0, 1)] = 4 * Real.pi ^ 2 := by
    intro p
    have hF := ((hc p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((hc p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    have e := hF.hasMFDerivAt.mfderiv
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ × ℂ => η (Complex.exp (2 * Real.pi * p.1 * Complex.I),
      Complex.exp (2 * Real.pi * p.2 * Complex.I)) fun i =>
        L ((![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) i)) e).trans ?_
    rw [hη]
    simp [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    ring
  refine (integral_congr_ae (ae_of_all _ hi)).trans ?_
  rw [setIntegral_const, Icc_prod_eq, Measure.volume_eq_prod, Measure.real, Measure.prod_prod]
  simp

end TorusIntegralTests

end Published3
