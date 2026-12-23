/-
Tests of homotopies of framings relative to infinity.
-/
import Canon.Lemmas.Links2.FramingAtInfinity.Integral
import Canon.Lemmas.Manifold3.KKT.EndGerm
import Canon.Manifold.FramingHomotopy
import Canon.Manifold.Models.TwistedTranslations
import Canon.Published2.FramingAtInfinity

/-!
# Tests of homotopies of framings relative to infinity

* Being homotopic is an equivalence relation on the framings that are standard at infinity.
* A framing turned by the exponential of a field of endomorphisms that vanishes near infinity is
  homotopic to the framing.
* The translations of `ℝ³ = S³ \ ∞` twisted by a map of degree one are not homotopic to the
  translations.
* Filled in at infinity, homotopic framings become homotopic framings of the whole manifold.
-/

namespace Published2.FramingAtInfinitySanity

open Set Manifold Manifold3.KKT FramingAtInfinity
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
  {τ₀ τ₁ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- Being homotopic relative to infinity is an equivalence relation on the framings that are
standard at infinity. -/
theorem equivalence_isHomotopic [T1Space M] (o : Orientation (𝓡 3) M)
    (e : EuclideanSpace ℝ (Fin 3) → M) :
    Equivalence fun τ₀ τ₁ :
        {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p //
          ∃ r, IsStandardAtInfinity o e r τ} => IsHomotopic o e τ₀.1 τ₁.1 where
  refl := fun ⟨τ, r, hs⟩ => isHomotopic_iff_exists_change.2
    ⟨r, hs, fun _ _ => 1, contMDiff_const, fun _ _ => one_pos.trans_eq LinearMap.det_id.symm,
      fun _ _ _ => rfl, fun _ => rfl, fun _ _ => frameMul_eq_self rfl⟩
  symm := fun ⟨r, F, hs, hF, hend⟩ => by
    have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : ℝ × M => (1 - q.1, q.2) :=
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ⟨r, fun t => F (1 - t), fun t => hs _, fun v => (hF v).comp hr.contMDiffOn fun _ h => h,
      fun p hp => by simpa using (hend p hp).symm⟩
  trans := fun {τ₀ τ₁ τ₂} h h' => by
    obtain ⟨r, hs, g, hg, hdet, h1, hg0, hend⟩ := isHomotopic_iff_exists_change.1 h
    obtain ⟨r', hs', g', hg', hdet', h1', hg0', hend'⟩ := isHomotopic_iff_exists_change.1 h'
    refine isHomotopic_iff_exists_change.2 ⟨min r r', hs.of_eqOn hs.1 (lt_min hs.2.1 hs'.2.1)
      (min_le_left _ _) fun _ _ => rfl, fun t x => g t x * g' t x, hg.clm_comp hg',
      fun t x => ?_, fun t w hw => ?_, fun x => ?_, fun p hp => ?_⟩
    · exact (mul_pos (hdet t x) (hdet' t x)).trans_eq (map_mul LinearMap.det _ _).symm
    · show g t (e w) * g' t (e w) = 1
      rw [h1 t w (hw.trans_le (min_le_left _ _)), h1' t w (hw.trans_le (min_le_right _ _)), mul_one]
    · show g 0 x * g' 0 x = 1
      rw [hg0, hg0', mul_one]
    · rw [← frameMul_frameMul (fun x => bijective_of_det_pos (hdet 1 x))
        (fun x => bijective_of_det_pos (hdet' 1 x)), ← hend' p hp]
      refine LinearEquiv.ext fun v => ?_
      have hb := bijective_of_det_pos (hdet' 1 p)
      rw [frameMul_apply _ _ hb, frameMul_apply _ _ hb, hend p hp]

set_option maxSynthPendingDepth 3 in
/-- A framing turned by the exponential of a smooth field of endomorphisms that vanishes near
infinity is homotopic to the framing. -/
theorem isHomotopic_exp [T1Space M] (hs : IsStandardAtInfinity o e r τ₀)
    {X : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ X)
    (h0 : ∀ w, ‖w‖ < r → X (e w) = 0) (h : ∀ p v, τ₁ p v = τ₀ p (NormedSpace.exp (X p) v)) :
    IsHomotopic o e τ₀ τ₁ := by
  have hexp : ContDiff ℝ ∞
      (NormedSpace.exp : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) → _) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hdet : ∀ Y : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < (NormedSpace.exp Y).det := fun Y => by
    let : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      NormedAlgebra.restrictScalars ℚ ℝ _
    have h2 : NormedSpace.exp Y =
        NormedSpace.exp ((2 : ℝ)⁻¹ • Y) * NormedSpace.exp ((2 : ℝ)⁻¹ • Y) := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← two_smul ℝ, smul_smul]
      norm_num
    have hd : (NormedSpace.exp Y).det = (NormedSpace.exp ((2 : ℝ)⁻¹ • Y)).det ^ 2 := by
      rw [h2, sq]
      exact map_mul LinearMap.det _ _
    have hu : IsUnit (NormedSpace.exp Y).det :=
      ((NormedSpace.isUnit_exp Y).map ContinuousLinearMap.toLinearMapRingHom).map LinearMap.det
    exact lt_of_le_of_ne (hd ▸ sq_nonneg _) hu.ne_zero.symm
  refine isHomotopic_iff_exists_change.2 ⟨r, hs, fun t x => NormedSpace.exp (t • X x),
    hexp.comp_contMDiff (contMDiff_fst.smul (hX.comp contMDiff_snd)), fun t x => hdet _,
    fun t w hw => ?_, fun x => ?_, fun p _ => LinearEquiv.ext fun v => ?_⟩
  · show NormedSpace.exp (t • X (e w)) = 1
    rw [h0 w hw, smul_zero, NormedSpace.exp_zero]
  · show NormedSpace.exp ((0 : ℝ) • X x) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  · refine (frameMul_apply τ₀ (fun x => NormedSpace.exp ((1 : ℝ) • X x))
      (bijective_of_det_pos (hdet _)) v).trans ?_
    rw [h, one_smul]

/-- Let `φ` be a parametrisation of `S³ \ ∞` by `ℝ³`.  The translations composed with a map of
degree one from `S³` to the rotations are standard at infinity, and they are not homotopic to the
translations. -/
theorem exists_not_isHomotopic :
    ∃ (e φ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (τ₀ τ₁ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧ range φ = {e 0}ᶜ ∧
      (∀ w, w ≠ 0 → φ (EuclideanGeometry.inversion 0 1 w) = e w) ∧
      (∀ x v, τ₀ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x v) ∧
      (∀ x v, τ₁ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (twistRotation x v)) ∧
      IsStandardAtInfinity (sphereOrientation 3) e (1 / 2) τ₀ ∧
      IsStandardAtInfinity (sphereOrientation 3) e (1 / 2) τ₁ ∧
      ¬ IsHomotopic (sphereOrientation 3) e τ₀ τ₁ := by
  obtain ⟨φ, e, hφ, he, hφi, hei, hφr, hglue, ho⟩ := exists_sphereEnd
  obtain ⟨τ, -, -, hτ, hs, -⟩ := exists_filledTranslations hφ he hφi hei hφr hglue ho
  have hne : ∀ x, φ x ≠ e 0 := fun x => (hφr ▸ mem_range_self x : φ x ∈ ({e 0}ᶜ : Set _))
  have hge : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ < 1 / 2 → sphereTwist φ (e w) = 1 := fun w hw => by
    refine sphereTwist_eq_one hφi ?_
    rintro ⟨x, hx, hxw⟩
    have hw0 : w ≠ 0 := fun h0 => hne x (h0 ▸ hxw)
    rw [← hglue w hw0] at hxw
    rw [mem_closedBall_zero_iff, hφi hxw, ← dist_zero_right,
      EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow,
      div_le_one (norm_pos_iff.2 hw0)] at hx
    linarith
  have hdet : ∀ p, 0 < (sphereTwist φ p).det := fun p => by
    by_cases h : ∃ x, φ x = p
    · obtain ⟨x, rfl⟩ := h
      rw [sphereTwist_apply hφi x]
      exact one_pos.trans_eq (det_twistRotation x).symm
    · rw [show sphereTwist φ p = 1 from Function.extend_apply' _ _ _ h]
      exact one_pos.trans_eq LinearMap.det_id.symm
  have hτ' : ∀ x v, frameMul τ (sphereTwist φ) (φ x) v = τ (φ x) (twistRotation x v) := by
    intro x v
    rw [frameMul_apply _ _ (bijective_sphereTwist hφi _), sphereTwist_apply hφi]
  refine ⟨e, φ, τ, frameMul τ (sphereTwist φ), hφ, hφi, hφr, hglue, hτ,
    fun x v => (hτ' x v).trans (hτ _ _), hs,
    isStandardAtInfinity_frameMul hs (contMDiff_sphereTwist hφ hφi) hdet hge, fun h => ?_⟩
  have h0 := h.integral_cubeTraceForm_eq_zero hφ.contMDiff hne hglue hτ'
  rw [integral_cubeTraceForm_twistRotation] at h0
  simp at h0

/-- Let `τ₀'` and `τ₁'` be framings of the whole manifold that fill `τ₀` and `τ₁` in the same way at
infinity.  If `τ₀` and `τ₁` are homotopic relative to infinity, then `τ₀'` and `τ₁'` are homotopic.
-/
theorem framingHomotopic_of_isFilledFraming [T1Space M] (h : IsHomotopic o e τ₀ τ₁)
    (h₀ : IsStandardAtInfinity o e r τ₀) (h₁ : IsStandardAtInfinity o e r τ₁) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρr : ρ < r)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {τ₀' τ₁' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hf₀ : IsFilledFraming e ρ f τ₀ τ₀') (hf₁ : IsFilledFraming e ρ f τ₁ τ₁')
    (hτ : IsFraming o τ₀') : FramingHomotopic o τ₀' τ₁' := by
  obtain ⟨r', hs, g, hg, hdet, h1, hg0, hend⟩ := isHomotopic_iff_exists_change.1 h
  have hb : ∀ t x, Function.Bijective (g t x) := fun t x => bijective_of_det_pos (hdet t x)
  refine ⟨fun t => frameMul τ₀' (g t), ?_, fun t => isFraming_frameMul hτ
    (hg.continuous.comp (continuous_const.prodMk continuous_id)) (hdet t),
    funext fun x => frameMul_eq_self (hg0 x), funext fun x => LinearEquiv.ext fun v => ?_⟩
  · have hc : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
        ((q.1.1 : ℝ), q.1.2) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)
    refine (hτ.1.comp ((continuous_snd.comp continuous_fst).prodMk
      ((hg.continuous.comp hc).clm_apply continuous_snd))).congr fun q => ?_
    exact congrArg (Bundle.TotalSpace.mk' _ _) (frameMul_apply τ₀' _ (hb _ _) _).symm
  · show frameMul τ₀' (g 1) x v = τ₁' x v
    by_cases hx : x ∈ e '' Metric.closedBall 0 ρ
    · obtain ⟨w, hw, rfl⟩ := hx
      have hwr : ‖w‖ < r := (mem_closedBall_zero_iff.1 hw).trans_lt hρr
      have hg1 : g 1 (e w) = 1 := by
        rcases eq_or_ne w 0 with rfl | hw0
        · exact h1 1 0 (by simpa using hs.2.1)
        · refine ContinuousLinearMap.ext fun u => (τ₀ (e w)).injective ?_
          rw [← frameMul_apply τ₀ _ (hb 1 _), hend _ (ne_zero_of_standard h₀.1 h₀.2.2.1 hw0 hwr),
            h₁.2.2.2.2.2 w hw0 hwr, ← h₀.2.2.2.2.2 w hw0 hwr]
          rfl
      rw [frameMul_eq_self hg1, hf₀.2 w hw, hf₁.2 w hw]
    · have hx0 : x ≠ e 0 := fun h => hx ⟨0, Metric.mem_closedBall_self hρ, h.symm⟩
      rw [frameMul_apply _ _ (hb 1 x), hf₀.1 x hx, hf₁.1 x hx, ← hend x hx0,
        frameMul_apply _ _ (hb 1 x)]

end Published2.FramingAtInfinitySanity
