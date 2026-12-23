/-
The flux through the cusps of the variation of the Chern–Simons density.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.Derivative

/-!
# The variation formula

In a family of gauges triangular at the cusps the derivative of the Chern–Simons integral is
minus the sum over the cusps of `L w₀ · L' w₁ - L w₁ · L' w₀`, where `L` is the linear exponent
and `w₀`, `w₁` are generators of the lattice of the cusp that form a positive basis.  By Stokes'
theorem only the differential of a cut-off in the cusps contributes.

## Main results

* `VolumeConjecture.Expansion.hasDerivAt_chernSimonsIntegral`
-/

noncomputable section

open MeasureTheory Set Filter Topology ContinuousAlternatingMap
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding IsCuspSystem cuspTranslation tangentBasis
  contDiffAt_coordinateMap coordinateMap_pos isCompact_slab)

/-- The step in the height above `T`. -/
def heightStep (T t : ℝ) : ℝ := Real.smoothTransition (t / T - 1)

/-- The step in the height is of class two. -/
theorem contDiff_heightStep (T : ℝ) : ContDiff ℝ 2 (heightStep T) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)

/-- The step is zero below the height. -/
theorem heightStep_eq_zero {T t : ℝ} (hT : 0 < T) (h : t ≤ T) : heightStep T t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hT]; exact h)

/-- The step is one above twice the height. -/
theorem heightStep_eq_one {T t : ℝ} (hT : 0 < T) (h : 2 * T ≤ t) : heightStep T t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hT]; linarith)

/-- The step has derivative zero off the interval from the height to its double. -/
theorem deriv_heightStep_eq_zero {T t : ℝ} (hT : 0 < T) (h : t ≤ T ∨ 2 * T ≤ t) :
    deriv (heightStep T) t = 0 := by
  have hd := ((contDiff_heightStep T).differentiable two_ne_zero t).hasDerivAt
  rcases h with h | h
  · exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ (0 : ℝ)).congr
        (fun u hu => heightStep_eq_zero hT (le_trans hu h)) (heightStep_eq_zero hT h))
  · exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ (1 : ℝ)).congr
        (fun u hu => heightStep_eq_one hT (le_trans h hu)) (heightStep_eq_one hT h))

/-- The integral of the derivative of the step is one. -/
theorem integral_deriv_heightStep {T : ℝ} (hT : 0 < T) : ∫ t, deriv (heightStep T) t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc T (2 * T)) fun t ht =>
      deriv_heightStep_eq_zero hT (by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
        exact ht.imp id le_of_lt),
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (contDiff_heightStep T).differentiable two_ne_zero t)
      ((contDiff_heightStep T).continuous_deriv one_le_two |>.intervalIntegrable _ _),
    heightStep_eq_one hT le_rfl, heightStep_eq_zero hT le_rfl, sub_zero]

/-- A real linear map of `ℂ` by its values at `1` and `i`. -/
theorem apply_eq_re_add_im (l : ℂ →L[ℝ] ℂ) (z : ℂ) :
    l z = (z.re : ℂ) * l 1 + (z.im : ℂ) * l Complex.I := by
  conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {H : ι → SL(2, ℂ)}
  {ht T : ι → ℝ} {w : ι → Fin 2 → ℂ} {G : ℝ → UpperHalfSpace → SL(2, ℂ)} {J : Set ℝ}
  {L : ℝ → ι → ℂ →L[ℝ] ℂ} {L' : ι → ℂ →L[ℝ] ℂ} {s : ℝ} {U F : Set UpperHalfSpace}

/-- The exterior product of the differential of the weight of a cusp and the 2-form. -/
def cuspFlux (H : ι → SL(2, ℂ)) (w : ι → Fin 2 → ℂ) (T : ι → ℝ)
    (η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) (i : ι) : UpperHalfSpace → ℂ :=
  hyperbolicDensity fun y =>
    wedgeValue (fderiv ℝ (cutoffWeight (H i) (w i) (T i)) y) (η y) tangentBasis

/-- The weight of a cusp is differentiable on the half-space. -/
theorem differentiableAt_cutoffWeight (i : ι) (p : UpperHalfSpace) :
    DifferentiableAt ℝ (cutoffWeight (H i) (w i) (T i)) (coords p) :=
  (contDiffAt_cutoffWeight _ _ _ p.t_pos).differentiableAt (by norm_num)

/-- The flux of a form of class one is continuous. -/
theorem continuous_cuspFlux {η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ}
    (hη : ContDiffOn ℝ 1 η {y | 0 < y.2}) (i : ι) : Continuous (cuspFlux H w T η i) := by
  refine ((continuous_snd.comp continuous_coords).pow 3).smul ?_
  have h0 : ContinuousOn (fun y => fderiv ℝ (cutoffWeight (H i) (w i) (T i)) y) {y | 0 < y.2} :=
    ContDiffOn.continuousOn_fderiv_of_isOpen
      (fun y hy => (contDiffAt_cutoffWeight _ _ _ hy).contDiffWithinAt) isOpen_upperHalf one_le_two
  have h1 : ContinuousOn
      (fun y => (fderiv ℝ (cutoffWeight (H i) (w i) (T i)) y).smulRight (η y)) {y | 0 < y.2} :=
    ((ContinuousLinearMap.smulRightL ℝ (ℂ × ℝ)
      ((ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)).continuous.comp_continuousOn h0).clm_apply hη.continuousOn
  have h2 : ContinuousOn (fun y => alternatizeUncurryFin
      ((fderiv ℝ (cutoffWeight (H i) (w i) (T i)) y).smulRight (η y)) tangentBasis)
      {y | 0 < y.2} :=
    ((apply ℝ (ℂ × ℝ) ℂ tangentBasis).continuous.comp
      (alternatizeUncurryFinCLM ℝ _ _).continuous).comp_continuousOn h1
  exact h2.comp_continuous continuous_coords fun p => p.t_pos

variable (hJ : IsOpen J) (hG : ContDiffOn ℝ 3 (familyEntries G) (J ×ˢ {y | 0 < y.2}))
  (hg : ∀ r ∈ J, IsTriangularGauge Γ H T (G r) (L r)) (hs : s ∈ J)
include hJ hG hg hs

/-- The flux of one cusp in its coordinate. -/
theorem cuspFlux_moebius (i : ι) (hT : 0 < T i) (hL : HasDerivAt (fun r => L r i) (L' i) s)
    (q : UpperHalfSpace) :
    cuspFlux H w T (variationForm G s) i (moebius (H i) q) =
      q.t ^ 3 • ((latticeWeight (w i) q.z * deriv (heightStep (T i)) q.t) •
        -(L s i 1 * L' i Complex.I - L s i Complex.I * L' i 1)) := by
  simp only [cuspFlux]
  rw [hyperbolicDensity_wedgeValue_moebius (H i) q (differentiableAt_cutoffWeight i _)]
  have hev : (fun y => cutoffWeight (H i) (w i) (T i) (coordinateMap (moebius (H i)) y))
      =ᶠ[𝓝 (coords q)] fun y => latticeWeight (w i) y.1 * heightStep (T i) y.2 := by
    rw [EventuallyEq, ← map_coords_nhds, eventually_map]
    refine Eventually.of_forall fun x => ?_
    rw [coordinateMap_coords, cutoffWeight, coordinateMap_coords,
      show (moebius (H i))⁻¹ (moebius (H i) x) = x from (moebius (H i)).symm_apply_apply x,
      heightStep]
  rw [hev.fderiv_eq]
  have hprod : HasFDerivAt
      (fun y : ℂ × ℝ => latticeWeight (w i) y.1 * heightStep (T i) y.2) _ (coords q) :=
    ((((contDiff_latticeWeight (w i)).differentiable (by simp)) _).hasFDerivAt.comp
      (coords q) hasFDerivAt_fst).mul
        ((((contDiff_heightStep (T i)).differentiable two_ne_zero) _).hasDerivAt.comp_hasFDerivAt
          (coords q) hasFDerivAt_snd)
  rcases lt_or_ge (T i) q.t with hq | hq
  · rw [wedgeValue_horizontal _ _ (-(L s i 1 * L' i Complex.I - L s i Complex.I * L' i 1))
      fun v => ?_]
    · congr 2
      rw [hprod.fderiv]
      simp
    · rw [variationForm_moebius hJ hG hg hs i hL hq]
      simp only [apply_eq_re_add_im (L s i) (v 0).1, apply_eq_re_add_im (L s i) (v 1).1,
        apply_eq_re_add_im (L' i) (v 0).1, apply_eq_re_add_im (L' i) (v 1).1]
      push_cast
      ring
  · have hz : fderiv ℝ (fun y => latticeWeight (w i) y.1 * heightStep (T i) y.2) (coords q)
        = 0 := by
      rw [hprod.fderiv]
      simp [heightStep_eq_zero hT hq, deriv_heightStep_eq_zero hT (Or.inl hq)]
    rw [hz]
    simp [wedgeValue, alternatizeUncurryFin_apply, deriv_heightStep_eq_zero hT (Or.inl hq)]

/-- The flux of one cusp has compact support. -/
theorem hasCompactSupport_cuspFlux (i : ι) (hT : 0 < T i) (hw : pairDet (w i) ≠ 0)
    (hL : HasDerivAt (fun r => L r i) (L' i) s) :
    HasCompactSupport (cuspFlux H w T (variationForm G s) i) := by
  refine HasCompactSupport.intro ((isCompact_slab (isCompact_closedBall (0 : ℂ)
    (‖w i 0‖ + ‖w i 1‖)) hT (b := 2 * T i)).image (moebius (H i)).continuous) fun p hp => ?_
  obtain ⟨q, rfl⟩ : ∃ q, moebius (H i) q = p := ⟨_, (moebius (H i)).apply_symm_apply p⟩
  rw [cuspFlux_moebius hJ hG hg hs i hT hL q]
  by_cases h1 : latticeWeight (w i) q.z = 0
  · simp only [h1, zero_mul, zero_smul, smul_zero]
  · by_cases h2 : T i ≤ q.t ∧ q.t ≤ 2 * T i
    · refine absurd ⟨q, ⟨mem_closedBall_zero_iff.2 ?_, h2.1, h2.2⟩, rfl⟩ hp
      exact norm_le_of_latticeWeight_ne_zero hw h1
    · rw [not_and_or, not_le, not_le] at h2
      simp [deriv_heightStep_eq_zero hT (h2.imp le_of_lt le_of_lt)]

/-- The integral of the flux of one cusp. -/
theorem integral_cuspFlux (i : ι) (hT : 0 < T i) (hdet : 0 < pairDet (w i))
    (hL : HasDerivAt (fun r => L r i) (L' i) s) :
    ∫ p, cuspFlux H w T (variationForm G s) i p =
      -(L s i (w i 0) * L' i (w i 1) - L s i (w i 1) * L' i (w i 0)) := by
  rw [← (measurePreserving_isometryEquiv (moebius (H i))).integral_comp
    (moebius (H i)).toHomeomorph.measurableEmbedding]
  simp only [cuspFlux_moebius hJ hG hg hs i hT hL]
  set φ : ℂ × ℝ → ℂ := fun y => (latticeWeight (w i) y.1 * deriv (heightStep (T i)) y.2) •
    -(L s i 1 * L' i Complex.I - L s i Complex.I * L' i 1) with hφ
  refine ((SpineCalculus.InfinitesimalRigidity.integral_comp_coords
    fun y => y.2 ^ 3 • φ y).trans ?_)
  rw [setIntegral_congr_fun isOpen_upperHalf.measurableSet (g := φ) fun y hy => by
    have hy' : (0 : ℝ) < y.2 := hy
    simp only [smul_smul]
    rw [one_div_mul_cancel (pow_ne_zero 3 hy'.ne'), one_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [hφ, deriv_heightStep_eq_zero hT (t := y.2) (Or.inl ((not_lt.1 hy).trans hT.le))]]
  rw [hφ]
  simp only
  rw [integral_smul_const, Measure.volume_eq_prod, integral_prod_mul,
    integral_latticeWeight hdet.ne', abs_of_pos hdet, integral_deriv_heightStep hT, mul_one,
    apply_eq_re_add_im (L s i) (w i 0), apply_eq_re_add_im (L s i) (w i 1),
    apply_eq_re_add_im (L' i) (w i 0), apply_eq_re_add_im (L' i) (w i 1), Complex.real_smul,
    pairDet]
  push_cast
  ring

variable [Fintype ι]

/-- Stokes' theorem for the 2-form below the cusps. -/
theorem setIntegral_variationDensity (hu : IsUnfolding Γ U)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (hF : IsFundamentalDomain Γ F volume)
    (hsys : IsCuspSystem Γ H ht) (hT : ∀ i, ht i ≤ T i)
    (hlat : ∀ i l, cuspTranslation (H i) l ∈ Γ ↔ ∃ m n : ℤ, l = m * w i 0 + n * w i 1)
    (hw : ∀ i, pairDet (w i) ≠ 0) :
    ∫ p in F, variationDensity G s p =
      ∫ p in F, hyperbolicDensity (fun y => wedgeValue (fderiv ℝ (cuspCutoff Γ H w T) y)
        (variationForm G s y) tangentBasis) p := by
  have := hu.countable
  have hTpos : ∀ i, 0 < T i := fun i => (hsys.pos i).trans_le (hT i)
  obtain ⟨K, hK, hcov⟩ := hsys.exists_isCompact_above fun i => 2 * T i
  set χ := cuspCutoff Γ H w T with hχ
  have hone : ∀ p, (∀ γ : Γ, γ • p ∉ K) → χ (coords p) = 1 := fun p hp =>
    cuspCutoff_eq_one hsys hlat hw hT hcov hp
  set η := variationForm G s with hη
  have hηc : ContDiffOn ℝ 1 η {y | 0 < y.2} := contDiffOn_variationForm hJ hG hs
  have hηinv : IsInvariantForm Γ η := isInvariantForm_variationForm_family hJ hG hg hs
  have hχat : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ 2 χ y := fun y hy =>
    contDiffAt_cuspCutoff hu hsys hw hTpos (UpperHalfSpace.mk y.1 y.2 hy)
  set ζ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ := fun y => (1 - χ y) • η y with hζ
  have hζc : ContDiffOn ℝ 1 ζ {y | 0 < y.2} :=
    (ContDiffOn.sub contDiffOn_const fun y hy =>
      ((hχat y hy).of_le (by norm_num)).contDiffWithinAt).smul hηc
  have hζinv : IsInvariantForm Γ ζ := fun γ p => by
    simp only [hζ, hχ, cuspCutoff_smul γ p]
    rw [← hηinv γ p]
    rfl
  have hζK : ∀ p, (∀ γ : Γ, γ • p ∉ K) → ζ (coords p) = 0 := fun p hp => by
    simp only [hζ, hone p hp, sub_self]
    exact zero_smul ℝ (η (coords p))
  have hstokes := setIntegral_extDeriv_eq_zero hu hor hF hζinv hζc hK hζK
  set dζ := hyperbolicDensity fun y => extDeriv ζ y tangentBasis with hdζ
  set tot := hyperbolicDensity fun y => wedgeValue (fderiv ℝ χ y) (η y) tangentBasis with htot
  set f := variationDensity G s with hf
  have hsplit : ∀ p, dζ p = f p - tot p := fun p => by
    have hd := ((hχat _ p.t_pos).differentiableAt (by norm_num))
    have hηd := (hηc.contDiffAt (isOpen_upperHalf.mem_nhds p.t_pos)).differentiableAt one_ne_zero
    have hχf : χ (coords p) • f p = 0 := by
      by_cases hp : χ (coords p) = 0
      · rw [hp, zero_smul]
      · rw [hf, variationDensity_eq_zero_of_cutoff hJ hG hg hs hor hw hTpos hp, smul_zero]
    simp only [hdζ, htot, hyperbolicDensity, hf, variationDensity, ← hη, extDeriv, wedgeValue, hζ]
      at hχf ⊢
    have h1 : HasFDerivAt (fun y => 1 - χ y) (-fderiv ℝ χ (coords p)) (coords p) :=
      hd.hasFDerivAt.const_sub 1
    rw [fderiv_fun_smul h1.differentiableAt hηd, h1.fderiv, alternatizeUncurryFin_add,
      alternatizeUncurryFin_smul, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, sub_smul, one_smul, smul_add, smul_sub,
      smul_comm (p.t ^ 3) (χ (coords p)), hχf, sub_zero, sub_eq_add_neg, ← smul_neg]
    congr 2
    rw [← ContinuousAlternatingMap.neg_apply, ← alternatizeUncurryFinCLM_apply,
      ← alternatizeUncurryFinCLM_apply, ← map_neg]
    refine congrArg (fun B => (alternatizeUncurryFinCLM ℝ (ℂ × ℝ) ℂ B) tangentBasis) ?_
    exact ContinuousLinearMap.ext fun u => by simp
  have hdζc : Continuous dζ := by
    refine ((continuous_snd.comp continuous_coords).pow 3).smul ?_
    exact (((apply ℝ (ℂ × ℝ) ℂ tangentBasis).continuous.comp
      (alternatizeUncurryFinCLM ℝ _ _).continuous).comp_continuousOn
        (hζc.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl)).comp_continuous
          continuous_coords fun p => p.t_pos
  have hdζK : ∀ p, (∀ γ : Γ, γ • p ∉ K) → dζ p = 0 := fun p hp => by
    have hev : ∀ᶠ q in 𝓝 p, ∀ γ : Γ, γ • q ∉ K := by
      classical
      obtain ⟨S, hS⟩ := exists_finset_eventually_notMem hu hK p
      have h2 : ∀ᶠ q in 𝓝 p, ∀ γ ∈ S, γ • q ∉ K := by
        rw [Finset.eventually_all]
        exact fun γ _ => (γ.1.continuous.continuousAt (x := p)).eventually
          (hK.isClosed.isOpen_compl.mem_nhds (hp γ))
      filter_upwards [hS, h2] with q h1 h2 γ
      exact if hγ : γ ∈ S then h2 γ hγ else h1 γ hγ
    have he : ζ =ᶠ[𝓝 (coords p)] fun _ => 0 := by
      rw [EventuallyEq, ← map_coords_nhds, eventually_map]
      exact hev.mono fun q hq => hζK q hq
    simp [hdζ, hyperbolicDensity, extDeriv, he.fderiv_eq, alternatizeUncurryFin_apply]
  have hfint : IntegrableOn f F := integrableOn_of_invariant hF
    (continuous_variationDensity hJ hG hs) (variationDensity_smul hJ hG hg hs hor) hK fun p hp =>
      variationDensity_eq_zero_of_cutoff hJ hG hg hs hor hw hTpos
        (show χ (coords p) ≠ 0 by rw [hone p hp]; exact one_ne_zero)
  have hdζint : IntegrableOn dζ F := integrableOn_of_invariant hF hdζc
    ((hζinv.extDeriv hζc).hyperbolicDensity_smul hor) hK hdζK
  have e : tot = fun p => f p - dζ p := funext fun p => by rw [hsplit]; abel
  rw [e, integral_sub hfint hdζint, hdζ, hstokes, sub_zero]

/-- The exterior product with the differential of the cut-off, unfolded. -/
theorem wedgeValue_cuspCutoff_eq_tsum (hu : IsUnfolding Γ U)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (hsys : IsCuspSystem Γ H ht)
    (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, 0 < T i) (p : UpperHalfSpace) :
    hyperbolicDensity (fun y => wedgeValue (fderiv ℝ (cuspCutoff Γ H w T) y)
        (variationForm G s y) tangentBasis) p =
      ∑' γ : Γ, ∑ i, cuspFlux H w T (variationForm G s) i (γ • p) := by
  obtain ⟨S, hS, hS'⟩ := exists_cuspCutoff_eq_sum hu hsys hw hT p
  simp only [cuspFlux, hyperbolicDensity_wedgeValue_smul
    (isInvariantForm_variationForm_family hJ hG hg hs) hor _ p (differentiableAt_cutoffWeight _ _)]
  rw [tsum_eq_sum (s := S) fun γ hγ => Finset.sum_eq_zero fun i _ => by
    rw [(hS' γ hγ i).fderiv_eq]
    simp [wedgeValue, alternatizeUncurryFin_apply]]
  have hdiff : ∀ (γ : Γ) i, DifferentiableAt ℝ (fun y => cutoffWeight (H i) (w i) (T i)
      (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) (coords p) := fun γ i => by
    have h := differentiableAt_cutoffWeight (H := H) (w := w) (T := T) i (γ • p)
    rw [show coords (γ • p) = coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords p)
      from (coordinateMap_coords _ p).symm] at h
    exact h.comp (coords p) (differentiableAt_coordinateMap _ p)
  simp only [← Finset.smul_sum, ← ContinuousAlternatingMap.sum_apply, ← wedgeValue_sum]
  simp only [hyperbolicDensity]
  congr 3
  rw [hS.fderiv_eq, fderiv_fun_sum fun γ _ => DifferentiableAt.fun_sum fun i _ => hdiff γ i]
  exact Finset.sum_congr rfl fun γ _ => fderiv_fun_sum fun i _ => hdiff γ i

/-- **The variation formula**: the derivative of the integral of the density over a fundamental
domain is minus the sum over the cusps of the determinants of the periods of `L` and `L'`. -/
theorem hasDerivAt_chernSimonsIntegral (hu : IsUnfolding Γ U)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (hF : IsFundamentalDomain Γ F volume)
    (hsys : IsCuspSystem Γ H ht) (hT : ∀ i, ht i ≤ T i)
    (hlat : ∀ i l, cuspTranslation (H i) l ∈ Γ ↔ ∃ m n : ℤ, l = m * w i 0 + n * w i 1)
    (hdet : ∀ i, 0 < pairDet (w i)) (hL : ∀ i, HasDerivAt (fun r => L r i) (L' i) s) :
    HasDerivAt (fun r => chernSimonsIntegral (G r) F)
      (-∑ i, (L s i (w i 0) * L' i (w i 1) - L s i (w i 1) * L' i (w i 0))) s := by
  have := hu.countable
  have hw : ∀ i, pairDet (w i) ≠ 0 := fun i => (hdet i).ne'
  have hTpos : ∀ i, 0 < T i := fun i => (hsys.pos i).trans_le (hT i)
  have hint : ∀ r, chernSimonsIntegral (G r) F =
      ∫ p in F, hyperbolicDensity (chernSimonsDensity (G r)) p := fun r =>
    setIntegral_image_coords _ hF.nullMeasurableSet
  simp only [hint]
  refine (hasDerivAt_setIntegral_density hJ hG hg hs hu hor hF hsys hT hlat hw).congr_deriv ?_
  have hc := fun i => continuous_cuspFlux (H := H) (w := w) (T := T)
    (contDiffOn_variationForm hJ hG hs) i
  have hsupp := fun i => hasCompactSupport_cuspFlux hJ hG hg hs i (hTpos i) (hw i) (hL i)
  rw [setIntegral_variationDensity hJ hG hg hs hu hor hF hsys hT hlat hw]
  simp only [wedgeValue_cuspCutoff_eq_tsum hJ hG hg hs hu hor hsys hw hTpos]
  rw [setIntegral_tsum_smul hF (continuous_finsetSum _ fun i _ => hc i)
      (HasCompactSupport.intro (isCompact_iUnion fun i => hsupp i) fun p hp =>
        Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun hm =>
          hp (mem_iUnion.2 ⟨i, hm⟩)),
    integral_finsetSum _ fun i _ => (hc i).integrable_of_hasCompactSupport (hsupp i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_cuspFlux hJ hG hg hs i (hTpos i) (hdet i) (hL i)

end VolumeConjecture.Expansion

end
