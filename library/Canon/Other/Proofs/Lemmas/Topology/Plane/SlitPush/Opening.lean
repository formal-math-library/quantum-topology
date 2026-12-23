import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush.Profile

/-!
# The opening of a slit

A shear along the real axis takes the plane less the origin onto the plane less the segment from
`0` to `1`, moves only a sector about it, and near the origin takes the two rays of slope `± m`
linearly to a wedge at `1`.

## Main results

* `Canon.SlitPush.exists_opening`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Canon.SlitPush

/-- The sector about the segment in which points are moved. -/
def sector (c U : ℝ) : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re < U ∧ |ζ.im| < c * ζ.re}

/-- The shift along the axis that opens the origin to the slit. -/
def openingShift (c m : ℝ) (ψ : ℝ → ℝ) (ζ : ℂ) : ℝ :=
  if 0 < ζ.re then
    Real.smoothTransition ((c ^ 2 - (ζ.im / ζ.re) ^ 2) / (c ^ 2 - m ^ 2)) * ψ ζ.re
  else 0

variable {c U m : ℝ} {ψ : ℝ → ℝ}

/-- The opening moves only the sector. -/
theorem openingShift_support (hmc : m ^ 2 < c ^ 2) (hc : 0 < c) (hψ : ∀ u, U ≤ u → ψ u = 0)
    {ζ : ℂ} (hζ : openingShift c m ψ ζ ≠ 0) : ζ ∈ sector c U := by
  have hu : 0 < ζ.re := by by_contra h; exact hζ (if_neg h)
  simp only [openingShift, if_pos hu, ne_eq, mul_eq_zero, not_or] at hζ
  refine ⟨hu, not_le.1 fun h => hζ.2 (hψ _ h), not_le.1 fun h => hζ.1 ?_⟩
  refine Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.2 hmc).le)
  rw [sub_nonpos, div_pow, le_div_iff₀ (by positivity), ← mul_pow, ← sq_abs ζ.im]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- The opening is smooth off the origin. -/
theorem contDiffAt_openingShift (hmc : m ^ 2 < c ^ 2) (hc : 0 < c)
    (hψ : ∀ u, U ≤ u → ψ u = 0) (hψs : ContDiff ℝ ∞ ψ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (openingShift c m ψ) ζ := by
  rcases lt_trichotomy 0 ζ.re with hu | hu | hu
  · have e : openingShift c m ψ =ᶠ[𝓝 ζ] fun z : ℂ =>
        Real.smoothTransition ((c ^ 2 - (z.im / z.re) ^ 2) / (c ^ 2 - m ^ 2)) * ψ z.re := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu] with z hz
      exact if_pos hz
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact (Real.smoothTransition.contDiff.contDiffAt.comp ζ
      ((contDiffAt_const.sub ((Complex.imCLM.contDiff.contDiffAt.div
        Complex.reCLM.contDiff.contDiffAt hu.ne').pow 2)).div_const _)).mul
          (hψs.contDiffAt.comp ζ Complex.reCLM.contDiff.contDiffAt)
  · have him : ζ.im ≠ 0 := fun h => hζ (Complex.ext hu.symm h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const.mul Complex.continuous_re)
      (continuous_abs.comp Complex.continuous_im)).mem_nhds
        (show c * ζ.re < |ζ.im| by rw [← hu, mul_zero]; exact abs_pos.2 him)] with z hz
    by_contra h
    exact (openingShift_support hmc hc hψ h).2.2.not_gt hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hu] with z hz
    exact if_neg (not_lt.2 (le_of_lt hz))

/-- The opening keeps the order on the lines. -/
theorem one_add_fderiv_openingShift_pos (hmc : m ^ 2 < c ^ 2) (hc : 0 < c)
    (hψ : ∀ u, U ≤ u → ψ u = 0) (hψs : ContDiff ℝ ∞ ψ) (hψn : ∀ u, 0 ≤ u → 0 ≤ ψ u)
    (hψ' : ∀ u, -1 < deriv ψ u ∧ deriv ψ u ≤ 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    0 < 1 + fderiv ℝ (openingShift c m ψ) ζ 1 := by
  have hl : HasDerivAt (fun u : ℝ => openingShift c m ψ ⟨u, ζ.im⟩)
      (fderiv ℝ (openingShift c m ψ) ζ 1) ζ.re :=
    hasDerivAt_line (u := ζ.re) (v := ζ.im)
      ((contDiffAt_openingShift hmc hc hψ hψs hζ).differentiableAt (by simp))
  by_cases hu : 0 < ζ.re
  · set T : ℝ → ℝ := Real.smoothTransition
    set x := ζ.im / ζ.re with hx
    set q := (c ^ 2 - x ^ 2) / (c ^ 2 - m ^ 2)
    have hden : 0 < c ^ 2 - m ^ 2 := sub_pos.2 hmc
    have hl' : HasDerivAt (fun u : ℝ => openingShift c m ψ ⟨u, ζ.im⟩)
        (deriv T q * (2 * x ^ 2 / ζ.re / (c ^ 2 - m ^ 2)) * ψ ζ.re + T q * deriv ψ ζ.re)
        ζ.re := by
      have hev : (fun u : ℝ => openingShift c m ψ ⟨u, ζ.im⟩) =ᶠ[𝓝 ζ.re] fun u =>
          T ((c ^ 2 - (ζ.im / u) ^ 2) / (c ^ 2 - m ^ 2)) * ψ u := by
        filter_upwards [lt_mem_nhds hu] with u hu'
        exact if_pos hu'
      refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.mul ?_
        (hψs.differentiable (by simp) _).hasDerivAt) hev
      have h1' : HasDerivAt (fun u : ℝ => ζ.im / u) (-ζ.im / ζ.re ^ 2) ζ.re := by
        simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hu.ne').const_mul ζ.im
      refine HasDerivAt.comp ζ.re
        ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt ?_
      exact (((h1'.fun_pow 2).const_sub (c ^ 2)).div_const _).congr_deriv (by
        simp only [x]; field_simp; ring_nf; field_simp)
    rw [hl.unique hl']
    have hT : 0 ≤ deriv T q := Real.smoothTransition.monotone.deriv_nonneg
    have h0 : 0 ≤ deriv T q * (2 * x ^ 2 / ζ.re / (c ^ 2 - m ^ 2)) * ψ ζ.re :=
      mul_nonneg (mul_nonneg hT (by positivity)) (hψn _ hu.le)
    have h1' : -1 < T q * deriv ψ ζ.re := by
      obtain ⟨h2, h3⟩ := hψ' ζ.re
      have hT1 : T q ≤ 1 := Real.smoothTransition.le_one _
      have hT0 : 0 ≤ T q := Real.smoothTransition.nonneg _
      nlinarith
    linarith
  · have h0 : HasDerivWithinAt (fun u : ℝ => openingShift c m ψ ⟨u, ζ.im⟩) 0 (Iio ζ.re) ζ.re :=
      (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu' => if_neg fun h : 0 < u => hu (h.trans hu'))
        (if_neg hu)
    rw [(uniqueDiffWithinAt_Iio ζ.re).eq_deriv _ hl.hasDerivWithinAt h0]
    norm_num

/-- **The opening.** -/
theorem exists_opening (hm : 0 < m) (hmc : m < c) (hU : 1 < U) :
    ∃ (q : ℂ → ℝ) (d : ℝ), 0 < d ∧ d ≤ 1 ∧
      (∀ ζ ≠ 0, ContDiffAt ℝ ∞ q ζ ∧ 0 < 1 + fderiv ℝ q ζ 1) ∧
      (∀ ζ, q ζ ≠ 0 → ζ ∈ sector c U) ∧ (∀ ζ, 0 ≤ q ζ) ∧
      BijOn (shear q) {0}ᶜ (Complex.ofReal '' Icc 0 1)ᶜ ∧
      ∀ ζ : ℂ, 0 < ζ.re → ζ.re ≤ 1 → ζ.re + q ζ ≤ 1 + d * ζ.re ∧
        (|ζ.im| ≤ m * ζ.re → ζ.re + q ζ = 1 + d * ζ.re) := by
  obtain ⟨ψ, d, hψ, hd0, hd1, hψlin, hψzero, hψnn, hψ'⟩ := exists_profile hU
  have hc : 0 < c := hm.trans hmc
  have hmc2 : m ^ 2 < c ^ 2 := pow_lt_pow_left₀ hmc hm.le two_ne_zero
  have hT : ∀ x, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  set q := openingShift c m ψ
  have hsupp : ∀ ζ, q ζ ≠ 0 → ζ ∈ sector c U := fun ζ h => openingShift_support hmc2 hc hψzero h
  have hs : ∀ ζ ≠ 0, ContDiffAt ℝ ∞ q ζ ∧ 0 < 1 + fderiv ℝ q ζ 1 := fun ζ hζ =>
    ⟨contDiffAt_openingShift hmc2 hc hψzero hψ hζ,
      one_add_fderiv_openingShift_pos hmc2 hc hψzero hψ hψnn hψ' hζ⟩
  refine ⟨q, d, hd0, hd1, hs, hsupp, fun ζ => ?_, ?_, fun ζ hp hle => ?_⟩
  · by_cases hp : 0 < ζ.re
    · simp only [q, openingShift, if_pos hp]
      exact mul_nonneg (hT _).1 (hψnn _ hp.le)
    · simp [q, openingShift, hp]
  swap
  · have hI : ζ.re ∈ Icc (0 : ℝ) 1 := ⟨hp.le, hle⟩
    simp only [q, openingShift, if_pos hp]
    rw [← hψlin _ hI]
    have hle' := mul_le_of_le_one_left (hψnn _ hp.le)
      (hT ((c ^ 2 - (ζ.im / ζ.re) ^ 2) / (c ^ 2 - m ^ 2))).2
    refine ⟨by linarith, fun hv => ?_⟩
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_div_iff₀ (sub_pos.2 hmc2), one_mul]
    have : (ζ.im / ζ.re) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos hp]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).2 hv) 2
    linarith
  -- the axis
  have haxis : ∀ ζ : ℂ, ζ.im = 0 → 0 < ζ.re → ζ.re + q ζ = ζ.re + ψ ζ.re := fun ζ him hp => by
    simp only [q, openingShift, if_pos hp, him, zero_div]
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_div_iff₀ (sub_pos.2 hmc2)]; nlinarith
  have hneg : ∀ ζ : ℂ, ζ.re ≤ 0 → q ζ = 0 := fun ζ h => if_neg h.not_gt
  have hup : StrictMono fun u => u + ψ u :=
    strictMono_of_hasDerivAt_pos (fun u => (hasDerivAt_id' u).add
      (hψ.differentiable (by simp) u).hasDerivAt) fun u => by linarith [(hψ' u).1]
  have hup0 : (0 : ℝ) + ψ 0 = 1 := by simpa using hψlin 0 ⟨le_rfl, zero_le_one⟩
  have hline : ∀ v ≠ 0, Bijective fun u : ℝ => u + q ⟨u, v⟩ := fun v hv =>
    (strictMono_line (fun u => (hs _ fun h => hv (congrArg Complex.im h)).1.differentiableAt
      (by simp)) (fun u => (hs _ fun h => hv (congrArg Complex.im h)).2) (R := U) fun u hu => by
        by_contra h
        obtain ⟨h0, h1', -⟩ := hsupp ⟨u, v⟩ h
        simp only at h0 h1'
        rw [abs_of_pos h0] at hu
        linarith).2
  have hpos : ∀ ζ : ℂ, ζ.im = 0 → 0 < ζ.re → 1 < ζ.re + q ζ := fun ζ him hp => by
    rw [haxis ζ him hp]
    have := hup hp
    simp only at this
    linarith
  refine ⟨fun ζ hζ hmem => ?_, fun ζ hζ ξ hξ h => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := hmem
    have him : ζ.im = 0 := by simpa using (congrArg Complex.im e).symm
    have hre : ζ.re + q ζ = t := by simpa using (congrArg Complex.re e).symm
    by_cases hp : 0 < ζ.re
    · linarith [hpos ζ him hp, ht.2]
    · rw [hneg ζ (not_lt.1 hp), add_zero] at hre
      exact hζ (Complex.ext (le_antisymm (not_lt.1 hp) (hre ▸ ht.1)) him)
  · have him : ζ.im = ξ.im := by simpa using congrArg Complex.im h
    have hre : ζ.re + q ζ = ξ.re + q ξ := by simpa using congrArg Complex.re h
    refine Complex.ext ?_ him
    by_cases hv : ζ.im = 0
    · by_cases hp : 0 < ζ.re <;> by_cases hp' : 0 < ξ.re
      · rw [haxis ζ hv hp, haxis ξ (him ▸ hv) hp'] at hre
        exact hup.injective hre
      · rw [hneg ξ (not_lt.1 hp'), add_zero] at hre
        linarith [hpos ζ hv hp, not_lt.1 hp']
      · rw [hneg ζ (not_lt.1 hp), add_zero] at hre
        linarith [hpos ξ (him ▸ hv) hp', not_lt.1 hp]
      · rwa [hneg ζ (not_lt.1 hp), hneg ξ (not_lt.1 hp'), add_zero, add_zero] at hre
    · refine (hline ζ.im hv).1 ?_
      show ζ.re + q ⟨ζ.re, ζ.im⟩ = ξ.re + q ⟨ξ.re, ζ.im⟩
      rw [show (⟨ξ.re, ζ.im⟩ : ℂ) = ξ from Complex.ext rfl him]
      exact hre
  · by_cases hv : y.im = 0
    · by_cases hy0 : y.re < 0
      · exact ⟨y, fun h => by simp [mem_singleton_iff.1 h] at hy0,
          shear_of_eq_zero (hneg y hy0.le)⟩
      · have hy1 : 1 < y.re := not_le.1 fun h =>
          hy ⟨y.re, ⟨not_lt.1 hy0, h⟩, Complex.ext rfl hv.symm⟩
        have hM' : ψ (U + y.re) = 0 := hψzero _ (by linarith)
        obtain ⟨u, ⟨hu0, -⟩, hu⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ U + y.re by linarith)
          (f := fun u => u + ψ u) (continuous_id.add hψ.continuous).continuousOn
          (show y.re ∈ Icc ((0 : ℝ) + ψ 0) (U + y.re + ψ (U + y.re)) from
            ⟨by linarith, by linarith⟩)
        have hu0' : 0 < u := hu0.lt_of_ne fun h => by
          subst h
          simp only [zero_add] at hu hup0
          linarith
        refine ⟨⟨u, 0⟩, fun h => hu0'.ne' (congrArg Complex.re h), Complex.ext ?_ ?_⟩
        · rw [shear_re, haxis ⟨u, 0⟩ rfl hu0']
          exact hu
        · simp [hv]
    · obtain ⟨u, hu⟩ := (hline _ hv).2 y.re
      exact ⟨⟨u, y.im⟩, fun h => hv (congrArg Complex.im h),
        Complex.ext (by simpa using hu) (by simp)⟩

end Canon.SlitPush

end
