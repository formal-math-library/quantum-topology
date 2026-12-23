import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homeomorphisms along rays

A lengthening of the vectors of the unit set of a gauge, increasing along every ray, extends to a
homeomorphism of the space which keeps every ray and fixes everything far out.

## Main results

* `Canon.exists_homeomorph_rays`.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The new length of a vector: `τ` inside the unit set of the gauge `p`, then linear along the
ray up to the length `L`, then unchanged. -/
def rayLength (p τ : V → ℝ) (L : ℝ) (u : V) : ℝ :=
  if p u ≤ 1 then τ u
  else if ‖u‖ ≤ L then τ ((p u)⁻¹ • u) + (‖u‖ - ‖(p u)⁻¹ • u‖) *
    ((L - τ ((p u)⁻¹ • u)) / (L - ‖(p u)⁻¹ • u‖))
  else ‖u‖

variable {p τ : V → ℝ} {L : ℝ}

variable (hp : Continuous p) (hp1 : ∀ (a : ℝ) (u : V), 0 ≤ a → p (a • u) = a * p u)
  (hp0 : ∀ u, u ≠ 0 → 0 < p u) (hpL : ∀ u, p u ≤ 1 → ‖u‖ < L)
  (hτ : ContinuousOn τ {u | p u ≤ 1}) (hτ0 : τ 0 = 0) (hτL : ∀ u, p u ≤ 1 → τ u < L)
  (hmono : ∀ (u : V) (a : ℝ), 0 ≤ a → a < 1 → p u ≤ 1 → u ≠ 0 → τ (a • u) < τ u)
include hp hp1 hp0 hpL hτ hτ0 hτL hmono

omit hp hτ hτ0 hτL hmono in
theorem norm_gauge_lt {u : V} (hu : u ≠ 0) : ‖(p u)⁻¹ • u‖ < L :=
  hpL _ (by rw [hp1 _ _ (inv_nonneg.2 (hp0 u hu).le), inv_mul_cancel₀ (hp0 u hu).ne'])

omit hp hpL hτ hτ0 hτL hmono in
theorem gauge_scaled {u : V} (hu : u ≠ 0) : p ((p u)⁻¹ • u) = 1 := by
  rw [hp1 _ _ (inv_nonneg.2 (hp0 u hu).le), inv_mul_cancel₀ (hp0 u hu).ne']

omit hτ0 hτL hmono in
theorem continuous_rayLength : Continuous (rayLength p τ L) := by
  have hz : p 0 = 0 := by simpa using hp1 0 0 le_rfl
  have hA : ∀ u, p u = 1 → u ≠ 0 := fun u hu e => by simp [e, hz] at hu
  have hv : ContinuousOn (fun u => (p u)⁻¹ • u) {u | 1 ≤ p u} :=
    (hp.continuousOn.inv₀ fun u hu => (zero_lt_one.trans_le hu).ne').smul continuousOn_id
  have hne : ∀ u, 1 ≤ p u → u ≠ 0 := fun u hu e => by
    rw [e, hz] at hu; norm_num at hu
  have hvm : MapsTo (fun u => (p u)⁻¹ • u) {u | 1 ≤ p u} {u | p u ≤ 1} := fun u hu =>
    (gauge_scaled hp1 hp0 (hne u hu)).le
  refine continuous_if_le hp continuous_const hτ ?_ fun u hu => ?_
  · refine ContinuousOn.if (fun u hu => ?_) ?_ continuous_norm.continuousOn
    · have hn : ‖u‖ = L := frontier_le_subset_eq continuous_norm continuous_const hu.2
      have hlt := norm_gauge_lt hp1 hp0 hpL (hne u hu.1)
      rw [hn]
      field_simp [(sub_pos.2 hlt).ne']
      ring
    · refine (((hτ.comp hv hvm).add (((continuous_norm.continuousOn).sub hv.norm).mul
        ((continuousOn_const.sub (hτ.comp hv hvm)).div (continuousOn_const.sub hv.norm)
          fun u hu => (sub_pos.2 (norm_gauge_lt hp1 hp0 hpL (hne u hu))).ne')))).mono
        inter_subset_left
  · simp [hu, (hpL u hu.le).le]

omit hp hτ hτ0 in
/-- Along a ray the new length increases. -/
theorem rayLength_strictMonoOn {u : V} (hu : u ≠ 0) :
    StrictMonoOn (fun a : ℝ => rayLength p τ L (a • u)) (Ici 0) := by
  set v := (p u)⁻¹ • u with hvdef
  have hpu := hp0 u hu
  have hv : p v = 1 := gauge_scaled hp1 hp0 hu
  have hv0 : v ≠ 0 := smul_ne_zero (inv_ne_zero hpu.ne') hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hlt : ‖v‖ < L := hpL v hv.le
  have hrate : 0 < (L - τ v) / (L - ‖v‖) := div_pos (sub_pos.2 (hτL v hv.le)) (sub_pos.2 hlt)
  -- the three forms along the ray, in the parameter of `v`
  have hform : ∀ b : ℝ, 0 ≤ b → rayLength p τ L (b • v) = if b ≤ 1 then τ (b • v) else
      if b * ‖v‖ ≤ L then τ v + (b * ‖v‖ - ‖v‖) * ((L - τ v) / (L - ‖v‖)) else b * ‖v‖ := by
    intro b hb
    have hn : ‖b • v‖ = b * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    rw [rayLength, hp1 b v hb, hv, mul_one, hn]
    split_ifs with h1 h2
    · rfl
    · rw [inv_smul_smul₀ (by linarith : b ≠ 0)]
    · rfl
  have key : ∀ b c : ℝ, 0 ≤ b → b < c →
      rayLength p τ L (b • v) < rayLength p τ L (c • v) := by
    intro b c hb hbc
    have hc : 0 ≤ c := hb.trans hbc.le
    rw [hform b hb, hform c hc]
    have hbv : b * ‖v‖ < c * ‖v‖ := by gcongr
    have inner : ∀ d, 0 ≤ d → d < c → c ≤ 1 → τ (d • v) < τ (c • v) := fun d hd hdc hc1 => by
      have hc0 : 0 < c := hd.trans_lt hdc
      have := hmono (c • v) (d / c) (div_nonneg hd hc0.le) ((div_lt_one hc0).2 hdc)
        (by rw [hp1 c v hc0.le, hv]; linarith) (smul_ne_zero hc0.ne' hv0)
      rwa [smul_smul, div_mul_cancel₀ _ hc0.ne'] at this
    have upTo : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → τ (d • v) ≤ τ v := fun d hd hd1 => by
      rcases hd1.eq_or_lt with rfl | h
      · rw [one_smul]
      · exact (hmono v d hd h hv.le hv0).le
    by_cases hc1 : c ≤ 1
    · rw [if_pos (hbc.le.trans hc1), if_pos hc1]
      exact inner b hb hbc hc1
    rw [if_neg hc1]
    have hcv : ‖v‖ < c * ‖v‖ := by
      simpa using mul_lt_mul_of_pos_right (not_le.1 hc1) hvn
    by_cases hb1 : b ≤ 1
    · rw [if_pos hb1]
      refine (upTo b hb hb1).trans_lt ?_
      split_ifs with h
      · exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 hcv) hrate)
      · linarith [hτL v hv.le]
    rw [if_neg hb1]
    by_cases hcL : c * ‖v‖ ≤ L
    · rw [if_pos (hbv.le.trans hcL), if_pos hcL]
      gcongr
    rw [if_neg hcL]
    split_ifs with hbL
    · calc τ v + (b * ‖v‖ - ‖v‖) * ((L - τ v) / (L - ‖v‖))
          ≤ τ v + (L - ‖v‖) * ((L - τ v) / (L - ‖v‖)) := by gcongr
        _ = L := by field_simp [(sub_pos.2 hlt).ne']; ring
        _ < c * ‖v‖ := not_le.1 hcL
    · exact hbv
  intro a ha b hb hab
  have e : ∀ d : ℝ, d • u = (d * p u) • v := fun d => by
    rw [hvdef, smul_smul, mul_assoc, mul_inv_cancel₀ hpu.ne', mul_one]
  simp only [e]
  exact key _ _ (mul_nonneg ha hpu.le) (mul_lt_mul_of_pos_right hab hpu)

/-- A lengthening inside the unit set of a gauge, increasing along rays, extends to a
homeomorphism which keeps rays and is the identity from the length `L` on. -/
theorem exists_homeomorph_rays [FiniteDimensional ℝ V] :
    ∃ k : V ≃ₜ V, (∀ u, p u ≤ 1 → k u = (τ u / ‖u‖) • u) ∧ ∀ u, L ≤ ‖u‖ → k u = u := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  set T := rayLength p τ L
  have hT : Continuous T := continuous_rayLength hp hp1 hp0 hpL hτ
  have hmon := fun {u : V} (hu : u ≠ 0) => rayLength_strictMonoOn hp1 hp0 hpL hτL hmono hu
  have hT0 : T 0 = 0 := by
    have hz : p 0 = 0 := by simpa using hp1 0 0 le_rfl
    simp [T, rayLength, hz, hτ0]
  have hTpos : ∀ u, u ≠ 0 → 0 < T u := fun u hu => by
    have h := hmon hu (self_mem_Ici (a := (0 : ℝ))) (mem_Ici.2 zero_le_one) zero_lt_one
    simpa only [zero_smul, one_smul, show rayLength p τ L 0 = 0 from hT0] using h
  have hTnn : ∀ u, 0 ≤ T u := fun u => by
    by_cases hu : u = 0
    · rw [hu, hT0]
    · exact (hTpos u hu).le
  have hTout : ∀ u, L ≤ ‖u‖ → T u = ‖u‖ := fun u hu => by
    have h1 : ¬p u ≤ 1 := fun h => (hpL u h).not_ge hu
    simp only [T, rayLength, if_neg h1]
    split_ifs with h
    · have hu0 : u ≠ 0 := fun e => h1 (by
        rw [e, show p 0 = 0 by simpa using hp1 0 0 le_rfl]; exact zero_le_one)
      rw [le_antisymm h hu]
      field_simp [(sub_pos.2 (norm_gauge_lt hp1 hp0 hpL hu0)).ne']
      ring
    · rfl
  let k : V → V := fun u => (T u / ‖u‖) • u
  have hkn : ∀ u, ‖k u‖ = T u := fun u => by
    by_cases hu : u = 0
    · simp [k, hu, hT0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hTnn u) (norm_nonneg u)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
  have hk : Continuous k := continuous_iff_continuousAt.2 fun u => by
    by_cases hu : u = 0
    · rw [ContinuousAt, hu, show k 0 = 0 by simp [k], tendsto_zero_iff_norm_tendsto_zero]
      simpa [hkn, hT0] using hT.tendsto 0
    · exact (hT.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hu)).smul
        continuousAt_id
  have hki : Function.Injective k := fun u w h => by
    have hn : T u = T w := by rw [← hkn u, ← hkn w, h]
    by_cases hu : u = 0
    · by_contra hne
      rw [hu, hT0] at hn
      exact (hTpos w fun e => hne (hu.trans e.symm)).ne hn
    have hTu := hTpos u hu
    have hw : w ≠ 0 := fun e => by rw [e, hT0] at hn; linarith
    have e : w = (‖w‖ / ‖u‖) • u := by
      have h' := congrArg (fun z => (‖w‖ / T w) • z) h
      simp only [k, smul_smul] at h'
      rw [hn, show ‖w‖ / T w * (T w / ‖w‖) = 1 by
        field_simp [(hTpos w hw).ne', norm_ne_zero_iff.2 hw], one_smul,
        show ‖w‖ / T w * (T w / ‖u‖) = ‖w‖ / ‖u‖ by field_simp [(hTpos w hw).ne']] at h'
      exact h'.symm
    have h1 := hmon hu
    have : (1 : ℝ) = ‖w‖ / ‖u‖ :=
      h1.injOn (mem_Ici.2 zero_le_one) (mem_Ici.2 (by positivity)) (by
        simpa only [one_smul, ← e] using hn)
    rw [e, ← this, one_smul]
  have hks : Function.Surjective k := fun z => by
    by_cases hz : z = 0
    · exact ⟨0, by simp [k, hz]⟩
    set e := ‖z‖⁻¹ • z
    have he : ‖e‖ = 1 := norm_smul_inv_norm hz
    have hg : Continuous fun a : ℝ => T (a • e) := hT.comp (by fun_prop)
    set R := max L ‖z‖
    have hR : 0 ≤ R := le_max_of_le_right (norm_nonneg z)
    have hTR : T (R • e) = R := by
      have hn : ‖R • e‖ = R := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hR]
      rw [hTout _ (by rw [hn]; exact le_max_left _ _), hn]
    obtain ⟨a, ha, hTa⟩ := intermediate_value_Icc hR hg.continuousOn
      (show ‖z‖ ∈ Icc (T ((0 : ℝ) • e)) (T (R • e)) from
        ⟨by rw [zero_smul, hT0]; exact norm_nonneg z, (le_max_right L ‖z‖).trans_eq hTR.symm⟩)
    simp only at hTa
    have ha0 : a ≠ 0 := fun h => by
      rw [h, zero_smul, hT0] at hTa
      exact hz (norm_eq_zero.1 hTa.symm)
    refine ⟨a • e, ?_⟩
    rw [show k (a • e) = (T (a • e) / ‖a • e‖) • (a • e) from rfl, hTa, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_nonneg ha.1, smul_smul, div_mul_cancel₀ _ ha0,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]
  have hproper : IsProperMap k := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hk, fun K hK => ?_⟩
    obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
    refine (isCompact_closedBall 0 (max L b)).of_isClosed_subset (hK.isClosed.preimage hk)
      fun u hu => mem_closedBall_zero_iff.2 ?_
    by_contra hlt
    have h1 : L ≤ ‖u‖ := (le_max_left _ _).trans (not_le.1 hlt).le
    have h2 := hb _ hu
    rw [hkn, hTout u h1] at h2
    exact hlt (h2.trans (le_max_right _ _))
  refine ⟨(Equiv.ofBijective k ⟨hki, hks⟩).toHomeomorphOfContinuousClosed hk hproper.isClosedMap,
    fun u hu => ?_, fun u hu => ?_⟩
  · change k u = _
    simp [k, T, rayLength, hu]
  · change k u = u
    by_cases hu0 : u = 0
    · simp [k, hu0]
    · simp [k, hTout u hu, div_self (norm_ne_zero_iff.2 hu0)]

end Canon
