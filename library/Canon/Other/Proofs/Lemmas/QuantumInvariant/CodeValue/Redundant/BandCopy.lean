import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# The crossings of a thin parallel

Curves crossing the core of a band cross every thin parallel once near each of these crossings
and nowhere else, at nearly the same parameters.

## Main results

* `IsAnnularBand.exists_copy`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.IsAnnularBand

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F}
  (he : IsAnnularBand (𝓡 2) e)
include he

/-- Near every crossing of the core there is one crossing with each thin parallel on the given
side, and all crossings with it are of this kind. -/
theorem exists_copy (o : ManifoldOrientation (𝓡 2) F) {m : ℕ}
    (b : Fin m → SimpleClosedCurve (𝓡 2) F) (ht : ∀ i, (he.parallel 0).IsTransverse (b i))
    (h0 : ∀ i, e (0, 0) ∉ (b i).range) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, (∀ i, (he.parallel s).IsTransverse (b i)) ∧
      (∀ i, e (0, s) ∉ (b i).range) ∧
      ∃ U V : Fin m → ℝ → ℝ,
        (∀ i, ∀ t ∈ Ico (0 : ℝ) 1, ∀ φ ∈ Ico (0 : ℝ) 1, b i t = e (φ, 0) →
          b i (U i t) = e (V i t, s) ∧ |U i t - t| < η₀ ∧ |V i t - φ| < η₀ ∧
          V i t ∈ Ioo (0 : ℝ) 1 ∧
          (t < U i t ↔ 0 < deriv (fun u => bandHeight e (b i u)) t) ∧ U i t ≠ t ∧
          (0 < deriv (fun u => bandHeight e (b i u)) (U i t) ↔
            0 < deriv (fun u => bandHeight e (b i u)) t) ∧
          ∀ w ∈ uIcc t (U i t), b i w ∈ e '' (univ ×ˢ Icc 0 s)) ∧
        ∀ i u v, b i u = e (v, s) → ∃ t ∈ Ico (0 : ℝ) 1, b i t ∈ (he.parallel 0).range ∧
          ∃ k : ℤ, u = U i t + k := by
  classical
  let y : Fin m → ℝ → ℝ := fun i u => bandHeight e (b i u)
  let Z : Fin m → Set ℝ := fun i => Icc (0 : ℝ) 1 ∩ (b i).toFun ⁻¹' (he.parallel 0).range
  have hper : ∀ (i : Fin m) (t : ℝ) (k : ℤ), b i (t + k) = b i t := fun i t k => by
    simpa using (b i).periodic.int_mul k t
  have hfin : ∀ i, (Z i).Finite := fun i => finite_crossings o (ht i) 0 1
  -- around each crossing
  have hloc : ∀ i, ∀ t ∈ Z i, ∀ φ ∈ Ico (0 : ℝ) 1, b i t = e (φ, 0) → ∀ᶠ u in 𝓝 t,
      0 < deriv (y i) t * deriv (y i) u ∧
        ∃ v, b i u = e (v, y i u) ∧ |v - φ| < η₀ ∧ v ∈ Ioo (0 : ℝ) 1 := by
    intro i t ht' φ hφ htφ
    have hr : b i t ∈ range e := ⟨(φ, 0), htφ.symm⟩
    have hφ0 : 0 < φ := hφ.1.lt_of_ne fun h => h0 i ⟨t, by rw [htφ, ← h]⟩
    have hne : deriv (y i) t ≠ 0 := (he.isTransverse_parallel_iff (b i) 0).1 (ht i) t hr
      (by rw [htφ, he.bandHeight_apply])
    have hc : ContinuousAt (deriv (y i)) t :=
      (((he.contDiffAt_height_comp (b i) hr).fderiv_right (m := ∞)
        (by simp)).continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))).congr
        (.of_forall fun u => fderiv_apply_one_eq_deriv)
    have h₁ : ∀ᶠ u in 𝓝 t, 0 < deriv (y i) t * deriv (y i) u :=
      (continuousAt_const.mul hc).eventually (lt_mem_nhds (mul_self_pos.2 hne))
    have hl := he.isLocalDiffeomorph (φ, 0)
    have hct : ContinuousAt (b i).toFun t := (b i).contMDiff_toFun.continuous.continuousAt
    have h₂ : ∀ᶠ u in 𝓝 t, e (hl.localInverse (b i u)) = b i u :=
      (hct.eventually (hl.localInverse.open_source.mem_nhds
        (htφ ▸ hl.localInverse_mem_source))).mono fun u hu => hl.localInverse_right_inv hu
    have hL : hl.localInverse (b i t) = (φ, 0) := by
      rw [htφ]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have h₃ : ∀ᶠ u in 𝓝 t, |(hl.localInverse (b i u)).1 - φ| < η₀ ∧
        (hl.localInverse (b i u)).1 ∈ Ioo (0 : ℝ) 1 := by
      have hcl : ContinuousAt (fun u => (hl.localInverse (b i u)).1) t :=
        continuous_fst.continuousAt.comp
          ((htφ ▸ hl.localInverse_contMDiffAt.continuousAt).comp hct)
      have hcl' := hcl.tendsto
      rw [hL] at hcl'
      refine ((hcl'.sub_const φ).abs.eventually (gt_mem_nhds ?_)).and
        (hcl'.eventually (isOpen_Ioo.mem_nhds ⟨hφ0, hφ.2⟩))
      simpa using hη₀
    filter_upwards [h₁, h₂, h₃] with u hu₁ hu₂ hu₃
    refine ⟨hu₁, (hl.localInverse (b i u)).1, ?_, hu₃⟩
    have hy : y i u = (hl.localInverse (b i u)).2 := by
      change bandHeight e (b i u) = _
      conv_lhs => rw [← hu₂]
      exact he.bandHeight_apply _
    rw [hy]
    exact hu₂.symm
  have hcoord : ∀ i, ∀ t ∈ Z i, ∃ φ ∈ Ico (0 : ℝ) 1, b i t = e (φ, 0) := fun i t ht' => by
    obtain ⟨φ, hφ, h⟩ := (he.parallel 0).periodic.exists_mem_Ico₀ one_pos ht'.2.choose
    exact ⟨φ, hφ, ht'.2.choose_spec.symm.trans h⟩
  choose! Φ hΦ hΦb using hcoord
  obtain ⟨η, hη, hηle, hgood⟩ : ∃ η > 0, η ≤ η₀ ∧ ∀ i, ∀ t ∈ Z i, ∀ u ∈ Icc (t - η) (t + η),
      0 < deriv (y i) t * deriv (y i) u ∧
        ∃ v, b i u = e (v, y i u) ∧ |v - Φ i t| < η₀ ∧ v ∈ Ioo (0 : ℝ) 1 := by
    have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, ∀ t ∈ Z i, ∀ u ∈ Icc (t - η) (t + η),
        0 < deriv (y i) t * deriv (y i) u ∧
          ∃ v, b i u = e (v, y i u) ∧ |v - Φ i t| < η₀ ∧ v ∈ Ioo (0 : ℝ) 1 := by
      refine eventually_all.2 fun i => (eventually_all_finite (hfin i)).2 fun t ht' => ?_
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
        (hloc i t ht' _ (hΦ i t ht') (hΦb i t ht'))
      filter_upwards [gt_mem_nhds hε] with η hη u hu
      exact hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ε / 2) η₀, lt_min (half_pos hε) hη₀, min_le_right _ _, hb ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) hη₀)]
    linarith [min_le_left (ε / 2) η₀]
  have hmono : ∀ i, ∀ t ∈ Z i, StrictMonoOn (fun u => deriv (y i) t * y i u)
      (Icc (t - η) (t + η)) := fun i t ht' => by
    have hd : ∀ u ∈ Icc (t - η) (t + η), DifferentiableAt ℝ (y i) u := fun u hu => by
      obtain ⟨-, v, hv, -⟩ := hgood i t ht' u hu
      exact (he.contDiffAt_height_comp (b i) ⟨_, hv.symm⟩).differentiableAt (by simp)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => ((hd u hu).continuousAt.const_mul _).continuousWithinAt) fun u hu => ?_
    rw [deriv_const_mul _ (hd u (interior_subset hu))]
    exact (hgood i t ht' u (interior_subset hu)).1
  choose δ hδ hcont using fun i => he.exists_continuation (ht i) hη
  obtain ⟨δ', hδ', hδle, havoid⟩ : ∃ δ' > 0, (∀ i, δ' ≤ δ i) ∧
      ∀ s, |s| < δ' → ∀ i, e (0, s) ∉ (b i).range := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, |s| < δ i ∧ e (0, s) ∉ (b i).range := by
      refine eventually_all.2 fun i => ((continuous_abs.tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds (hδ i))).and ?_
      exact ((he.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
        (0 : ℝ)).eventually ((b i).isCompact_range.isClosed.isOpen_compl.mem_nhds (h0 i))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, half_pos hε, fun i => ?_, fun s hs i => (hb ?_ i).2⟩
    · have := (@hb (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith) i).1
      rw [abs_of_pos (half_pos hε)] at this
      exact this.le
    · rw [Real.dist_eq, sub_zero]
      linarith
  refine ⟨δ', hδ', fun s hs => ?_⟩
  have hsi : ∀ i, |s| < δ i := fun i => (abs_of_pos hs.1).symm ▸ hs.2.trans_le (hδle i)
  choose htr τ hτ hback using fun i => hcont i s (hsi i)
  let U : Fin m → ℝ → ℝ := fun i t => t + τ i t
  have hmemZ : ∀ i, ∀ t ∈ Ico (0 : ℝ) 1, b i t ∈ (he.parallel 0).range → t ∈ Z i :=
    fun i t ht' hb => ⟨Ico_subset_Icc_self ht', hb⟩
  have hwin : ∀ i, ∀ t ∈ Z i, U i t ∈ Icc (t - η) (t + η) := fun i t ht' => by
    obtain ⟨-, h, -⟩ := hτ i t ht'.2
    obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    constructor <;> simp only [U] <;> linarith
  have hys : ∀ i, ∀ t ∈ Z i, y i (U i t) = s := fun i t ht' =>
    (he.mem_range_parallel_iff.1 (hτ i t ht'.2).1).2
  choose! V hV using fun i t (ht' : t ∈ Z i) => (hgood i t ht' _ (hwin i t ht')).2
  refine ⟨htr, fun i => havoid s (by rw [abs_of_pos hs.1]; exact hs.2) i, U, V,
    fun i t ht' φ hφ hbt => ?_, fun i u v huv => ?_⟩
  · have hZ : t ∈ Z i := hmemZ i t ht' ⟨φ, hbt.symm⟩
    obtain ⟨hVe, hVφ, hVI⟩ := hV i t hZ
    have hΦφ : Φ i t = φ := (he.parallel 0).injOn_Ico 0 (by simpa using hΦ i t hZ)
      (by simpa using hφ) ((hΦb i t hZ).symm.trans hbt)
    obtain ⟨-, hτη, hτs, -⟩ := hτ i t hZ.2
    have hpos := hτs hs.1.ne'
    have hy0 : y i t = 0 := by
      change bandHeight e (b i t) = 0
      rw [hbt, he.bandHeight_apply]
    refine ⟨by rw [hVe, hys i t hZ], ?_, hΦφ ▸ hVφ, hVI, ?_, ?_, ?_, fun w hw => ?_⟩
    · simp only [U, add_sub_cancel_left]
      exact hτη.trans_le hηle
    · simp only [U, lt_add_iff_pos_right]
      rw [mul_assoc, mul_pos_iff_of_pos_left hs.1, mul_pos_iff] at hpos
      rcases hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact iff_of_true hb ha
      · exact iff_of_false hb.not_gt ha.not_gt
    · intro h
      simp only [U, add_eq_left] at h
      simp [h] at hpos
    · have := (hgood i t hZ _ (hwin i t hZ)).1
      rcases mul_pos_iff.1 this with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact iff_of_true hb ha
      · exact iff_of_false hb.not_gt ha.not_gt
    · have ht0 : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
      have hwI : w ∈ Icc (t - η) (t + η) := uIcc_subset_Icc ht0 (hwin i t hZ) hw
      obtain ⟨hd, v', hv', -⟩ := hgood i t hZ w hwI
      refine ⟨(v', y i w), ⟨trivial, ?_⟩, hv'.symm⟩
      have hm := (hmono i t hZ).monotoneOn
      have hU := hwin i t hZ
      have hne0 : deriv (y i) t ≠ 0 := fun h => by simp [h] at hd
      rcases mem_uIcc.1 hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have e₁ := hm ht0 hwI h₁
        have e₂ := hm hwI hU h₂
        simp only [hy0, hys i t hZ, mul_zero] at e₁ e₂
        rcases hne0.lt_or_gt with h | h
        · nlinarith [hs.1]
        · exact ⟨by nlinarith, by nlinarith⟩
      · have e₁ := hm hwI ht0 h₂
        have e₂ := hm hU hwI h₁
        simp only [hy0, hys i t hZ, mul_zero] at e₁ e₂
        rcases hne0.lt_or_gt with h | h
        · exact ⟨by nlinarith, by nlinarith⟩
        · nlinarith [hs.1]
  · obtain ⟨t₀, ht₀, rfl⟩ := hback i u ⟨v, huv.symm⟩
    have hf : b i (Int.fract t₀) = b i t₀ := by
      rw [← hper i (Int.fract t₀) ⌊t₀⌋, Int.fract_add_floor]
    have hI : Int.fract t₀ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hfr : b i (Int.fract t₀) ∈ (he.parallel 0).range := hf.symm ▸ ht₀
    have hZ := hmemZ i _ hI hfr
    refine ⟨_, hI, hfr, ⌊t₀⌋, ?_⟩
    obtain ⟨hP, hη', -⟩ := hτ i t₀ ht₀
    have hw : Int.fract t₀ + τ i t₀ ∈ Icc (Int.fract t₀ - η) (Int.fract t₀ + η) := by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hη'
      constructor <;> linarith
    have hy : y i (Int.fract t₀ + τ i t₀) = s := by
      refine Eq.trans ?_ (he.mem_range_parallel_iff.1 hP).2
      change bandHeight e _ = bandHeight e _
      rw [← hper i (Int.fract t₀ + τ i t₀) ⌊t₀⌋]
      congr 2
      rw [Int.fract]
      ring
    have := (hmono i _ hZ).injOn hw (hwin i _ hZ) (by simp only [hy, hys i _ hZ])
    simp only [U] at this ⊢
    rw [← this, Int.fract]
    ring

end Canon.IsAnnularBand

end
