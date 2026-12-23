import Canon.Other.Proofs.Lemmas.Topology.Plane.EmbeddingExtension
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Canon.Other.Proofs.Lemmas.Topology.Plane.RadialGerms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Bands along Jordan curves that are crossed straight

A closed set that crosses a Jordan curve in finitely many points, near each along an arc from one
side to the other, meets a thin band round the curve in straight segments across it.

Route: the Jordan disc extends to an open embedding of the plane, which makes the curve the unit
circle. The halves of the arcs are made radial inside and, by inversion, outside.

## Main results

* `Canon.exists_crossedBand`
-/

noncomputable section

open Set Metric Function Filter
open scoped Topology

namespace Canon

/-- The exterior of the closed unit disc is connected. -/
private theorem isPreconnected_exterior : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
  have hr : (1 : Cardinal) < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
  convert ((isPreconnected_sphere hr (0 : ℂ) 1).prod (isPreconnected_Ioi (a := (1 : ℝ)))).image
    (fun p => p.2 • p.1) (by fun_prop) using 1
  ext z
  constructor
  · intro hz
    have h : ‖z‖ ≠ 0 := (zero_lt_one.trans hz).ne'
    exact ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ)
      (norm_ne_zero_iff.1 h)), hz⟩, smul_inv_smul₀ h z⟩
  · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
    show 1 < ‖r • u‖
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg
      (zero_le_one.trans (le_of_lt hr))]
    exact hr

/-- Inversion in the unit circle. -/
private def circleInv (z : ℂ) : ℂ := (‖z‖ ^ 2)⁻¹ • z

private theorem norm_circleInv (z : ℂ) : ‖circleInv z‖ = ‖z‖⁻¹ := by
  rw [circleInv, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

private theorem circleInv_circleInv (z : ℂ) : circleInv (circleInv z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [circleInv]
  · rw [circleInv, norm_circleInv, circleInv, smul_smul]
    field_simp
    simp

private theorem circleInv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : circleInv z = z := by
  simp [circleInv, hz]

private theorem continuousOn_circleInv : ContinuousOn circleInv {0}ᶜ :=
  ((continuous_norm.pow 2).continuousOn.inv₀ fun _ hz => pow_ne_zero 2 (norm_ne_zero_iff.2 hz)).smul
    continuousOn_id

/-- Disjoint arcs that run outwards from different points of the circle are radial near these
points after a homeomorphism of the plane that fixes the disc. -/
private theorem exists_homeomorph_radialGerms_exterior {ι : Type*} [Finite ι] {γ : ι → ℝ → ℂ}
    (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (hi : ∀ i, InjOn (γ i) (Icc 0 1))
    (h0 : ∀ i, ‖γ i 0‖ = 1) (hm : ∀ i, MapsTo (γ i) (Ioc 0 1) {z | 1 < ‖z‖})
    (hd : Pairwise fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1)) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ ≤ 1 → h z = z) ∧ ∀ i, ∀ᶠ z in 𝓝 (γ i 0), 1 ≤ ‖z‖ →
      (z ∈ h '' (⋃ j, γ j '' Icc 0 1) ↔ ∃ r : ℝ, z = r • γ i 0) := by
  have hne : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ‖γ i t‖ := fun i t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    exacts [(h0 i).ge, (hm i ⟨h, ht.2⟩).le]
  have hinj : Injective circleInv := LeftInverse.injective circleInv_circleInv
  obtain ⟨h, δ, hout, hK, ⟨hδ, hδ1⟩, hrad⟩ :=
    exists_homeomorph_radialGerms (γ := fun i t => circleInv (γ i t))
      (fun i => continuousOn_circleInv.comp (hc i) fun t ht => norm_ne_zero_iff.1
        (zero_lt_one.trans_le (hne i t ht)).ne')
      (fun i => hinj.comp_injOn (hi i))
      (fun i => by rw [norm_circleInv, h0, inv_one])
      (fun i t ht => mem_ball_zero_iff.2 (by
        rw [norm_circleInv]; exact inv_lt_one_of_one_lt₀ (hm i ht)))
      (fun i j hij => by
        show Disjoint ((circleInv ∘ γ i) '' Icc 0 1) ((circleInv ∘ γ j) '' Icc 0 1)
        rw [image_comp, image_comp]
        exact (disjoint_image_iff hinj).2 (hd hij))
      (K := {0}) isClosed_singleton fun i h => by
        rw [mem_singleton_iff, circleInv_of_norm_eq_one (h0 i)] at h
        simpa [h] using h0 i
  let out : (ℂ ≃ₜ ℂ) → ℂ → ℂ := fun k z => if ‖z‖ ≤ 1 then z else circleInv (k (circleInv z))
  have hout' : ∀ z, 1 ≤ ‖z‖ → h.symm z = z := fun z hz => h.symm_apply_eq.2 (hout z hz).symm
  have hball : ∀ k : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → k z = z) → ∀ z, ‖z‖ < 1 → ‖k z‖ < 1 := by
    intro k hk z hz
    by_contra h'
    exact hz.not_ge (k.injective (hk _ (not_lt.1 h')) ▸ not_lt.1 h')
  have hzero : ∀ k : ℂ ≃ₜ ℂ, k 0 = 0 → ∀ z, z ≠ 0 → k z ≠ 0 := fun k hk z hz e =>
    hz (k.injective (e.trans hk.symm))
  have key : ∀ k : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → k z = z) → k 0 = 0 →
      Continuous (out k) ∧ ∀ z, 1 < ‖z‖ → 1 < ‖out k z‖ ∧
        circleInv (out k z) = k (circleInv z) := by
    intro k hk hk0
    have hz0 : ∀ z : ℂ, 1 ≤ ‖z‖ → z ≠ 0 := fun z hz => norm_ne_zero_iff.1
      (zero_lt_one.trans_le hz).ne'
    have hinv0 : ∀ z : ℂ, 1 ≤ ‖z‖ → circleInv z ≠ 0 := fun z hz e => hz0 z hz
      (hinj (e.trans (by simp [circleInv])))
    refine ⟨continuous_if_le continuous_norm continuous_const continuousOn_id
      (continuousOn_circleInv.comp (k.continuous.comp_continuousOn
        (continuousOn_circleInv.mono fun z (hz : 1 ≤ ‖z‖) => hz0 z hz))
        fun z (hz : 1 ≤ ‖z‖) => hzero k hk0 _ (hinv0 z hz)) fun z hz => ?_, fun z hz => ?_⟩
    · simp [circleInv_of_norm_eq_one hz, hk z hz.ge]
    · simp only [out, if_neg hz.not_ge, circleInv_circleInv, and_true, norm_circleInv]
      refine one_lt_inv₀ (norm_pos_iff.2 (hzero k hk0 _ (hinv0 z hz.le))) |>.2 (hball k hk _ ?_)
      rw [norm_circleInv]
      exact inv_lt_one_of_one_lt₀ hz
  obtain ⟨hcF, hF⟩ := key h hout (hK 0 rfl)
  obtain ⟨hcG, hG⟩ := key h.symm hout' (h.symm_apply_eq.2 (hK 0 rfl).symm)
  have hFG : ∀ k l : ℂ ≃ₜ ℂ, (∀ z, k (l z) = z) → (∀ z, 1 < ‖z‖ → 1 < ‖out l z‖) →
      ∀ z, out k (out l z) = z := fun k l hkl hl z => by
    by_cases hz : ‖z‖ ≤ 1
    · simp only [out, if_pos hz]
    · have := hl z (not_le.1 hz)
      simp only [out, if_neg hz] at this ⊢
      rw [if_neg this.not_ge, circleInv_circleInv, hkl, circleInv_circleInv]
  let H : ℂ ≃ₜ ℂ :=
    { toFun := out h
      invFun := out h.symm
      left_inv := hFG h.symm h h.symm_apply_apply fun z hz => (hF z hz).1
      right_inv := hFG h h.symm h.apply_symm_apply fun z hz => (hG z hz).1
      continuous_toFun := hcF
      continuous_invFun := hcG }
  refine ⟨H, fun z hz => if_pos hz, fun i => ?_⟩
  have hq : circleInv (γ i 0) = γ i 0 := circleInv_of_norm_eq_one (h0 i)
  have hq0 : γ i 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [h0]; exact one_ne_zero)
  have hJ : ∀ᶠ z in 𝓝 (γ i 0), dist (circleInv z) (γ i 0) < δ := by
    have := (continuousOn_circleInv.continuousAt
      (isOpen_compl_singleton.mem_nhds hq0)).preimage_mem_nhds
      (ball_mem_nhds (circleInv (γ i 0)) hδ)
    rw [hq] at this
    exact this
  filter_upwards [hJ] with z hJz hz
  have hle : ‖circleInv z‖ ≤ 1 := by
    rw [norm_circleInv]
    exact inv_le_one_of_one_le₀ hz
  have hr := hrad i (circleInv z) hle (by rwa [show circleInv (γ i 0) = γ i 0 from hq])
  have hmove : ∀ w, 1 ≤ ‖w‖ → circleInv (H w) = h (circleInv w) := fun w hw => by
    rcases hw.eq_or_lt with e | hlt
    · show circleInv (out h w) = _
      simp only [out, if_pos e.ge, circleInv_of_norm_eq_one e.symm, hout w hw]
    · exact (hF w hlt).2
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨r, hrz⟩ := hr.1 ⟨_, mem_iUnion.2 ⟨j, t, ht, rfl⟩, (hmove _ (hne j t ht)).symm⟩
    refine ⟨(‖circleInv (H (γ j t))‖ ^ 2)⁻¹ * r, ?_⟩
    conv_lhs => rw [← circleInv_circleInv (H (γ j t)), circleInv, hrz]
    rw [hrz, smul_smul, hq]
  · rintro ⟨r, rfl⟩
    obtain ⟨w, hw, e⟩ := hr.2 ⟨(‖r • γ i 0‖ ^ 2)⁻¹ * r, by rw [circleInv, smul_smul, hq]⟩
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
    exact ⟨γ j t, mem_iUnion.2 ⟨j, t, ht, rfl⟩,
      hinj ((hmove _ (hne j t ht)).trans e)⟩

/-- The two sides of the unit circle in the plane. -/
private theorem forall_norm_lt_one_or {f : ℝ → ℂ} {s : Set ℝ} (hs : IsPreconnected s)
    (hc : ContinuousOn f s) (hne : ∀ t ∈ s, ‖f t‖ ≠ 1) :
    (∀ t ∈ s, ‖f t‖ < 1) ∨ ∀ t ∈ s, 1 < ‖f t‖ := by
  by_contra! ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
  obtain ⟨t, ht, e⟩ := hs.intermediate_value₂ hb ha (continuous_norm.comp_continuousOn hc)
    continuousOn_const hb' ha'
  exact hne t ht e

/-- A crossing arc, in the coordinates of an open embedding that makes the curve the unit circle,
split at the circle into an inner and an outer half. -/
private theorem exists_halves {Ψ : ℂ → ℂ} (hΨ : Topology.IsOpenEmbedding Ψ) {C : Set ℂ}
    (hfin : (C ∩ Ψ '' sphere 0 1).Finite) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (-1) 1))
    (hgi : InjOn g (Icc (-1) 1)) (hx : g 0 ∈ Ψ '' sphere 0 1) (hgC : g '' Icc (-1) 1 ⊆ C)
    (hnear : ∀ᶠ z in 𝓝 (g 0), z ∈ C → z ∈ g '' Icc (-1) 1)
    (hside : ∀ᶠ s in 𝓝[>] (0 : ℝ), g (-s) ∉ connectedComponentIn (Ψ '' sphere 0 1)ᶜ (g s))
    {η : ℝ} (hη : 0 < η) :
    ∃ ζ ξ : ℝ → ℂ, (ContinuousOn ζ (Icc 0 1) ∧ InjOn ζ (Icc 0 1) ∧
        MapsTo ζ (Ioc 0 1) (ball 0 1) ∧ Ψ (ζ 0) = g 0) ∧
      (ContinuousOn ξ (Icc 0 1) ∧ InjOn ξ (Icc 0 1) ∧ MapsTo ξ (Ioc 0 1) {z | 1 < ‖z‖} ∧
        Ψ (ξ 0) = g 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (ζ t) ∈ C ∩ ball (g 0) η ∧ Ψ (ξ t) ∈ C ∩ ball (g 0) η) ∧
      ∀ᶠ z in 𝓝 (g 0), z ∈ C → z ∈ Ψ '' (ζ '' Icc 0 1 ∪ ξ '' Icc 0 1) := by
  obtain ⟨q, hq, hqx⟩ := hx
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- a short piece of the arc
  obtain ⟨ε, hε, hε1, hεg⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ s : ℝ, |s| ≤ ε →
      g s ∈ ball (g 0) η ∩ range Ψ ∧ (g s ∈ Ψ '' sphere 0 1 → s = 0) ∧
      (0 < s → g (-s) ∉ connectedComponentIn (Ψ '' sphere 0 1)ᶜ (g s)) := by
    have hat : ContinuousAt g 0 := hg.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hS : ((Icc (-1 : ℝ) 1 ∩ g ⁻¹' (Ψ '' sphere 0 1)) \ {0}).Finite := by
      refine (Finite.of_finite_image (hfin.subset ?_) (hgi.mono inter_subset_left)).sdiff
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hgC (mem_image_of_mem g hs.1), hs.2⟩
    have he : ∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ ball (g 0) η ∩ range Ψ ∧
        (g s ∈ Ψ '' sphere 0 1 → s = 0) ∧
        (0 < s → g (-s) ∉ connectedComponentIn (Ψ '' sphere 0 1)ᶜ (g s)) := by
      filter_upwards [hat.preimage_mem_nhds ((isOpen_ball.inter hΨ.isOpen_range).mem_nhds
          ⟨mem_ball_self hη, q, hqx⟩), hS.isClosed.isOpen_compl.mem_nhds (x := 0)
            fun h => h.2 rfl,
        Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one,
        eventually_nhdsWithin_iff.1 hside] with s h₁ h₂ h₃ h₄
      exact ⟨h₁, fun h => by_contra fun hs => h₂ ⟨⟨h₃, h⟩, hs⟩, h₄⟩
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 he
    refine ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε), min_le_left _ _, fun s hs => h ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [min_le_right 1 (ε / 2)]
  set f : ℝ → ℂ := fun t => invFun Ψ (g (ε * t)) with hf
  have hI : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → |ε * t| ≤ ε ∧ ε * t ∈ Icc (-1 : ℝ) 1 :=
    fun {t} ht => by
    have h : |ε * t| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_le.2 ht)
    exact ⟨h, abs_le.1 (h.trans hε1)⟩
  have hfe : ∀ t ∈ Icc (-1 : ℝ) 1, Ψ (f t) = g (ε * t) := fun t ht =>
    invFun_eq (hεg _ (hI ht).1).1.2
  have hfc : ContinuousOn f (Icc (-1) 1) := by
    rw [hΨ.isInducing.continuousOn_iff]
    exact (hg.comp (by fun_prop) fun t ht => (hI ht).2).congr hfe
  have hfi : InjOn f (Icc (-1) 1) := fun a ha b hb e => mul_left_cancel₀ hε.ne'
    (hgi (hI ha).2 (hI hb).2 ((hfe a ha).symm.trans ((congrArg Ψ e).trans (hfe b hb))))
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → ‖f t‖ ≠ 1 := fun t ht ht0 e =>
    mul_ne_zero hε.ne' ht0 ((hεg _ (hI ht).1).2.1 ⟨f t, mem_sphere_zero_iff_norm.2 e, hfe t ht⟩)
  have hR : Ioc (0 : ℝ) 1 ⊆ Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hL : Ico (-1 : ℝ) 0 ⊆ Icc (-1) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  -- the halves are not on one side
  have hopp : ∀ V : Set ℂ, IsPreconnected V → Disjoint V (sphere 0 1) →
      f 1 ∈ V → f (-1) ∉ V := by
    intro V hV hVd h1 hm1
    refine (hεg ε (abs_of_pos hε).le).2.2 hε ((hV.image Ψ hΨ.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨f 1, h1, (hfe 1 (by norm_num)).trans (by rw [mul_one])⟩ ?_
        ⟨f (-1), hm1, (hfe (-1) (by norm_num)).trans (by rw [mul_neg_one])⟩)
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    exact hVd.notMem_of_mem_left hv (hΨ.injective e ▸ hw)
  have hball : Disjoint (ball (0 : ℂ) 1) (sphere 0 1) :=
    sphere_disjoint_ball.symm
  have hext : Disjoint {z : ℂ | 1 < ‖z‖} (sphere 0 1) := disjoint_left.2 fun z hz h =>
    (ne_of_gt hz) (mem_sphere_zero_iff_norm.1 h)
  have h1R : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have h1L : (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 := by norm_num
  obtain ⟨c, hc, hin, hout⟩ : ∃ c : ℝ, |c| = 1 ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ‖f (c * t)‖ < 1) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, 1 < ‖f (-c * t)‖ := by
    rcases forall_norm_lt_one_or isPreconnected_Ioc (hfc.mono hR)
        (fun t ht => hne t (hR ht) ht.1.ne') with hr | hr <;>
      rcases forall_norm_lt_one_or isPreconnected_Ico (hfc.mono hL)
        (fun t ht => hne t (hL ht) ht.2.ne) with hl | hl
    · exact absurd (mem_ball_zero_iff.2 (hl _ h1L))
        (hopp _ (convex_ball _ _).isPreconnected hball (mem_ball_zero_iff.2 (hr _ h1R)))
    · exact ⟨1, abs_one, fun t ht => by rw [one_mul]; exact hr t ht,
        fun t ht => hl _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    · refine ⟨-1, by norm_num, fun t ht => hl _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun t ht => ?_⟩
      rw [neg_neg, one_mul]
      exact hr t ht
    · exact absurd (hl _ h1L) (hopp _ isPreconnected_exterior hext (hr _ h1R))
  have hcI : ∀ (d : ℝ), |d| = 1 → ∀ t ∈ Icc (0 : ℝ) 1, d * t ∈ Icc (-1 : ℝ) 1 := fun d hd t ht => by
    refine abs_le.1 ?_
    rw [abs_mul, hd, one_mul, abs_of_nonneg ht.1]
    exact ht.2
  have hcn : |-c| = 1 := by rw [abs_neg, hc]
  have hprop : ∀ d : ℝ, |d| = 1 → ContinuousOn (fun t => f (d * t)) (Icc 0 1) ∧
      InjOn (fun t => f (d * t)) (Icc 0 1) ∧ Ψ (f (d * 0)) = g 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Ψ (f (d * t)) ∈ C ∩ ball (g 0) η := fun d hd =>
    ⟨hfc.comp (by fun_prop) (hcI d hd), fun a ha b hb e => mul_left_cancel₀
      (by rintro rfl; simp at hd) (hfi (hcI d hd a ha) (hcI d hd b hb) e),
      by rw [mul_zero, hfe 0 h0, mul_zero], fun t ht => by
        rw [hfe _ (hcI d hd t ht)]
        exact ⟨hgC (mem_image_of_mem g (hI (hcI d hd t ht)).2),
          (hεg _ (hI (hcI d hd t ht)).1).1.1⟩⟩
  refine ⟨fun t => f (c * t), fun t => f (-c * t),
    ⟨(hprop c hc).1, (hprop c hc).2.1, fun t ht => mem_ball_zero_iff.2 (hin t ht),
      (hprop c hc).2.2.1⟩,
    ⟨(hprop _ hcn).1, (hprop _ hcn).2.1, hout, (hprop _ hcn).2.2.1⟩,
    fun t ht => ⟨(hprop c hc).2.2.2 t ht, (hprop _ hcn).2.2.2 t ht⟩, ?_⟩
  have hclosed : IsClosed (g '' (Icc (-1) 1 \ Ioo (-ε) ε)) := by
    refine ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hg.mono sdiff_subset)).isClosed
  filter_upwards [hnear, hclosed.isOpen_compl.mem_nhds (x := g 0) (by
    rintro ⟨s, ⟨hs, hs'⟩, e⟩
    exact hs' (hgi hs h0 e ▸ ⟨neg_lt_zero.2 hε, hε⟩))] with z hz hz' hzC
  obtain ⟨s, hs, rfl⟩ := hz hzC
  have hsε : s ∈ Ioo (-ε) ε := by_contra fun h => hz' ⟨s, ⟨hs, h⟩, rfl⟩
  set τ := s / ε
  have hτ : τ ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hε).2 (by linarith [hsε.1]),
    (div_le_one hε).2 hsε.2.le⟩
  have hsτ : ε * τ = s := mul_div_cancel₀ s hε.ne'
  refine ⟨f τ, ?_, by rw [hfe τ hτ, hsτ]⟩
  have hτabs : |τ| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.2 hτ⟩
  rcases (abs_eq zero_le_one).1 hc with rfl | rfl <;> rcases le_total 0 τ with h | h
  · exact .inl ⟨|τ|, hτabs, by simp [abs_of_nonneg h]⟩
  · exact .inr ⟨|τ|, hτabs, by simp [abs_of_nonpos h]⟩
  · exact .inr ⟨|τ|, hτabs, by simp [abs_of_nonneg h]⟩
  · exact .inl ⟨|τ|, hτabs, by simp [abs_of_nonpos h]⟩

/-- **A crossed band**: a closed set that crosses a Jordan curve at finitely many points along arcs
from side to side meets a band round the curve, as thin as wished, in segments across it. -/
theorem exists_crossedBand {γ : sphere (0 : ℂ) 1 → ℂ} (hγ : Continuous γ) (hi : Injective γ)
    {C U : Set ℂ} (hC : IsClosed C) (hU : IsOpen U) (hγU : range γ ⊆ U)
    (hfin : (C ∩ range γ).Finite)
    (hcross : ∀ x ∈ C ∩ range γ, ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧
      InjOn g (Icc (-1) 1) ∧ g 0 = x ∧ g '' Icc (-1) 1 ⊆ C ∧
      (∀ᶠ z in 𝓝 x, z ∈ C → z ∈ g '' Icc (-1) 1) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), g (-s) ∉ connectedComponentIn (range γ)ᶜ (g s)) :
    ∃ a : sphere (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → ℂ, Topology.IsEmbedding a ∧ range a ⊆ U ∧
      range (fun u => a (u, ⟨0, by norm_num⟩)) = range γ ∧
      ∀ u t, (a (u, t) ∈ C ↔ a (u, ⟨0, by norm_num⟩) ∈ C) := by
  classical
  let γ' : Circle → ℂ := fun z => γ ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
  have hγ'r : range γ' = range γ := by
    ext x
    exact ⟨fun ⟨z, e⟩ => ⟨_, e⟩, fun ⟨z, e⟩ => ⟨⟨z, z.2⟩, e⟩⟩
  obtain ⟨F, hF, hFi, hFs, -, -, -, -⟩ :=
    exists_jordan_disc (γ := γ') (hγ.comp (by fun_prop)) fun z w e => by
      simpa [Circle.ext_iff] using hi e
  obtain ⟨Ψ, hΨ, hΨF⟩ := exists_isOpenEmbedding_eqOn_closedBall hF hFi
  have hΨs : Ψ '' sphere 0 1 = range γ :=
    ((hΨF.mono sphere_subset_closedBall).image_eq).trans (hFs.trans hγ'r)
  rw [← hΨs] at hfin hcross hγU ⊢
  have := hfin.to_subtype
  let ι := ↥(C ∩ Ψ '' sphere 0 1)
  obtain ⟨η, hη, hsep⟩ : ∃ η > 0, ∀ i j : ι, i ≠ j → 2 * η ≤ dist (i : ℂ) j := by
    have := Fintype.ofFinite ι
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i j : ι, i ≠ j → 2 * η ≤ dist (i : ℂ) j := by
      simp only [eventually_all]
      intro i j hij
      have hpos : 0 < dist (i : ℂ) j / 2 := half_pos (dist_pos.2 (Subtype.coe_ne_coe.2 hij))
      filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
      linarith [hη.2]
    obtain ⟨η, h, hη⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨η, hη, h⟩
  choose g hg hgi hg0 hgC hgn hgs using fun i : ι => hcross i i.2
  choose ζ ξ hζ hξ hmem hnear using fun i : ι => exists_halves hΨ hfin (hg i) (hgi i)
    (by rw [hg0]; exact i.2.2) (hgC i) (by rw [hg0]; exact hgn i) (hgs i) hη
  have hq : ∀ i, ξ i 0 = ζ i 0 := fun i => hΨ.injective ((hξ i).2.2.2.trans (hζ i).2.2.2.symm)
  have hqx : ∀ i, Ψ (ζ i 0) = i := fun i => (hζ i).2.2.2.trans (hg0 i)
  have hq1 : ∀ i, ‖ζ i 0‖ = 1 := fun i => by
    obtain ⟨w, hw, e⟩ := i.2.2
    rw [← hΨ.injective (e.trans (hqx i).symm)]
    exact mem_sphere_zero_iff_norm.1 hw
  have hdis : ∀ ρ : ι → ℝ → ℂ, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ (ρ i t) ∈ ball (g i 0) η) →
      Pairwise fun i j => Disjoint (ρ i '' Icc 0 1) (ρ j '' Icc 0 1) := by
    intro ρ hρ i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
    have h₁ := hρ i t ht
    have h₂ := hρ j s hs
    rw [hg0, mem_ball] at h₁ h₂
    rw [e] at h₂
    linarith [hsep i j hij, dist_triangle_left (i : ℂ) j (Ψ (ρ i t))]
  obtain ⟨h₁, δ, hout, -, ⟨hδ, -⟩, hrad₁⟩ := exists_homeomorph_radialGerms (γ := ζ)
    (fun i => (hζ i).1) (fun i => (hζ i).2.1) hq1 (fun i => (hζ i).2.2.1)
    (hdis ζ fun i t ht => (hmem i t ht).1.2) isClosed_empty fun _ => notMem_empty _
  obtain ⟨h₂, hin, hrad₂⟩ := exists_homeomorph_radialGerms_exterior (γ := ξ) (fun i => (hξ i).1)
    (fun i => (hξ i).2.1) (fun i => by rw [hq, hq1]) (fun i => (hξ i).2.2.1)
    (hdis ξ fun i t ht => (hmem i t ht).2.2)
  let H : ℂ ≃ₜ ℂ := h₁.trans h₂
  have hHin : ∀ z, ‖z‖ ≤ 1 → H z = h₁ z := fun z hz => hin _ <| by
    by_contra h
    exact h ((h₁.injective (hout _ (not_le.1 h).le)).symm ▸ hz)
  have hHout : ∀ z, 1 ≤ ‖z‖ → H z = h₂ z := fun z hz => congrArg h₂ (hout z hz)
  have hH1 : ∀ z, ‖z‖ = 1 → H z = z := fun z hz => (hHout z hz.ge).trans (hin z hz.le)
  -- the closed set in the new coordinates is radial at the circle
  set D := H '' (Ψ ⁻¹' C)
  let Q : Set ℂ := range fun i => ζ i 0
  have hD : IsClosed D := H.isClosed_image.2 (hC.preimage hΨ.continuous)
  have hDQ : ∀ u, ‖u‖ = 1 → (u ∈ D ↔ u ∈ Q) := fun u hu => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨w, hw, e⟩ := h
      obtain rfl : w = u := H.injective (e.trans (hH1 u hu).symm)
      exact ⟨⟨Ψ w, hw, w, mem_sphere_zero_iff_norm.2 hu, rfl⟩, hΨ.injective (hqx _)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ζ i 0, show Ψ (ζ i 0) ∈ C by rw [hqx]; exact i.2.1, hH1 _ hu⟩
  have hlocal : ∀ u, ‖u‖ = 1 → ∀ᶠ z in 𝓝 u, (z ∈ D ↔ ‖z‖⁻¹ • z ∈ Q) := by
    intro u hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    have hN : ContinuousAt (fun z : ℂ => ‖z‖⁻¹ • z) u :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hu0)).smul continuousAt_id
    have hNu : ‖u‖⁻¹ • u = u := by rw [hu, inv_one, one_smul]
    have hothers : ∀ᶠ z in 𝓝 u, ∀ i, ζ i 0 ≠ u → ‖z‖⁻¹ • z ≠ ζ i 0 := by
      simp only [eventually_all]
      exact fun i hiu => hN.eventually_ne (by rw [hNu]; exact hiu.symm)
    by_cases hQ : u ∈ Q
    swap
    · filter_upwards [hothers, hD.isOpen_compl.mem_nhds fun h => hQ ((hDQ u hu).1 h)] with z hz hzD
      exact iff_of_false hzD fun ⟨i, e⟩ => hz i (fun e' => hQ ⟨i, e'⟩) e.symm
    obtain ⟨i, rfl⟩ := hQ
    have hC' : ∀ᶠ z in 𝓝 (ζ i 0), z ∈ D → H.symm z ∈ ζ i '' Icc 0 1 ∪ ξ i '' Icc 0 1 := by
      have ht : Tendsto (fun z => Ψ (H.symm z)) (𝓝 (ζ i 0)) (𝓝 (g i 0)) := by
        rw [← (hζ i).2.2.2]
        conv_rhs => rw [← H.symm_apply_eq.2 (hH1 _ (hq1 i)).symm]
        exact (hΨ.continuous.comp H.symm.continuous).tendsto _
      filter_upwards [ht.eventually (hnear i)] with z hz hzD
      obtain ⟨w, hw, rfl⟩ := hzD
      rw [H.symm_apply_apply] at hz ⊢
      obtain ⟨v, hv, e⟩ := hz hw
      rwa [← hΨ.injective e]
    have hsub : ∀ j, ζ j '' Icc 0 1 ∪ ξ j '' Icc 0 1 ⊆ Ψ ⁻¹' C := fun j => union_subset
      (image_subset_iff.2 fun t ht => (hmem j t ht).1.1)
      (image_subset_iff.2 fun t ht => (hmem j t ht).2.1)
    have hζn : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖ζ j t‖ ≤ 1 := fun j t ht => by
      rcases ht.1.eq_or_lt with rfl | h
      exacts [(hq1 j).le, (mem_ball_zero_iff.1 ((hζ j).2.2.1 ⟨h, ht.2⟩)).le]
    have hξn : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ‖ξ j t‖ := fun j t ht => by
      rcases ht.1.eq_or_lt with rfl | h
      exacts [(hq j ▸ hq1 j).ge, ((hξ j).2.2.1 ⟨h, ht.2⟩).le]
    have hrad : ∀ᶠ z in 𝓝 (ζ i 0), z ∈ D ↔ ∃ r : ℝ, z = r • ζ i 0 := by
      have hr₂ : ∀ᶠ z in 𝓝 (ζ i 0), 1 ≤ ‖z‖ →
          (z ∈ h₂ '' (⋃ j, ξ j '' Icc 0 1) ↔ ∃ r : ℝ, z = r • ζ i 0) := by
        rw [← hq i]
        exact hrad₂ i
      filter_upwards [hC', hr₂, ball_mem_nhds (ζ i 0) hδ] with z hzC hz₂ hz₁
      refine ⟨fun hzD => ?_, fun hr => ?_⟩
      · rcases hzC hzD with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ <;>
          rw [← H.apply_symm_apply z, ← e] at hz₁ hz₂ ⊢
        · rw [hHin _ (hζn i t ht)] at hz₁ ⊢
          refine (hrad₁ i _ ?_ hz₁).1
            (mem_image_of_mem _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))
          rw [← hHin _ (hζn i t ht)]
          by_contra h
          have h' := hout _ (not_le.1 h).le
          rw [hHin _ (hζn i t ht)] at h h'
          exact h (by rw [h₁.injective h']; exact hζn i t ht)
        · rw [hHout _ (hξn i t ht)] at hz₂ ⊢
          refine (hz₂ ?_).1 (mem_image_of_mem _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))
          rw [← hHout _ (hξn i t ht)]
          by_contra h
          have h' := hin _ (not_le.1 h).le
          rw [hHout _ (hξn i t ht)] at h h'
          exact h (by rw [h₂.injective h']; exact hξn i t ht)
      · rcases le_total ‖z‖ 1 with h | h
        · obtain ⟨w, hw, rfl⟩ := (hrad₁ i z h hz₁).2 hr
          obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
          exact ⟨_, hsub j (.inl ⟨t, ht, rfl⟩), hHin _ (hζn j t ht)⟩
        · obtain ⟨w, hw, rfl⟩ := (hz₂ h).2 hr
          obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
          exact ⟨_, hsub j (.inr ⟨t, ht, rfl⟩), hHout _ (hξn j t ht)⟩
    have hpos : ∀ᶠ z in 𝓝 (ζ i 0), ‖z‖⁻¹ • z ≠ -ζ i 0 :=
      hN.eventually_ne (by rw [hNu]; intro e; exact hu0 (self_eq_neg.1 e))
    filter_upwards [hrad, hothers, hpos, isOpen_compl_singleton.mem_nhds hu0] with z hzr hzo hzp hz0
    rw [hzr]
    refine ⟨fun ⟨r, e⟩ => ⟨i, ?_⟩, fun ⟨j, e⟩ => ?_⟩
    · have hr : r ≠ 0 := fun h => hz0 (by rw [e, h, zero_smul]; rfl)
      rw [e, norm_smul, hq1, mul_one, Real.norm_eq_abs, smul_smul] at hzp ⊢
      rcases hr.lt_or_gt with h | h
      · rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hr, neg_smul, one_smul] at hzp
        exact absurd rfl hzp
      · rw [abs_of_pos h, inv_mul_cancel₀ hr, one_smul]
    · have hj : ζ j 0 = ζ i 0 := by_contra fun h => hzo j h e.symm
      exact ⟨‖z‖, by rw [← hj, show ζ j 0 = ‖z‖⁻¹ • z from e,
        smul_inv_smul₀ (norm_ne_zero_iff.2 hz0)]⟩
  obtain ⟨r, hr, hrW⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (t := interior {z | z ∈ D ↔ ‖z‖⁻¹ • z ∈ Q} ∩ H '' (Ψ ⁻¹' U))
    (isOpen_interior.inter (H.isOpen_image.2 (hU.preimage hΨ.continuous))) fun u hu => by
      have hu' := mem_sphere_zero_iff_norm.1 hu
      exact ⟨mem_interior_iff_mem_nhds.2 (hlocal u hu'),
        ⟨u, hγU (mem_image_of_mem Ψ hu), hH1 u hu'⟩⟩
  set e := min (r / 2) (1 / 2) with he
  have he0 : 0 < e := lt_min (half_pos hr) (by norm_num)
  have hs : ∀ (u : sphere (0 : ℂ) 1) (t : Icc (-1 : ℝ) 1),
      0 < 1 + e * (t : ℝ) ∧ ‖(1 + e * (t : ℝ)) • (u : ℂ)‖ = 1 + e * (t : ℝ) ∧
      (1 + e * (t : ℝ)) • (u : ℂ) ∈ thickening r (sphere (0 : ℂ) 1) := by
    intro u t
    have h1 : 0 < 1 + e * (t : ℝ) := by nlinarith [t.2.1, t.2.2, min_le_right (r / 2) (1 / 2)]
    refine ⟨h1, ?_, mem_thickening_iff.2 ⟨u, u.2, ?_⟩⟩
    · rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg h1.le]
    · rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos he0]
      exact (mul_le_of_le_one_right he0.le (abs_le.2 t.2)).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr))
  let a : sphere (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → ℂ := fun p =>
    Ψ (H.symm ((1 + e * (p.2 : ℝ)) • (p.1 : ℂ)))
  have ha0 : ∀ u, a (u, ⟨0, by norm_num⟩) = Ψ u := fun u => by
    simp only [a, mul_zero, add_zero, one_smul]
    rw [H.symm_apply_eq.2 (hH1 _ (mem_sphere_zero_iff_norm.1 u.2)).symm]
  refine ⟨a, ?_, ?_, ?_, fun u t => ?_⟩
  · refine (Continuous.isClosedEmbedding (hΨ.continuous.comp (H.symm.continuous.comp
      (by fun_prop))) fun p p' h => ?_).isEmbedding
    have h' := H.symm.injective (hΨ.injective h)
    have hn := congrArg norm h'
    rw [(hs p.1 p.2).2.1, (hs p'.1 p'.2).2.1] at hn
    have ht : (p.2 : ℝ) = p'.2 := mul_left_cancel₀ he0.ne' (add_left_cancel hn)
    simp only [ht] at h'
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ (hs p'.1 p'.2).1.ne' h')) (Subtype.ext ht)
  · rintro _ ⟨⟨u, t⟩, rfl⟩
    obtain ⟨w, hw, e'⟩ := (hrW (hs u t).2.2).2
    show Ψ (H.symm _) ∈ U
    rw [← e', H.symm_apply_apply]
    exact hw
  · simp only [ha0]
    exact (range_comp Ψ Subtype.val).trans (congrArg (Ψ '' ·) Subtype.range_coe)
  · have hmemD : ∀ z, Ψ (H.symm z) ∈ C ↔ z ∈ D := fun z =>
      ⟨fun h => ⟨_, h, H.apply_symm_apply z⟩, fun ⟨w, hw, e'⟩ => by
        rw [← e', H.symm_apply_apply]
        exact hw⟩
    have hint : (1 + e * (t : ℝ)) • (u : ℂ) ∈ D ↔
        ‖(1 + e * (t : ℝ)) • (u : ℂ)‖⁻¹ • (1 + e * (t : ℝ)) • (u : ℂ) ∈ Q :=
      show (1 + e * (t : ℝ)) • (u : ℂ) ∈ {z | z ∈ D ↔ ‖z‖⁻¹ • z ∈ Q} from
        interior_subset (hrW (hs u t).2.2).1
    rw [(hs u t).2.1, inv_smul_smul₀ (hs u t).1.ne'] at hint
    rw [ha0]
    show Ψ (H.symm _) ∈ C ↔ _
    rw [hmemD, hint, ← hDQ _ (mem_sphere_zero_iff_norm.1 u.2), ← hmemD,
      H.symm_apply_eq.2 (hH1 _ (mem_sphere_zero_iff_norm.1 u.2)).symm]

end Canon

end
