import Canon.Other.Proofs.Lemmas.Knot.Framing.Parallels
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FrameAngle
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReplaceFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A chart along a short piece of a strand

Near an inner parameter of a strand with immersed projection the strand, the horizontal vector to
its left and the upward direction give coordinates, in which the strand is an axis. A small box of
these coordinates meets no other point of the tangle.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

open LineKink (axis)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The coordinates along the strand `e` around the parameter `t₀`, to its left and upwards. -/
def chartAlong (G : Tangle κ Coupon) (e : G.Strand) (t₀ : ℝ) (q : Space) : Space :=
  G.curve e (t₀ + q 1) + q 0 • fieldVec (speed G e (t₀ + q 1)) 0 1 + q 2 • vertical

/-- The interior of the unit interval consists of parameters. -/
lemma Ioo_subset_domain (G : Tangle κ Coupon) (e : G.Strand) : Ioo (0 : ℝ) 1 ⊆ G.domain e :=
  Ioo_subset_Icc_self.trans (unit_subset_domain G e)

/-- Inside the unit interval a strand moves with its velocity. -/
lemma hasDerivAt_curve (G : Tangle κ Coupon) (e : G.Strand) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (G.curve e) (speed G e t) t := by
  have hn : G.domain e ∈ 𝓝 t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (Ioo_subset_domain G e)
  rw [speed_eq_derivWithin, derivWithin_of_mem_nhds hn]
  exact (((contDiffOn_curve G e).contDiffAt hn).differentiableAt (by simp)).hasDerivAt

/-- A part of the tangle near an inner point of a strand belongs to parameters near it. -/
lemma eventually_sameParam_near (G : Tangle κ Coupon) (e₀ : G.Strand) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 (G.curve e₀ t₀), ∀ e, ∀ t ∈ G.domain e, G.curve e t = x →
      ∃ u ∈ Icc (0 : ℝ) 1, |u - t₀| < η ∧ SameParam G (e, t) (e₀, u) := by
  classical
  let K : G.Strand → Set ℝ := fun e =>
    if e = e₀ then Icc (0 : ℝ) 1 \ Metric.ball t₀ η else Icc 0 1
  have hK : ∀ e, IsCompact (K e) := fun e => by
    unfold K
    split_ifs
    exacts [isCompact_Icc.diff Metric.isOpen_ball, isCompact_Icc]
  have hK01 : ∀ e, K e ⊆ Icc (0 : ℝ) 1 := fun e => by
    unfold K
    split_ifs
    exacts [sdiff_subset, subset_rfl]
  have hfar : ∀ e, ∀ᶠ x in 𝓝 (G.curve e₀ t₀), x ∉ G.curve e '' K e := fun e => by
    refine (((hK e).image_of_continuousOn ((contDiffOn_curve G e).continuousOn.mono
      ((hK01 e).trans (unit_subset_domain G e)))).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨t, ht, he⟩
    obtain ⟨rfl, h⟩ := sameParam_of_curve_eq G (a := (e, t)) (b := (e₀, t₀))
      (unit_subset_domain G e (hK01 e ht)) (Ioo_subset_domain G e₀ ht₀) he
    have htt : t = t₀ := by
      rcases h with h | ⟨i, -, k, hk⟩
      · exact h
      · have h01 := hK01 _ ht
        change t₀ = t + k at hk
        have h1 : (k : ℝ) < 1 := by linarith [h01.1, ht₀.2]
        have h2 : (-1 : ℝ) < k := by linarith [h01.2, ht₀.1]
        have : k = 0 := by
          have h1' : k < 1 := by exact_mod_cast h1
          have h2' : -1 < k := by exact_mod_cast h2
          omega
        simp [hk, this]
    simp only [K, if_pos rfl] at ht
    exact ht.2 (by simpa [htt] using hη)
  filter_upwards [eventually_all.2 hfar] with x hx e t ht hxt
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
  have hc : G.curve e (t - k) = x := (apply_sub_shift (periodic_curve G) hk t).trans hxt
  have hnot : t - (k : ℝ) ∉ K e := fun hm => hx e ⟨_, hm, hc⟩
  by_cases he : e = e₀
  · subst he
    refine ⟨t - k, hk', ?_, ?_⟩
    · simp only [K, if_pos rfl] at hnot
      by_contra hc'
      exact hnot ⟨hk', fun hb => hc' (Real.dist_eq _ _ ▸ Metric.mem_ball.1 hb)⟩
    · exact sameParam_of_curve_eq G ht (unit_subset_domain G e hk') (hxt.trans hc.symm)
  · simp [K, he, hk'] at hnot

/-- A box around an inner parameter of a strand with immersed projection, in which the strand is
the axis, upwards stays upwards and the first direction points to the left. -/
structure IsChartWindow (G : Tangle κ Coupon) (e₀ : G.Strand) (t₀ h : ℝ) (δ : ℝ)
    (φ : Space → Space) : Prop where
  pos : 0 < h
  lt_left : 3 * h < t₀
  lt_right : t₀ + 3 * h < 1
  smooth : ContDiffOn ℝ ∞ φ {p | |p 1| < 2}
  injOn : InjOn φ {p | ∀ i, |p i| ≤ 1}
  injective_fderiv : ∀ p, (∀ i, |p i| ≤ 1) → Function.Injective (fderiv ℝ φ p)
  map_axis : ∀ σ, |σ| < 2 → φ (axis σ) = G.curve e₀ (t₀ + h * σ)
  fderiv_up : ∀ p, |p 1| < 2 → fderiv ℝ φ p vertical = h • vertical
  fderiv_left : ∀ σ, |σ| < 2 → fderiv ℝ φ (axis σ) (EuclideanSpace.single 0 1) =
    h • fieldVec (speed G e₀ (t₀ + h * σ)) 0 1
  mem : ∀ p, (∀ i, |p i| ≤ 1) → φ p ∈ modelBox ∧ |φ p 1| < 1 - δ ∧ φ p ∉ couponSet G
  only : ∀ p, (∀ i, |p i| ≤ 1) → ∀ e, ∀ t ∈ G.domain e, G.curve e t = φ p →
    ∃ σ, p = axis σ ∧ SameParam G (e, t) (e₀, t₀ + h * σ)

/-- A short piece around every inner parameter between the collars has a chart window. -/
theorem exists_isChartWindow (hreg : IsRegularProjection G) {e₀ : G.Strand} {t₀ δ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hmem : G.curve e₀ t₀ ∈ modelBox)
    (hmid : |G.curve e₀ t₀ 1| < 1 - δ) : ∃ h φ, IsChartWindow G e₀ t₀ h δ φ := by
  set Φ := chartAlong G e₀ t₀
  set S : Set Space := {q | t₀ + q 1 ∈ Ioo (0 : ℝ) 1} with hSdef
  have hSo : IsOpen S := isOpen_Ioo.preimage (by fun_prop)
  have hS0 : (0 : Space) ∈ S := by simpa [hSdef] using ht₀
  have hsm : ContDiffOn ℝ ∞ Φ S := by
    have hp : ContDiff ℝ ∞ fun q : Space => t₀ + q 1 := by fun_prop
    have hmaps : MapsTo (fun q : Space => t₀ + q 1) S (G.domain e₀) :=
      fun q hq => Ioo_subset_domain G e₀ hq
    have hv := (contDiffOn_speed G e₀).comp hp.contDiffOn hmaps
    exact (((contDiffOn_curve G e₀).comp hp.contDiffOn hmaps).add
      ((show ContDiffOn ℝ ∞ (fun q : Space => q 0) S by fun_prop).smul
        (contDiffOn_fieldVec hv contDiffOn_const contDiffOn_const))).add
      ((show ContDiffOn ℝ ∞ (fun q : Space => q 2) S by fun_prop).smul contDiffOn_const)
  have hdiff : ∀ q ∈ S, HasFDerivAt Φ (fderiv ℝ Φ q) q := fun q hq =>
    ((hsm.contDiffAt (hSo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hdir : ∀ q ∈ S, ∀ (x d : Space) (g : ℝ → Space), HasDerivAt g d 0 →
      (fun r : ℝ => Φ (q + r • x)) =ᶠ[𝓝 0] g → fderiv ℝ Φ q x = d := by
    intro q hq x d g hg he
    have h0 : HasDerivAt (fun r : ℝ => q + r • x) x 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add q
    have h1 := (hdiff q hq).comp_hasDerivAt_of_eq (0 : ℝ) h0 (by simp)
    exact h1.unique (hg.congr_of_eventuallyEq he)
  have hup : ∀ q ∈ S, fderiv ℝ Φ q vertical = vertical := fun q hq => by
    refine hdir q hq vertical vertical (fun r => Φ q + r • vertical) ?_ ?_
    · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const vertical).const_add (Φ q)
    · exact Eventually.of_forall fun r => by
        simp [Φ, chartAlong, vertical, add_smul, add_assoc]
  have hleft : ∀ x : ℝ, t₀ + x ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ Φ (EuclideanSpace.single 1 x) (EuclideanSpace.single 0 1) =
        fieldVec (speed G e₀ (t₀ + x)) 0 1 := fun x hx => by
    set L := fieldVec (speed G e₀ (t₀ + x)) 0 1
    refine hdir _ (by simpa [hSdef] using hx) _ L (fun r => G.curve e₀ (t₀ + x) + r • L) ?_ ?_
    · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const L).const_add (G.curve e₀ (t₀ + x))
    · exact Eventually.of_forall fun r => by simp [Φ, chartAlong, L]
  have hfwd : fderiv ℝ Φ 0 (EuclideanSpace.single 1 1) = speed G e₀ t₀ := by
    refine hdir 0 hS0 _ _ (fun r => G.curve e₀ (t₀ + r)) ?_ ?_
    · exact HasDerivAt.comp_const_add t₀ 0 (by simpa using hasDerivAt_curve G e₀ ht₀)
    · exact Eventually.of_forall fun r => by simp [Φ, chartAlong]
  have hinj : Function.Injective (fderiv ℝ Φ 0) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hx' : x = x 0 • (EuclideanSpace.single 0 1 : Space) + x 1 • EuclideanSpace.single 1 1 +
        x 2 • vertical := by
      ext i; fin_cases i <;> simp [vertical]
    have hl := hleft 0 (by simpa using ht₀)
    rw [show (EuclideanSpace.single 1 (0 : ℝ) : Space) = 0 by simp, add_zero] at hl
    rw [hx', map_add, map_add, map_smul, map_smul, map_smul, hl, hfwd, hup 0 hS0] at hx
    have e0 := congrArg (fun p : Space => p 0) hx
    have e1 := congrArg (fun p : Space => p 1) hx
    have e2 := congrArg (fun p : Space => p 2) hx
    simp [vertical] at e0 e1 e2
    have hq := planeSq_pos (hreg e₀ t₀ (Ioo_subset_domain G e₀ ht₀))
    set v := speed G e₀ t₀
    unfold planeSq at hq
    have h0 : x 0 = 0 := by
      have : x 0 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * e1 - v 1 * e0
      simpa [hq.ne'] using this
    have h1 : x 1 = 0 := by
      have : x 1 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * e0 + v 1 * e1
      simpa [hq.ne'] using this
    have h2 : x 2 = 0 := by simpa [h1, h0] using e2
    ext i; fin_cases i <;> simp [h0, h1, h2]
  -- a neighbourhood on which everything holds
  obtain ⟨U, hU, hUinj⟩ := exists_injOn_of_hasStrictFDerivAt
    ((hsm.contDiffAt (hSo.mem_nhds hS0)).hasStrictFDerivAt (by simp)) fun x hx =>
      hinj (hx.trans (map_zero _).symm)
  obtain ⟨m, hm, hmU⟩ := Metric.mem_nhds_iff.1 hU
  have hΦ0 : Φ 0 = G.curve e₀ t₀ := by simp [Φ, chartAlong]
  have hct : ContinuousAt Φ 0 := (hsm.contDiffAt (hSo.mem_nhds hS0)).continuousAt
  have hnc : G.curve e₀ t₀ ∉ couponSet G := by
    simp only [couponSet, mem_iUnion, not_exists]
    refine fun c => curve_notMem_coupon G e₀ ?_ c
    rcases e₀ with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · simpa [EmbeddedRibbonGraph.domain] using ht₀
  have hev : ∀ᶠ q in 𝓝 (0 : Space), q ∈ S ∧ Function.Injective (fderiv ℝ Φ q) ∧
      Φ q ∈ modelBox ∧ |Φ q 1| < 1 - δ ∧ Φ q ∉ couponSet G ∧
      (∀ e, ∀ t ∈ G.domain e, G.curve e t = Φ q →
        ∃ u ∈ Icc (0 : ℝ) 1, |u - t₀| < m ∧ SameParam G (e, t) (e₀, u)) := by
    have hfd : ContinuousAt (fderiv ℝ Φ) 0 :=
      ((hsm.contDiffAt (hSo.mem_nhds hS0)).fderiv_right (m := ∞) le_rfl).continuousAt
    have hh : ContinuousAt (fun q => Φ q 1) 0 :=
      (continuous_apply_one.continuousAt).comp hct
    filter_upwards [hSo.mem_nhds hS0,
      hfd.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hinj),
      hct.preimage_mem_nhds (isOpen_modelBox.mem_nhds (by rwa [hΦ0])),
      hh.abs.preimage_mem_nhds ((isOpen_Iio (a := 1 - δ)).mem_nhds (by simpa [hΦ0] using hmid)),
      hct.preimage_mem_nhds ((isClosed_couponSet G).isOpen_compl.mem_nhds (by rwa [hΦ0])),
      hct.eventually (by rw [hΦ0]; exact eventually_sameParam_near G e₀ ht₀ hm)]
      with q h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨d, hd, hdev⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨h, hh, h3, h4, h5⟩ : ∃ h : ℝ, 0 < h ∧ 3 * h < t₀ ∧ t₀ + 3 * h < 1 ∧
      3 * h < min d m := by
    refine ⟨min (min t₀ (1 - t₀)) (min d m) / 4, ?_, ?_, ?_, ?_⟩ <;>
      (have := lt_min (lt_min ht₀.1 (sub_pos.2 ht₀.2)) (lt_min hd hm)
       have h1 := min_le_left (min t₀ (1 - t₀)) (min d m)
       have h2 := min_le_right (min t₀ (1 - t₀)) (min d m)
       have h3 := min_le_left t₀ (1 - t₀)
       have h4 := min_le_right t₀ (1 - t₀)
       linarith)
  have hU2 : ∀ p : Space, |p 1| < 2 → h • p ∈ S := fun p hp => by
    have := abs_lt.1 hp
    show t₀ + (h • p) 1 ∈ Ioo (0 : ℝ) 1
    simp
    constructor <;> nlinarith
  have hnear : ∀ p : Space, (∀ i, |p i| ≤ 1) → ‖h • p‖ < min d m := fun p hp => by
    have h2 : ‖p‖ ≤ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      simp [Fin.sum_univ_three]
      nlinarith [abs_le.1 (hp 0), abs_le.1 (hp 1), abs_le.1 (hp 2)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    nlinarith [norm_nonneg p]
  have hball : ∀ p : Space, (∀ i, |p i| ≤ 1) → h • p ∈ Metric.ball (0 : Space) d := fun p hp => by
    simpa using (hnear p hp).trans_le (min_le_left _ _)
  have hfd : ∀ p : Space, |p 1| < 2 → ∀ x,
      fderiv ℝ (fun p => Φ (h • p)) p x = h • fderiv ℝ Φ (h • p) x := fun p hp x => by
    have h1 : HasFDerivAt (fun p => Φ (h • p)) _ p :=
      (hdiff _ (hU2 p hp)).comp p ((hasFDerivAt_id p).const_smul h)
    rw [h1.fderiv]
    simp
  have haxis : ∀ σ : ℝ, h • (axis σ : Space) = EuclideanSpace.single 1 (h * σ) := fun σ => by
    ext i; fin_cases i <;> simp [axis]
  refine ⟨h, fun p => Φ (h • p), hh, h3, h4,
    hsm.comp (contDiff_id.const_smul h).contDiffOn hU2, ?_, fun p hp => ?_, fun σ _ => ?_,
    fun p hp => ?_, fun σ hσ => ?_, fun p hp => ?_, fun p hp e t ht he => ?_⟩
  · intro p hp q hq e
    have hb : ∀ p : Space, (∀ i, |p i| ≤ 1) → h • p ∈ U := fun p hp =>
      hmU (by simpa using (hnear p hp).trans_le (min_le_right _ _))
    exact smul_right_injective Space hh.ne' (hUinj (hb p hp) (hb q hq) e)
  · intro x y e
    rw [hfd p (by linarith [hp 1]), hfd p (by linarith [hp 1])] at e
    exact (hdev _ (hball p hp)).2.1 (smul_right_injective Space hh.ne' e)
  · simp [Φ, chartAlong, axis]
  · rw [hfd p hp, hup _ (hU2 p hp)]
  · have hp : |(axis σ : Space) 1| < 2 := by simpa [axis] using hσ
    rw [hfd _ hp, haxis, hleft]
    have := hU2 _ hp
    rw [haxis] at this
    simpa [hSdef] using this
  · obtain ⟨-, -, a, b, c, -⟩ := hdev _ (hball p hp)
    exact ⟨a, b, c⟩
  · obtain ⟨u, hu, hum, hsame⟩ := (hdev _ (hball p hp)).2.2.2.2.2 e t ht he
    refine ⟨(u - t₀) / h, ?_, ?_⟩
    · refine smul_right_injective Space hh.ne' (hUinj ?_ ?_ ?_)
      · exact hmU (by simpa using (hnear p hp).trans_le (min_le_right _ _))
      · refine hmU ?_
        simp [haxis, mul_div_cancel₀ _ hh.ne', hum]
      · show Φ (h • p) = Φ (h • axis _)
        rw [← he, haxis, mul_div_cancel₀ _ hh.ne']
        obtain ⟨rfl, hk⟩ := hsame
        have : Φ (EuclideanSpace.single 1 (u - t₀)) = G.curve e u := by simp [Φ, chartAlong]
        rw [this]
        rcases hk with hk | ⟨i, hi, k, hk⟩
        · exact congrArg (G.curve e) hk
        · change e = Sum.inl i at hi
          change u = t + k at hk
          subst hi
          rw [hk]
          simpa using ((periodic_curve G i).int_mul k t).symm
    · rwa [mul_div_cancel₀ _ hh.ne', add_sub_cancel]

end Canon.Skein.RibbonTangle
