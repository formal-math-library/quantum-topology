import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClearCoupons
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Stability

/-!
# What close perturbations keep

Close perturbations of a boxed tangle keep the shape of the strands in the collars, a framing to
the left in the plane and, if they keep the depths, clear rectangles around the coupons.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- The first coordinates of the projection bound the norm. -/
lemma abs_sub_apply_le {x y : Space} {ε : ℝ} (h : ‖x - y‖ ≤ ε) (j : Fin 3) :
    |x j - y j| ≤ ε := (by simpa using PiLp.norm_apply_le (x - y) j : |x j - y j| ≤ ‖x - y‖).trans h

/-- An interval of length `η` near a free end lies in the outer half of a collar. -/
lemma exists_collar_margin (hG : IsBoxed G δ) :
    ∃ η > 0, ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ η → 1 - δ / 2 ≤ |G.curve (Sum.inr i) t 1| := by
  have key : ∀ q : Fin G.numEdges × Fin 2, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsFreeEnd G q.1 q.2 →
      ∀ t ∈ Icc (0 : ℝ) 1, |t - ((q.2 : ℕ) : ℝ)| ≤ η →
        1 - δ / 2 ≤ |G.curve (Sum.inr q.1) t 1| := by
    rintro ⟨i, b⟩
    by_cases hb : IsFreeEnd G i b
    · have hβ : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      have hc : ContinuousOn (fun t => G.curve (Sum.inr i) t 1) (Icc 0 1) :=
        (by fun_prop : Continuous fun x : Space => x 1).comp_continuousOn
          (contDiffOn_curve G (Sum.inr i)).continuousOn
      obtain ⟨r, hr, hrb⟩ := Metric.continuousWithinAt_iff.1 (hc _ hβ) (δ / 2) (half_pos hG.pos)
      filter_upwards [Ioo_mem_nhdsGT hr] with η hη _ t ht htη
      have h1 := hrb ht (by rw [Real.dist_eq]; exact htη.trans_lt hη.2)
      have h0 : |G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1| = 1 := (hG.free_mem i b hb).2.1
      have h2 := abs_sub_abs_le_abs_sub (G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1)
        (G.curve (Sum.inr i) t 1)
      rw [Real.dist_eq, abs_sub_comm] at h1
      linarith
    · exact Eventually.of_forall fun _ h => absurd h hb
  obtain ⟨η, h, hη⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨η, hη, fun i b hb => h (i, b) hb⟩

/-- Close perturbations have no loops in the outer halves of the collars and no level points of
arcs there. -/
lemma eventuallyClose_collar (hG : IsBoxed G δ) :
    EventuallyClose G fun p _ => (∀ i, ∀ t, |p (Sum.inl i) t 1| < 1 - δ / 2) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ / 2 ≤ |p (Sum.inr i) t 1| →
        derivWithin (p (Sum.inr i)) (Icc 0 1) t 1 ≠ 0 := by
  have key : ∀ i : Fin G.numEdges, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      1 - δ ≤ |G.curve (Sum.inr i) t 1| → ε < |speed G (Sum.inr i) t 1| := by
    intro i
    have hK : IsCompact {t ∈ Icc (0 : ℝ) 1 | 1 - δ ≤ |G.curve (Sum.inr i) t 1|} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const
        ((by fun_prop : Continuous fun x : Space => |x 1|).comp_continuousOn
          (contDiffOn_curve G (Sum.inr i)).continuousOn)) fun t ht => ht.1
    obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' (a := 0)
      (f := fun t => |speed G (Sum.inr i) t 1|)
      (((by fun_prop : Continuous fun x : Space => |x 1|).comp_continuousOn
        ((continuousOn_speed G (Sum.inr i)).mono fun t ht => ht.1)))
      fun t ht => abs_pos.2 (hG.collar i t ht.1 ht.2).2.1
    filter_upwards [Ioo_mem_nhdsGT hm] with ε hε t ht hy
    exact hε.2.trans_le (hmle t ⟨ht, hy⟩)
  filter_upwards [eventually_all.2 key, Ioo_mem_nhdsGT (half_pos hG.pos)] with ε hε hδ p f hp hc
  refine ⟨fun i t => ?_, fun i t ht hy h0 => ?_⟩
  · have h1 := abs_sub_apply_le (hc.of_mem_domain hp (Sum.inl i) (t := t) trivial).1 1
    have h2 : |G.curve (Sum.inl i) t 1| < 1 - δ := (hG.loop_mem i t).2
    linarith [(abs_sub_abs_le_abs_sub _ _).trans h1, hδ.2]
  · obtain ⟨h1, h2, -⟩ := hc (Sum.inr i) t ht
    have h3 := abs_sub_apply_le h2 1
    change |derivWithin (p (Sum.inr i)) (Icc 0 1) t 1 - _| ≤ ε at h3
    rw [h0, zero_sub, abs_neg] at h3
    exact absurd (hε i t ht (by
      linarith [(abs_sub_abs_le_abs_sub _ _).trans (abs_sub_apply_le h1 1), hδ.2]))
      (not_lt.2 h3)

/-- Close perturbations have no double points in the outer halves of the collars. -/
lemma eventuallyClose_collar_injective (hG : IsBoxed G δ) :
    EventuallyClose G fun p _ => ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      p (Sum.inr i) s 0 = p (Sum.inr j) t 0 → p (Sum.inr i) s 1 = p (Sum.inr j) t 1 →
        1 - δ / 2 ≤ |p (Sum.inr i) s 1| → i = j ∧ s = t := by
  have hloc : ∀ i : Fin G.numEdges, ∃ η > 0, EventuallyClose G fun p _ =>
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < η →
        p (Sum.inr i) s 1 = p (Sum.inr i) t 1 → 1 - δ / 2 ≤ |p (Sum.inr i) s 1| → s = t := by
    intro i
    set e : G.Strand := Sum.inr i
    have hK : IsCompact {t ∈ Icc (0 : ℝ) 1 | 1 - δ ≤ |G.curve e t 1|} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const
        ((by fun_prop : Continuous fun x : Space => |x 1|).comp_continuousOn
          (contDiffOn_curve G e).continuousOn)) fun t ht => ht.1
    obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' (a := 0) (f := fun t => |speed G e t 1|)
      (((by fun_prop : Continuous fun x : Space => |x 1|).comp_continuousOn
        ((continuousOn_speed G e).mono fun t ht => ht.1)))
      fun t ht => abs_pos.2 (hG.collar i t ht.1 ht.2).2.1
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_speed G e)) (m / 4)
      (by positivity)
    refine ⟨η, hη, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min (m / 4) (δ / 2) from
      lt_min (by positivity) (half_pos hG.pos))] with ε hε p f hp hc s hs t ht hst he hy
    have hε1 := hε.2.trans_le (min_le_left _ _)
    have hε2 := hε.2.trans_le (min_le_right _ _)
    have hms : m ≤ |speed G e s 1| := hmle s ⟨hs, by
      linarith [(abs_sub_abs_le_abs_sub _ _).trans (abs_sub_apply_le (hc e s hs).1 1)]⟩
    have hsub : uIcc s t ⊆ Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hs ht
    have hb : ∀ u ∈ uIcc s t, ‖derivWithin (p e) (G.domain e) u - speed G e s‖ ≤ m / 2 := by
      intro u hu'
      have h2 : ‖speed G e u - speed G e s‖ < m / 4 := by
        rw [← dist_eq_norm]
        refine hu _ (hsub hu') _ hs ?_
        rw [Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hu').trans_lt hst
      calc _ ≤ ‖derivWithin (p e) (G.domain e) u - speed G e u‖ + ‖speed G e u - speed G e s‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ m / 2 := by linarith [(hc e u (hsub hu')).2.1]
    have h := norm_sub_sub_smul_le_of_derivWithin (convex_uIcc s t)
      (hsub.trans (unit_subset_domain G e)) ((hp.smooth e).differentiableOn (by simp)) hb
      left_mem_uIcc right_mem_uIcc
    have h' := (by simpa using PiLp.norm_apply_le (p e t - p e s - (t - s) • speed G e s) 1 :
      |p e t 1 - p e s 1 - (t - s) * speed G e s 1| ≤ _).trans h
    rw [he, sub_self, zero_sub, abs_neg, abs_mul] at h'
    by_contra hne
    have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    nlinarith
  choose η hη hl using hloc
  have hfar : ∀ q : Fin G.numEdges × Fin G.numEdges, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ ≤ |G.curve (Sum.inr q.1) s 1| →
        1 - δ ≤ |G.curve (Sum.inr q.2) t 1| → (q.1 = q.2 → η q.1 ≤ |t - s|) →
          ε < |G.curve (Sum.inr q.1) s 0 - G.curve (Sum.inr q.2) t 0| +
            |G.curve (Sum.inr q.1) s 1 - G.curve (Sum.inr q.2) t 1| := by
    rintro ⟨i, j⟩
    let K : Set (ℝ × ℝ) := ({q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
      1 - δ ≤ |G.curve (Sum.inr i) q.1 1|} ∩ {q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
      1 - δ ≤ |G.curve (Sum.inr j) q.2 1|}) ∩ {q | i = j → η i ≤ |q.2 - q.1|}
    have hs : ∀ k j', ContinuousOn (fun q : ℝ × ℝ => G.curve (Sum.inr k) q.1 j')
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun k j' =>
      (by fun_prop : Continuous fun x : Space => x j').comp_continuousOn
        ((contDiffOn_curve G (Sum.inr k)).continuousOn.comp continuousOn_fst fun q hq => hq.1)
    have ht : ∀ k j', ContinuousOn (fun q : ℝ × ℝ => G.curve (Sum.inr k) q.2 j')
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun k j' =>
      (by fun_prop : Continuous fun x : Space => x j').comp_continuousOn
        ((contDiffOn_curve G (Sum.inr k)).continuousOn.comp continuousOn_snd fun q hq => hq.2)
    have hcl : IsClosed K := by
      refine (((isClosed_Icc.prod isClosed_Icc).isClosed_le continuousOn_const (hs i 1).abs).inter
        ((isClosed_Icc.prod isClosed_Icc).isClosed_le continuousOn_const (ht j 1).abs)).inter ?_
      by_cases hij : i = j
      · simp only [hij, forall_true_left]
        exact isClosed_le continuous_const (by fun_prop)
      · simp [hij]
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl
      fun q hq => hq.1.1.1
    obtain ⟨ρ, hρ, hρle⟩ := hK.exists_forall_le' (a := 0)
      (f := fun q => |G.curve (Sum.inr i) q.1 0 - G.curve (Sum.inr j) q.2 0| +
        |G.curve (Sum.inr i) q.1 1 - G.curve (Sum.inr j) q.2 1|)
      ((((hs i 0).sub (ht j 0)).abs.add ((hs i 1).sub (ht j 1)).abs).mono fun q hq => hq.1.1.1)
      fun q hq => by
        by_contra hle
        rw [not_lt] at hle
        have a0 := abs_nonneg (G.curve (Sum.inr i) q.1 0 - G.curve (Sum.inr j) q.2 0)
        have a1 := abs_nonneg (G.curve (Sum.inr i) q.1 1 - G.curve (Sum.inr j) q.2 1)
        have e0 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) a0))
        have e1 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) a1))
        have z1 : G.curve (Sum.inr i) q.1 2 = 0 := (hG.collar i q.1 hq.1.1.1.1 hq.1.1.2).1
        have z2 : G.curve (Sum.inr j) q.2 2 = 0 := (hG.collar j q.2 hq.1.2.1.2 hq.1.2.2).1
        have he : G.curve (Sum.inr i) q.1 = G.curve (Sum.inr j) q.2 := by
          ext k
          fin_cases k
          exacts [e0, e1, z1.trans z2.symm]
        obtain ⟨hij, k, hk, hk'⟩ := (sameParam_of_curve_eq G (a := (Sum.inr i, q.1))
          (b := (Sum.inr j, q.2)) hq.1.1.1.1 hq.1.2.1.2 he).exists_shift
        obtain rfl : k = 0 := hk
        have := hq.2 (Sum.inr.inj hij)
        rw [hk'] at this
        simp at this
        linarith [hη i]
    filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε s hsI t htI hsy hty hsep
    exact hε.2.trans_le (hρle (s, t) ⟨⟨⟨⟨hsI, htI⟩, hsy⟩, ⟨hsI, htI⟩, hty⟩, hsep⟩)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : Fin G.numEdges × Fin G.numEdges, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ ≤ |G.curve (Sum.inr q.1) s 1| →
        1 - δ ≤ |G.curve (Sum.inr q.2) t 1| → (q.1 = q.2 → η q.1 ≤ |t - s|) →
          4 * ε < |G.curve (Sum.inr q.1) s 0 - G.curve (Sum.inr q.2) t 0| +
            |G.curve (Sum.inr q.1) s 1 - G.curve (Sum.inr q.2) t 1| := by
    obtain ⟨ε₀, h₀, hε₀⟩ := ((eventually_all.2 hfar).and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT (div_pos (hε₀ : 0 < ε₀) four_pos)] with ε hε q s hs t ht h1 h2 h3
    linarith [h₀ q s hs t ht h1 h2 h3, hε.2]
  filter_upwards [eventually_all.2 hl, hsmall, Ioo_mem_nhdsGT (half_pos hG.pos)]
    with ε hl hsmall hδ p f hp hc i j s hs t ht h0 h1 hy
  by_cases hnear : i = j ∧ |t - s| < η i
  · obtain ⟨rfl, hst⟩ := hnear
    exact ⟨rfl, hl i p f hp hc s hs t ht hst h1 hy⟩
  · exfalso
    have ks := abs_le.1 (abs_sub_apply_le (hc (Sum.inr i) s hs).1 1)
    have kt := abs_le.1 (abs_sub_apply_le (hc (Sum.inr j) t ht).1 1)
    have ls := abs_le.1 (abs_sub_apply_le (hc (Sum.inr i) s hs).1 0)
    have lt := abs_le.1 (abs_sub_apply_le (hc (Sum.inr j) t ht).1 0)
    have us := (abs_sub_abs_le_abs_sub _ _).trans (abs_sub_apply_le (hc (Sum.inr i) s hs).1 1)
    have ut := (abs_sub_abs_le_abs_sub _ _).trans (abs_sub_apply_le (hc (Sum.inr j) t ht).1 1)
    have e1 := congrArg abs h1
    have h4 := hsmall (i, j) s hs t ht (by linarith [hδ.2]) (by linarith [hδ.2])
      fun hij => not_lt.1 fun hlt => hnear ⟨hij, hlt⟩
    have a0 : |G.curve (Sum.inr i) s 0 - G.curve (Sum.inr j) t 0| ≤ 2 * ε :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have a1 : |G.curve (Sum.inr i) s 1 - G.curve (Sum.inr j) t 1| ≤ 2 * ε :=
      abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- Close perturbations keep the framing on the left side of the projection. -/
lemma eventuallyClose_left (hleft : IsLeftFramed G) :
    EventuallyClose G fun p f => ∀ e, ∀ t ∈ G.domain e,
      0 < derivWithin (p e) (G.domain e) t 0 * f e t 1 -
        derivWithin (p e) (G.domain e) t 1 * f e t 0 := by
  let O : Set (Space × Space) := {q | 0 < q.1 0 * q.2 1 - q.1 1 * q.2 0}
  have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have key : ∀ e : G.Strand, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p f, IsPerturbation G p f →
      IsClose G ε p f → ∀ t ∈ G.domain e, (derivWithin (p e) (G.domain e) t, f e t) ∈ O := by
    intro e
    obtain ⟨r, hr, hrO⟩ := ((isCompact_window G e).image_of_continuousOn
      (((continuousOn_speed G e).prodMk (contDiffOn_framing G e).continuousOn).mono
        (window_subset_domain G e))).exists_thickening_subset_open hO
      (by rintro _ ⟨t, ht, rfl⟩; exact (hleft e t (window_subset_domain G e ht)).2)
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε p f hp hc t ht
    obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
    obtain ⟨-, hd, hf⟩ := hc e _ hk'
    rw [← apply_sub_shift (g := fun e => derivWithin (p e) (G.domain e)) hp.periodic_derivWithin hk,
      ← apply_sub_shift hp.periodic_field hk]
    refine hrO (Metric.mem_thickening_iff.2
      ⟨_, mem_image_of_mem _ (unit_subset_window G e hk'), ?_⟩)
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hd.trans_lt hε.2, hf.trans_lt hε.2⟩
  filter_upwards [eventually_all.2 key] with ε hε p f hp hc e t ht
  exact hε e p f hp hc t ht

/-- Close perturbations that keep the depths keep slightly smaller clear rectangles. -/
lemma exists_eventuallyClose_clear {ρ τ : Fin G.numCoupons → ℝ} (h : IsClear G ρ τ) :
    ∃ ρ' τ' : Fin G.numCoupons → ℝ, (∀ c, 0 < ρ' c ∧ 0 < τ' c) ∧
      (∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        |G.coupon c q 0 - couponCentre G c 0| < ρ' c / 2 ∧
          |G.coupon c q 1 - couponCentre G c 1| < τ' c) ∧
      (∀ c c', c ≠ c' → τ' c + τ' c' < |couponCentre G c 1 - couponCentre G c' 1|) ∧
      EventuallyClose G fun p _ => (∀ e t, p e t 2 = G.curve e t 2) →
        ∀ c e, ∀ t ∈ G.domain e, |p e t 0 - couponCentre G c 0| ≤ ρ' c →
          |p e t 1 - couponCentre G c 1| ≤ τ' c →
            p e t 2 = couponCentre G c 2 ∧ derivWithin (p e) (G.domain e) t 1 ≠ 0 ∧
              |p e t 0 - couponCentre G c 0| < ρ' c / 2 := by
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ c : Fin G.numCoupons, d < ρ c ∧ d < τ c ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, |G.coupon c q 0 - couponCentre G c 0| < (ρ c - d) / 2 ∧
        |G.coupon c q 1 - couponCentre G c 1| < τ c - d := by
    refine eventually_all.2 fun c => ?_
    have hc : Continuous (G.coupon c) := (G.smooth_coupon c).continuous
    obtain ⟨M₀, hM₀, h₀⟩ := isCompact_Icc.exists_forall_le' (a := 0)
      (f := fun q => ρ c / 2 - |G.coupon c q 0 - couponCentre G c 0|)
      (by fun_prop) fun q hq => sub_pos.2 (h.coupon_mem c q hq).1
    obtain ⟨M₁, hM₁, h₁⟩ := isCompact_Icc.exists_forall_le' (a := 0)
      (f := fun q => τ c - |G.coupon c q 1 - couponCentre G c 1|)
      (by fun_prop) fun q hq => sub_pos.2 (h.coupon_mem c q hq).2
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min (h.pos c).1 (h.pos c).2) (lt_min hM₀ hM₁))]
      with d hd
    simp only [mem_Ioo, lt_min_iff] at hd
    exact ⟨hd.2.1.1, hd.2.1.2, fun q hq => ⟨by linarith [h₀ q hq], by linarith [h₁ q hq]⟩⟩
  have hover : ∀ q : Fin G.numCoupons × G.Strand, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t ∈ window G q.2,
      |G.curve q.2 t 0 - couponCentre G q.1 0| ≤ ρ q.1 →
        |G.curve q.2 t 1 - couponCentre G q.1 1| ≤ τ q.1 →
          |G.curve q.2 t 0 - couponCentre G q.1 0| + 2 * d < ρ q.1 / 2 ∧
            d < |speed G q.2 t 1| := by
    rintro ⟨c, e⟩
    have hj : ∀ j, ContinuousOn (fun t => |G.curve e t j - couponCentre G c j|) (window G e) :=
      fun j => (((by fun_prop : Continuous fun x : Space => x j).comp_continuousOn
        ((contDiffOn_curve G e).continuousOn.mono (window_subset_domain G e))).sub
          continuousOn_const).abs
    have hK : IsCompact ({t ∈ window G e | |G.curve e t 0 - couponCentre G c 0| ≤ ρ c} ∩
        {t ∈ window G e | |G.curve e t 1 - couponCentre G c 1| ≤ τ c}) :=
      (isCompact_window G e).of_isClosed_subset
        (((isCompact_window G e).isClosed.isClosed_le (hj 0) continuousOn_const).inter
          ((isCompact_window G e).isClosed.isClosed_le (hj 1) continuousOn_const))
        fun t ht => ht.1.1
    obtain ⟨m, hm, hmle⟩ := hK.exists_forall_le' (a := 0)
      (f := fun t => min (ρ c / 2 - |G.curve e t 0 - couponCentre G c 0|) |speed G e t 1|)
      ((continuous_min.comp_continuousOn ((continuousOn_const.sub (hj 0)).prodMk
        ((by fun_prop : Continuous fun x : Space => |x 1|).comp_continuousOn
          ((continuousOn_speed G e).mono (window_subset_domain G e))))).mono fun t ht => ht.1.1)
      fun t ht => by
        obtain ⟨-, h1, h2⟩ := h.over c e t (window_subset_domain G e ht.1.1) ht.1.2 ht.2.2
        exact lt_min (sub_pos.2 h2) (abs_pos.2 h1)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hm)] with d hd t ht h0 h1
    have := le_min_iff.1 (hmle t ⟨⟨ht, h0⟩, ht, h1⟩)
    exact ⟨by linarith [hd.2, this.1], by linarith [hd.1, hd.2, this.2]⟩
  obtain ⟨d, ⟨hd, hover⟩, hd0⟩ :=
    ((hev.and (eventually_all.2 hover)).and self_mem_nhdsWithin).exists
  refine ⟨fun c => ρ c - d, fun c => τ c - d,
    fun c => ⟨sub_pos.2 (hd c).1, sub_pos.2 (hd c).2.1⟩, fun c => (hd c).2.2,
    fun c c' hcc => by
      have hd0' : (0 : ℝ) < d := hd0
      linarith [h.separated c c' hcc], ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos (hd0 : 0 < d))] with ε hε p f hp hc hdepth c e t ht h0 h1
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
  obtain ⟨hγ, hv, -⟩ := hc.of_mem_domain hp e ht
  have k0 := abs_le.1 (abs_sub_apply_le hγ 0)
  have k1 := abs_le.1 (abs_sub_apply_le hγ 1)
  have g0 : |G.curve e t 0 - couponCentre G c 0| ≤ ρ c := by
    have := abs_le.1 h0
    exact abs_le.2 ⟨by linarith [hε.2], by linarith [hε.2]⟩
  have g1 : |G.curve e t 1 - couponCentre G c 1| ≤ τ c := by
    have := abs_le.1 h1
    exact abs_le.2 ⟨by linarith [hε.2], by linarith [hε.2]⟩
  obtain ⟨gz, -, -⟩ := h.over c e t ht g0 g1
  obtain ⟨hx, hv1⟩ := hover (c, e) (t - k) (unit_subset_window G e hk')
    (by rwa [apply_sub_shift (periodic_curve G) hk])
    (by rwa [apply_sub_shift (periodic_curve G) hk])
  rw [apply_sub_shift (periodic_curve G) hk] at hx
  rw [apply_sub_shift (periodic_speed G) hk] at hv1
  refine ⟨(hdepth e t).trans gz, fun h00 => ?_, ?_⟩
  · have := abs_sub_apply_le hv 1
    rw [h00, zero_sub, abs_neg] at this
    linarith [hε.2]
  · have e1 := le_abs_self (G.curve e t 0 - couponCentre G c 0)
    have e2 := neg_abs_le (G.curve e t 0 - couponCentre G c 0)
    exact abs_lt.2 ⟨by linarith [hε.2], by linarith [hε.2]⟩

end Canon.Skein.RibbonTangle
