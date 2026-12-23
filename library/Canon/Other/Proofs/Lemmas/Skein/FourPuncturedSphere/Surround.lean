import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Curves
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CurveClassification

/-!
# Isotopic curves in a cut marked half plane

A plane function winds along a loop when its direction has no continuous angle of period one along
it. By the classification of the curves of the twice-punctured disc, curves of the marked half
plane inside an embedded such disc are isotopic when the functions that see its two punctures wind
along them in the same way.

## Main definitions

* `Canon.Skein.FourPuncturedSphere.Winds`
* `Canon.Skein.FourPuncturedSphere.IsCutChart`: an embedded twice-punctured disc with functions
  that see its punctures.

## Main results

* `Canon.Skein.FourPuncturedSphere.winds_of_crossing`
* `Canon.Skein.FourPuncturedSphere.IsCutChart.skein_eq_of_winds`
* `Canon.Skein.FourPuncturedSphere.IsCutChart.skein_eq_of_winds_left`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.FourPuncturedSphere

open TwicePuncturedDisc (standardLoop circlePoint exists_isIsotopic_standardLoop)

/-- The direction of a complex number; at `0` it is `1`. -/
def direction (z : ℂ) : Circle := Circle.exp z.arg

lemma coe_direction {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = z / ‖z‖ := by
  rw [direction, Circle.coe_exp, eq_div_iff (by simpa using hz)]
  linear_combination Complex.norm_mul_exp_arg_mul_I z

lemma _root_.ContinuousOn.direction {X : Type*} [TopologicalSpace X] {f : X → ℂ} {S : Set X}
    (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) :
    ContinuousOn (fun x => direction (f x)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 (continuousOn_iff_continuous_domRestrict.1
    ((hf.div (Complex.continuous_ofReal.comp_continuousOn hf.norm) fun x hx => ?_).congr
      fun x hx => coe_direction (h0 x hx)))
  simpa using h0 x hx

/-- A map of the closed unit disc to the circle has a continuous angle. -/
lemma exists_angle_of_closedBall {g : ℂ → Circle} (hg : ContinuousOn g (Metric.closedBall 0 1)) :
    ∃ L : ℂ → ℝ, Continuous L ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Circle.exp (L z) = g z := by
  let r : ℂ → ℂ := fun z => (1 / max 1 ‖z‖ : ℝ) • z
  have hr : Continuous r :=
    (show Continuous fun z : ℂ => (1 / max 1 ‖z‖ : ℝ) by
      fun_prop (disch := intro; positivity)).smul continuous_id
  have hm : ∀ z, r z ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_div, norm_one,
      Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift
    (g := fun p : ℝ × ℝ => g (r (Complex.equivRealProdCLM.symm p)))
    (hg.comp_continuous (hr.comp Complex.equivRealProdCLM.symm.continuous) fun _ => hm _)
  refine ⟨fun z => θ (Complex.equivRealProdCLM z), hθ.comp Complex.equivRealProdCLM.continuous,
    fun z hz => ?_⟩
  rw [hl, ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]

/-- The direction of the function has no continuous angle of period one along the loop. -/
def Winds (f : ℝ × ℝ → ℂ) (c : ℝ → ℝ × ℝ) : Prop :=
  ¬∃ θ : ℝ → ℝ, Continuous θ ∧ Periodic θ 1 ∧ ∀ t, Circle.exp (θ t) = direction (f (c t))

variable {f : ℝ × ℝ → ℂ} {c : ℝ → ℝ × ℝ}

/-- A function whose values avoid a ray does not wind. -/
lemma not_winds_of_slit (hc : Continuous fun t => f (c t)) (hper : Periodic c 1) {u : ℂ}
    (hu : ‖u‖ = 1) (h : ∀ t, u * f (c t) ∈ Complex.slitPlane) : ¬Winds f c := fun hw => by
  refine hw ⟨fun t => (u * f (c t)).arg - u.arg, ?_, fun t => by simp only [hper t], fun t => ?_⟩
  · refine Continuous.sub (continuous_iff_continuousAt.2 fun t => ?_) continuous_const
    exact (Complex.continuousAt_arg (h t)).comp (f := fun t => u * f (c t))
      (continuous_const.mul hc).continuousAt
  · have hu0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
    have hz : f (c t) ≠ 0 := fun e => Complex.slitPlane_ne_zero (h t) (by rw [e, mul_zero])
    refine Circle.ext ?_
    rw [Circle.exp_sub, Circle.coe_div, ← direction, ← direction,
      coe_direction (mul_ne_zero hu0 hz), coe_direction hu0, coe_direction hz, norm_mul, hu,
      one_mul, Complex.ofReal_one, div_one]
    field_simp

/-- A function winds if on one arc its zeros of the imaginary part are negative and on the other
positive, and the imaginary part changes sign between them. -/
theorem winds_of_crossing (hf : ∀ t, f (c t) ≠ 0) {a b : ℝ} (hab : a < b) (hba : b < a + 1)
    (hsign : (f (c a)).im * (f (c b)).im < 0)
    (hneg : ∀ t ∈ Icc a b, (f (c t)).im = 0 → (f (c t)).re < 0)
    (hpos : ∀ t ∈ Icc b (a + 1), (f (c t)).im = 0 → 0 < (f (c t)).re) : Winds f c := by
  rintro ⟨θ, hθc, hθp, hl⟩
  have key : ∀ t, (f (c t)).re = ‖f (c t)‖ * cos (θ t) ∧
      (f (c t)).im = ‖f (c t)‖ * sin (θ t) := fun t => by
    have e := congrArg (fun w : Circle => (w : ℂ)) (hl t)
    simp only [Circle.coe_exp, coe_direction (hf t)] at e
    rw [eq_div_iff (by simpa using hf t)] at e
    constructor <;> [rw [← congrArg Complex.re e]; rw [← congrArg Complex.im e]] <;>
      simp [Complex.exp_re, Complex.exp_im, mul_comm]
  have hn : ∀ t, 0 < ‖f (c t)‖ := fun t => norm_pos_iff.2 (hf t)
  -- the angle passes no even multiple of `π` on the first arc and no odd one on the second
  have h₁ : ∀ t ∈ Icc a b, ∀ k : ℤ, θ t ≠ k * (2 * π) := fun t ht k e => by
    have h := key t
    rw [e, cos_int_mul_two_pi, show sin ((k : ℝ) * (2 * π)) = 0 by
      rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]] at h
    have := hneg t ht (by simpa using h.2)
    linarith [h.1, hn t]
  have h₂ : ∀ t ∈ Icc b (a + 1), ∀ k : ℤ, θ t ≠ k * (2 * π) + π := fun t ht k e => by
    have h := key t
    rw [e, cos_add_pi, sin_add_pi, cos_int_mul_two_pi,
      show sin ((k : ℝ) * (2 * π)) = 0 by
      rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]] at h
    have := hpos t ht (by simpa using h.2)
    linarith [h.1, hn t]
  obtain ⟨k, hk₀, hk₁⟩ : ∃ k : ℤ, (k : ℝ) * (2 * π) < θ a ∧ θ a < (k + 1) * (2 * π) := by
    refine ⟨⌊θ a / (2 * π)⌋, lt_of_le_of_ne ?_ fun e => h₁ a ⟨le_rfl, hab.le⟩ _ e.symm, ?_⟩
    · exact (le_div_iff₀ two_pi_pos).1 (Int.floor_le _)
    · exact (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one _)
  have hb : (k : ℝ) * (2 * π) < θ b ∧ θ b < (k + 1) * (2 * π) := by
    constructor <;> by_contra! h
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hab.le hθc.continuousOn ⟨h, hk₀.le⟩
      exact h₁ t ht k e
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab.le hθc.continuousOn ⟨hk₁.le, h⟩
      exact h₁ t ht (k + 1) (e.trans (by push_cast; ring))
  have side : ∀ t, (k : ℝ) * (2 * π) < θ t → θ t < (k + 1) * (2 * π) →
      (θ t < k * (2 * π) + π → 0 < (f (c t)).im) ∧
      (k * (2 * π) + π < θ t → (f (c t)).im < 0) := fun t h h' => by
    have hs : sin (θ t) = sin (θ t - k * (2 * π)) := (sin_sub_int_mul_two_pi _ _).symm
    refine ⟨fun hl => ?_, fun hg => ?_⟩ <;> rw [(key t).2, hs]
    · exact mul_pos (hn t) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · refine mul_neg_of_pos_of_neg (hn t) ?_
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have opp : θ a < k * (2 * π) + π ∧ k * (2 * π) + π < θ b ∨
      θ b < k * (2 * π) + π ∧ k * (2 * π) + π < θ a := by
    rcases lt_trichotomy (θ a) (k * (2 * π) + π) with h | h | h <;>
      rcases lt_trichotomy (θ b) (k * (2 * π) + π) with h' | h' | h'
    · nlinarith [(side a hk₀ hk₁).1 h, (side b hb.1 hb.2).1 h']
    · exact absurd h' (h₂ b ⟨le_rfl, hba.le⟩ k)
    · exact .inl ⟨h, h'⟩
    iterate 3 exact absurd (hθp a ▸ h) (h₂ (a + 1) ⟨hba.le, le_rfl⟩ k)
    · exact .inr ⟨h', h⟩
    · exact absurd h' (h₂ b ⟨le_rfl, hba.le⟩ k)
    · nlinarith [(side a hk₀ hk₁).2 h, (side b hb.1 hb.2).2 h']
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc b (a + 1), θ t = k * (2 * π) + π := by
    rcases opp with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact intermediate_value_Icc' hba.le hθc.continuousOn ⟨(hθp a).le.trans h.le, h'.le⟩
    · exact intermediate_value_Icc hba.le hθc.continuousOn ⟨h.le, h'.le.trans (hθp a).ge⟩
  exact h₂ t ht k e

/-- An embedded twice-punctured disc in the marked half plane, and two functions on the half
plane, continuous off the punctures, the first of which vanishes nowhere on the disc around the
right puncture and the second nowhere on the disc around the left one. -/
structure IsCutChart (ι : ℝ × ℝ → ℝ × ℝ) (f g : ℝ × ℝ → ℂ) : Prop where
  smooth : ∀ p ∈ twicePuncturedDisc, ContDiffAt ℝ ∞ ι p
  mem : ∀ p ∈ twicePuncturedDisc, ι p ∈ markedPlane
  injOn : InjOn ι twicePuncturedDisc
  immersion : ∀ p ∈ twicePuncturedDisc, Injective (fderiv ℝ ι p)
  continuous_left : ∀ p ∈ markedPlane, ContinuousAt f p ∧ f p ≠ 0
  continuous_right : ∀ p ∈ markedPlane, ContinuousAt g p ∧ g p ≠ 0
  left_at : ∀ z : ℂ, ‖z‖ ≤ 1 → ContinuousAt (f ∘ ι) (2 + z.re, z.im) ∧
    f (ι (2 + z.re, z.im)) ≠ 0
  right_at : ∀ z : ℂ, ‖z‖ ≤ 1 → ContinuousAt (g ∘ ι) (-2 + z.re, z.im) ∧
    g (ι (-2 + z.re, z.im)) ≠ 0

lemma winds_of_isIsotopic {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane}
    (hf : ∀ p ∈ markedPlane, ContinuousAt f p ∧ f p ≠ 0) (h : γ.IsIsotopic δ)
    (hw : Winds f fun t => (γ t : ℝ × ℝ)) : Winds f fun t => (δ t : ℝ × ℝ) := by
  rintro ⟨η, hη, hηp, hηl⟩
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  obtain ⟨u, hu, hur⟩ := SimpleClosedCurve.exists_eq_reparam h1.le
  obtain ⟨d, -, hd⟩ := hu.apply_add_int
  have hcont : ContinuousOn f markedPlane := fun p hp => (hf p hp).1.continuousWithinAt
  refine hw ?_
  obtain ⟨θ, hθ, hθp, hθl⟩ := exists_periodic_lift_of_homotopy
    (G := fun p => direction (f ((Φ p.1).toFun p.2 : ℝ × ℝ)))
    (((hcont.direction fun p hp => (hf p hp).2).comp_continuous
      (continuous_subtype_val.comp hΦ.continuous) fun p => ((Φ p.1).toFun p.2).2))
    (fun s t => by simp only [(Φ s).periodic t]) (b := 1)
    ⟨η ∘ u, hη.comp hu.contDiff.continuous, fun t => by
      have := hd t 1
      simp only [Int.cast_one, one_mul] at this
      simp only [comp_apply, this]
      simpa using hηp.int_mul d (u t),
      fun t => by
        rw [comp_apply, hηl, ← congrFun hur t]
        rfl⟩ 0
  refine ⟨θ, hθ, hθp, fun t => ?_⟩
  rw [hθl t]
  exact congrArg (fun x : markedPlane => direction (f x)) (congrFun h0 t)

namespace IsCutChart

variable {ι : ℝ × ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℂ} (h : IsCutChart ι f g)
include h

/-- The chart as a map of the disc. -/
def map (p : twicePuncturedDisc) : markedPlane := ⟨ι p, h.mem p p.2⟩

lemma contMDiff_map : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ h.map :=
  (ContMDiff.subtypeVal_comp_iff markedPlane _).1 fun p =>
    ((h.smooth p p.2).contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt)

lemma map_injective : Injective h.map := fun p q e =>
  Subtype.ext (h.injOn p.2 q.2 (congrArg Subtype.val e))

lemma bijective_mfderiv_map (p : twicePuncturedDisc) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h.map p) := by
  have hv := fun (U : TopologicalSpace.Opens (ℝ × ℝ)) (q : U) =>
    (contMDiff_subtype_val (n := ∞) (I := 𝓘(ℝ, ℝ × ℝ)) (U := U)).mdifferentiableAt (x := q)
      (by simp)
  have h₁ := mfderiv_comp p (hv _ (h.map p)) (h.contMDiff_map.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp p (g := ι) ((h.smooth p p.2).contMDiffAt.mdifferentiableAt (by simp))
    (hv _ p)
  rw [mfderiv_opens_val] at h₁
  rw [mfderiv_opens_val, mfderiv_eq_fderiv] at h₂
  have e : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h.map p = fderiv ℝ ι p :=
    ContinuousLinearMap.ext fun w => (DFunLike.congr_fun h₁ w).symm.trans (DFunLike.congr_fun h₂ w)
  rw [e]
  exact ⟨h.immersion p p.2, LinearMap.surjective_of_injective
    (f := (fderiv ℝ ι p).toLinearMap) (h.immersion p p.2)⟩

lemma immersion_map (δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :
    ∃ γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane, ∀ t, γ t = h.map (δ t) :=
  ⟨{ toFun := fun t => h.map (δ t)
     contMDiff_toFun := h.contMDiff_map.comp δ.contMDiff_toFun
     periodic := fun t => congrArg h.map (δ.periodic t)
     injective_mod := fun s t e => δ.injective_mod s t (h.map_injective e)
     immersion := fun t e => δ.immersion t ((h.bijective_mfderiv_map (δ t)).1
      ((DFunLike.congr_fun (mfderiv_comp t (h.contMDiff_map.mdifferentiableAt (by simp))
        (δ.contMDiff_toFun.mdifferentiableAt (by simp))) (1 : ℝ)).symm.trans
          (e.trans (map_zero _).symm))) }, fun _ => rfl⟩

lemma exists_preimage (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane)
    (hγ : ∀ t, ∃ p ∈ twicePuncturedDisc, ι p = γ t) :
    ∃ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc, ∀ t, h.map (δ t) = γ t := by
  have : Nonempty twicePuncturedDisc := let ⟨p, hp, _⟩ := hγ 0; ⟨⟨p, hp⟩⟩
  obtain ⟨hU, hs⟩ := isOpen_range_and_contMDiffOn_invFun h.contMDiff_map h.map_injective
    h.bijective_mfderiv_map
  have hr : ∀ t, γ t ∈ range h.map := fun t => by
    obtain ⟨p, hp, e⟩ := hγ t
    exact ⟨⟨p, hp⟩, Subtype.ext e⟩
  have hl : ∀ t, h.map (invFun h.map (γ t)) = γ t := fun t => invFun_eq (hr t)
  refine ⟨{ toFun := fun t => invFun h.map (γ t)
            contMDiff_toFun := hs.comp_contMDiff γ.contMDiff_toFun hr
            periodic := fun t => congrArg (invFun h.map) (γ.periodic t)
            injective_mod := fun s t e => γ.injective_mod s t
              ((hl s).symm.trans ((congrArg h.map e).trans (hl t)))
            immersion := fun t e => γ.immersion t ?_ }, hl⟩
  have hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t => invFun h.map (γ t) :=
    hs.comp_contMDiff γ.contMDiff_toFun hr
  have hcomp := mfderiv_comp t (h.contMDiff_map.mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp) (x := t))
  rw [show h.map ∘ (fun t => invFun h.map (γ t)) = γ.toFun from funext hl] at hcomp
  rw [hcomp]
  exact (congrArg (fun w => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h.map (invFun h.map (γ t)) w) e).trans
    (ContinuousLinearMap.map_zero _)

lemma not_winds_of_disc (δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc)
    (hδ : δ.BoundsDisc) : ¬Winds f fun t => ι (δ t) := fun hw => by
  classical
  obtain ⟨j, hj, hjr⟩ := hδ
  let q : ℂ → Circle := fun z => if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then
    direction (f (ι (j ⟨z, hz⟩))) else 1
  have hjm : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (h.map (j z) : ℝ × ℝ) :=
    continuous_subtype_val.comp (h.contMDiff_map.continuous.comp hj.continuous)
  have hq : ContinuousOn q (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : ContinuousOn f markedPlane := fun p hp =>
      (h.continuous_left p hp).1.continuousWithinAt
    exact (((hcont.direction fun p hp => (h.continuous_left p hp).2)).comp_continuous hjm
      fun z => (h.map (j z)).2).congr fun z => by
        simp only [Set.domRestrict_apply, q, dif_pos z.2]
        rfl
  obtain ⟨L, hL, hLl⟩ := exists_angle_of_closedBall hq
  have hmem : ∀ t, δ t ∈ range j := fun t => by
    obtain ⟨z, -, hz⟩ := hjr.symm.le (⟨t, rfl⟩ : δ t ∈ δ.range)
    exact ⟨z, hz⟩
  refine hw ⟨fun t => L (hj.toHomeomorph.symm ⟨δ t, hmem t⟩).1, ?_, fun t => ?_, fun t => ?_⟩
  · exact hL.comp (continuous_subtype_val.comp (hj.toHomeomorph.symm.continuous.comp
      (δ.contMDiff_toFun.continuous.subtype_mk hmem)))
  · simp only [show δ (t + 1) = δ t from δ.periodic t]
  · rw [hLl _ (hj.toHomeomorph.symm ⟨δ t, hmem t⟩).2]
    simp only [q, dif_pos (hj.toHomeomorph.symm ⟨δ t, hmem t⟩).2, Subtype.coe_eta]
    rw [show j (hj.toHomeomorph.symm ⟨δ t, hmem t⟩) = δ t from
      congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨δ t, hmem t⟩)]

omit h in
/-- A function that vanishes nowhere on the disc around a puncture does not wind around it. -/
lemma not_winds_circlePoint {e : ℝ} {k : ℝ × ℝ → ℂ}
    (hk : ∀ z : ℂ, ‖z‖ ≤ 1 → ContinuousAt (k ∘ ι) (e + z.re, z.im) ∧
      k (ι (e + z.re, z.im)) ≠ 0) :
    ¬Winds k fun t => ι (circlePoint e 1 t) := fun hw => by
  have hq : ContinuousOn (fun z : ℂ => k (ι (e + z.re, z.im))) (Metric.closedBall 0 1) := fun z hz
      =>
    ((hk z (mem_closedBall_zero_iff.1 hz)).1.comp (f := fun z : ℂ => (e + z.re, z.im))
      (by fun_prop)).continuousWithinAt
  obtain ⟨L, hL, hLl⟩ := exists_angle_of_closedBall
    (hq.direction fun z hz => (hk z (mem_closedBall_zero_iff.1 hz)).2)
  refine hw ⟨fun t => L (Circle.exp (2 * π * t)), by fun_prop, fun t => ?_, fun t => ?_⟩
  · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · rw [hLl _ (by simp [-Circle.coe_exp, Circle.norm_coe])]
    simp [circlePoint, Complex.exp_re, Complex.exp_im]

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A winding curve of the cut half plane is isotopic to the image of a loop of the disc. -/
lemma exists_standardLoop (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane)
    (hγ : ∀ t, ∃ p ∈ twicePuncturedDisc, ι p = γ t) (hw : Winds f fun t => (γ t : ℝ × ℝ)) :
    ∃ i : Fin 3, i ≠ 1 ∧ ∃ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane,
      (∀ t, δ t = h.map (standardLoop i t)) ∧ γ.IsIsotopic δ := by
  obtain ⟨γ', hγ'⟩ := h.exists_preimage γ hγ
  have he : (fun t => (γ t : ℝ × ℝ)) = fun t => ι (γ' t) := funext fun t =>
    (congrArg Subtype.val (hγ' t)).symm
  obtain ⟨i, hi⟩ := exists_isIsotopic_standardLoop γ'
    fun hd => h.not_winds_of_disc γ' hd (he ▸ hw)
  obtain ⟨δ, hδ⟩ := h.immersion_map (standardLoop i)
  have hiso : γ.IsIsotopic δ := by
    obtain ⟨Φ, hΦ, h0, h1⟩ := hi
    choose Ψ hΨ using fun s => h.immersion_map (Φ s)
    refine ⟨Ψ, ?_, funext fun t => ?_, ?_⟩
    · exact (h.contMDiff_map.comp hΦ).congr fun p => hΨ p.1 p.2
    · show Ψ 0 t = γ t
      rw [hΨ, ← hγ' t]
      exact congrArg h.map (congrFun h0 t)
    · rw [SimpleClosedCurve.range, SimpleClosedCurve.range, funext hδ, funext (hΨ 1),
        show (fun t => h.map (Φ 1 t)) = h.map ∘ (Φ 1).toFun from rfl,
        show (fun t => h.map (standardLoop i t)) = h.map ∘ (standardLoop i).toFun from rfl,
        range_comp, range_comp]
      exact congrArg _ h1
  refine ⟨i, fun e => ?_, δ, hδ, hiso⟩
  subst e
  refine not_winds_circlePoint (k := f) h.left_at ?_
  have := winds_of_isIsotopic h.continuous_left hiso hw
  rw [show (fun t => (δ t : ℝ × ℝ)) = fun t => ι (standardLoop 1 t) from
    funext fun t => congrArg Subtype.val (hδ t)] at this
  exact this

/-- Curves of the cut half plane around both punctures have one skein; each may have its own
functions that see the punctures. -/
theorem skein_eq_of_winds {f' g' : ℝ × ℝ → ℂ} (h' : IsCutChart ι f' g')
    {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane}
    (hγ : ∀ t, ∃ p ∈ twicePuncturedDisc, ι p = γ t)
    (hδ : ∀ t, ∃ p ∈ twicePuncturedDisc, ι p = δ t)
    (hγf : Winds f fun t => (γ t : ℝ × ℝ)) (hγg : Winds g fun t => (γ t : ℝ × ℝ))
    (hδf : Winds f' fun t => (δ t : ℝ × ℝ)) (hδg : Winds g' fun t => (δ t : ℝ × ℝ)) :
    γ.skein orientation R A = δ.skein orientation R A := by
  have key : ∀ {f g : ℝ × ℝ → ℂ} (h : IsCutChart ι f g)
      {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane},
      (∀ t, ∃ p ∈ twicePuncturedDisc, ι p = γ t) → Winds f (fun t => (γ t : ℝ × ℝ)) →
      Winds g (fun t => (γ t : ℝ × ℝ)) → ∃ ε : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane,
        (∀ t, ε t = h.map (standardLoop 2 t)) ∧ γ.IsIsotopic ε := by
    intro f g h γ hγ hf hg
    obtain ⟨i, hi, ε, hε, hiso⟩ := h.exists_standardLoop γ hγ hf
    fin_cases i
    · refine absurd ?_ (not_winds_circlePoint h.right_at)
      have := winds_of_isIsotopic h.continuous_right hiso hg
      rwa [show (fun t => (ε t : ℝ × ℝ)) = fun t => ι (standardLoop 0 t) from
        funext fun t => congrArg Subtype.val (hε t)] at this
    · exact absurd rfl hi
    · exact ⟨ε, hε, hiso⟩
  obtain ⟨ε, hε, h₁⟩ := key h hγ hγf hγg
  obtain ⟨ε', hε', h₂⟩ := key h' hδ hδf hδg
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A (.trans _ _ _ h₁.flatLift
    (.trans _ _ _ ?_ h₂.symm.flatLift))
  refine SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_
  exact congrArg range (funext fun t => (hε t).trans (hε' t).symm)

/-- Curves of the cut half plane around the left puncture only have one skein, if some curve there
goes around both. -/
theorem skein_eq_of_winds_left {γ δ ε : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane}
    (hγ : ∀ t, ∃ p ∈ twicePuncturedDisc, ι p = γ t)
    (hδ : ∀ t, ∃ p ∈ twicePuncturedDisc, ι p = δ t)
    (hε : ∀ t, ∃ p ∈ twicePuncturedDisc, ι p = ε t)
    (hεf : Winds f fun t => (ε t : ℝ × ℝ)) (hεg : Winds g fun t => (ε t : ℝ × ℝ))
    (hγf : Winds f fun t => (γ t : ℝ × ℝ)) (hγg : ¬Winds g fun t => (γ t : ℝ × ℝ))
    (hδf : Winds f fun t => (δ t : ℝ × ℝ)) (hδg : ¬Winds g fun t => (δ t : ℝ × ℝ)) :
    γ.skein orientation R A = δ.skein orientation R A := by
  obtain ⟨i, hi, ε', hε', hisoε⟩ := h.exists_standardLoop ε hε hεf
  have two : i = 2 := by
    fin_cases i
    · refine absurd ?_ (not_winds_circlePoint h.right_at)
      have := winds_of_isIsotopic h.continuous_right hisoε hεg
      rwa [show (fun t => (ε' t : ℝ × ℝ)) = fun t => ι (standardLoop 0 t) from
        funext fun t => congrArg Subtype.val (hε' t)] at this
    · exact absurd rfl hi
    · rfl
  subst two
  have key : ∀ {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane},
      (∀ t, ∃ p ∈ twicePuncturedDisc, ι p = γ t) → Winds f (fun t => (γ t : ℝ × ℝ)) →
      ¬Winds g (fun t => (γ t : ℝ × ℝ)) → ∃ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane,
        (∀ t, δ t = h.map (standardLoop 0 t)) ∧ γ.IsIsotopic δ := by
    intro γ hγ hf hg
    obtain ⟨j, hj, δ, hδ, hiso⟩ := h.exists_standardLoop γ hγ hf
    fin_cases j
    · exact ⟨δ, hδ, hiso⟩
    · exact absurd rfl hj
    · refine absurd (winds_of_isIsotopic h.continuous_right hiso.symm ?_) hg
      have e : (fun t => (δ t : ℝ × ℝ)) = fun t => (ε' t : ℝ × ℝ) :=
        funext fun t => congrArg Subtype.val ((hδ t).trans (hε' t).symm)
      rw [e]
      exact winds_of_isIsotopic h.continuous_right hisoε hεg
  obtain ⟨u, hu, h₁⟩ := key hγ hγf hγg
  obtain ⟨v, hv, h₂⟩ := key hδ hδf hδg
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A (.trans _ _ _ h₁.flatLift
    (.trans _ _ _ ?_ h₂.symm.flatLift))
  refine SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_
  exact congrArg range (funext fun t => (hu t).trans (hv t).symm)

end IsCutChart

end Canon.Skein.FourPuncturedSphere

end
