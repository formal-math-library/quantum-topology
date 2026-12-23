import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.GenericPush
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Stability
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Small pushes are small perturbations

A push keeps the ends, the velocities at the attached ends and the strands near the free ends,
and small coefficients give pushes that are close with their first derivatives, so there is a
generic push with any property that all close perturbations have.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ η : ℝ}

/-- The weights are not negative. -/
lemma weight_nonneg (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) (t : ℝ) :
    0 ≤ weight G η e t := by
  rcases e with i | i
  · exact zero_le_one
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The weight vanishes at both ends of an arc. -/
lemma weight_end (hη : 0 ≤ η) (i : Fin G.numEdges) (b : Fin 2) :
    weight G η (Sum.inr i) ((b : ℕ) : ℝ) = 0 := by
  classical
  have h0 : ∀ b' : Fin 2, endFactor G η i b' 0 = 0 := fun b' => by
    unfold endFactor
    exact Real.smoothTransition.zero_of_nonpos (by split_ifs <;> linarith)
  fin_cases b <;> simp [weight, h0]

/-- The weight is flat at both ends of an arc. -/
lemma deriv_weight_end (hη : 0 ≤ η) (i : Fin G.numEdges) (b : Fin 2) :
    deriv (weight G η (Sum.inr i)) ((b : ℕ) : ℝ) = 0 :=
  IsLocalMin.deriv_eq_zero <| Eventually.of_forall fun t => by
    rw [weight_end hη i b]
    exact weight_nonneg G η _ t

/-- The weight vanishes near the free ends. -/
lemma weight_eq_zero_of_free {i : Fin G.numEdges} {b : Fin 2} (hb : IsFreeEnd G i b) {t : ℝ}
    (h : |t - ((b : ℕ) : ℝ)| ≤ η) : weight G η (Sum.inr i) t = 0 := by
  classical
  have h' := abs_le.1 h
  fin_cases b <;> simp at h' <;> simp at hb <;> simp [weight]
  · left
    unfold endFactor
    rw [if_pos hb]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · right
    unfold endFactor
    rw [if_pos hb]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A parameter is moved, or is an end, or is near a free end. -/
lemma mem_movingSet_or (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) :
    t ∈ movingSet G η e ∨ (∃ i, ∃ b : Fin 2, e = Sum.inr i ∧ t = ((b : ℕ) : ℝ)) ∨
      ∃ i, ∃ b : Fin 2, e = Sum.inr i ∧ IsFreeEnd G i b ∧ |t - ((b : ℕ) : ℝ)| ≤ η := by
  classical
  rcases e with i | i
  · exact Or.inl ⟨by simp [EmbeddedRibbonGraph.domain], by simp [weight]⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  rcases ht'.1.eq_or_lt with h0 | h0
  · exact Or.inr (Or.inl ⟨i, 0, rfl, by simp [← h0]⟩)
  rcases ht'.2.eq_or_lt with h1 | h1
  · exact Or.inr (Or.inl ⟨i, 1, rfl, by simp [h1]⟩)
  by_cases hw : weight G η (Sum.inr i) t = 0
  · refine Or.inr (Or.inr ?_)
    rcases mul_eq_zero.1 (show endFactor G η i 0 t * endFactor G η i 1 (1 - t) = 0 from hw)
      with h | h
    · unfold endFactor at h
      rw [Real.smoothTransition.zero_iff_nonpos] at h
      split_ifs at h with hb
      · exact ⟨i, 0, rfl, hb, by simp [abs_of_pos h0]; linarith⟩
      · linarith
    · unfold endFactor at h
      rw [Real.smoothTransition.zero_iff_nonpos] at h
      split_ifs at h with hb
      · exact ⟨i, 1, rfl, hb, by simp [abs_of_neg (sub_neg.2 h1)]; linarith⟩
      · linarith
  · exact Or.inl
        ⟨by rw [show G.domain (Sum.inr i) = Icc 0 1 from rfl, interior_Icc]; exact ⟨h0, h1⟩,
      hw⟩

/-- Where the weight vanishes nothing is moved. -/
lemma pushCurve_of_weight_eq_zero (a : PushCoefficients G) {e : G.Strand} {t : ℝ}
    (h : weight G η e t = 0) : pushCurve G η a e t = G.curve e t := by
  simp [pushCurve, pushPlane, h]

/-- The velocity of a displacement. -/
lemma deriv_pushPlane (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) (e : G.Strand)
    (t : ℝ) :
    deriv (pushPlane G η a e) t = deriv (weight G η e) t • trigDeriv 0 a (strandIndex G e) t +
      weight G η e t • trigDeriv 1 a (strandIndex G e) t := by
  simpa [curveJet, pushJets] using congrFun (curveJet_pushPlane G η a e t) 1

/-- The velocity of a pushed strand. -/
lemma derivWithin_pushCurve (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) (e : G.Strand)
    {t : ℝ} (ht : t ∈ G.domain e) :
    derivWithin (pushCurve G η a e) (G.domain e) t =
      speed G e t + planeLift (deriv (pushPlane G η a e) t) := by
  have hg : ContDiff ℝ ∞ (pushPlane G η a e) :=
    (contDiff_pushPlane G η e).comp (contDiff_const.prodMk contDiff_id)
  have h1 := ((contDiffOn_curve G e).differentiableOn (by simp) t ht).hasDerivWithinAt
  have h2 := (planeLift.hasFDerivAt.comp_hasDerivAt t
    ((hg.differentiable (by simp) t).hasDerivAt)).hasDerivWithinAt (s := G.domain e)
  rw [speed_eq_derivWithin]
  exact (h1.fun_add h2).derivWithin (uniqueDiffOn_domain G e t ht)

/-- A push is a perturbation. -/
lemma isPerturbation_push (hη : 0 < η) (a : PushCoefficients G) :
    IsPerturbation G (pushCurve G η a) (framing G) where
  smooth := contDiffOn_pushCurve G η a
  smooth_field := contDiffOn_framing G
  periodic := periodic_pushCurve G η a
  periodic_field := periodic_framing G
  end_eq i b := pushCurve_of_weight_eq_zero a (weight_end hη.le i b)
  attached i b _ := by
    refine ⟨?_, rfl⟩
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    refine (derivWithin_pushCurve G η a (Sum.inr i) hb).trans ?_
    rw [deriv_pushPlane, weight_end hη.le i b, deriv_weight_end hη.le i b]
    simp
  free_eq := ⟨η, hη, fun i b hb t _ htb =>
    ⟨pushCurve_of_weight_eq_zero a (weight_eq_zero_of_free hb htb.le), rfl⟩⟩

/-- Pushes with small coefficients are close. -/
lemma eventually_isClose_push (G : Tangle κ Coupon) (η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0 : PushCoefficients G), IsClose G ε (pushCurve G η a) (framing G) := by
  have key : ∀ e : G.Strand, ∀ᶠ a in 𝓝 (0 : PushCoefficients G), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖planeLift (pushPlane G η a e t)‖ < ε ∧
        ‖planeLift (deriv (pushPlane G η a e) t)‖ < ε := by
    intro e
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc1 : Continuous fun q : PushCoefficients G × ℝ =>
        ‖planeLift (pushPlane G η q.1 e q.2)‖ :=
      (planeLift.continuous.comp (contDiff_pushPlane G η e).continuous).norm
    have hc2 : Continuous fun q : PushCoefficients G × ℝ =>
        ‖planeLift (deriv (pushPlane G η q.1 e) q.2)‖ := by
      simp only [deriv_pushPlane]
      have hw := contDiff_weight G η e
      exact (planeLift.continuous.comp
        ((((contDiff_deriv_top hw).continuous.comp continuous_snd).smul
          (contDiff_trigDeriv 0 (strandIndex G e)).continuous).add
          ((hw.continuous.comp continuous_snd).smul
            (contDiff_trigDeriv 1 (strandIndex G e)).continuous))).norm
    exact ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)).mem_nhds
      ⟨by simpa [pushPlane, trigDeriv] using hε, by simpa [deriv_pushPlane, trigDeriv] using hε⟩
  filter_upwards [eventually_all.2 key] with a ha e t ht
  obtain ⟨h1, h2⟩ := ha e t ht
  refine ⟨by simpa [pushCurve] using h1.le, ?_, by simpa using hε.le⟩
  rw [derivWithin_pushCurve G η a e (unit_subset_domain G e ht), add_sub_cancel_left]
  exact h2.le

/-- Closeness weakens. -/
lemma IsClose.mono {ε ε' : ℝ} {p f : G.Strand → ℝ → Space} (h : IsClose G ε p f) (hε : ε ≤ ε') :
    IsClose G ε' p f := fun e t ht =>
  let ⟨h1, h2, h3⟩ := h e t ht
  ⟨h1.trans hε, h2.trans hε, h3.trans hε⟩

/-- All close perturbations are boxed tangles reached by motions. -/
lemma eventuallyClose_motion (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) :
    EventuallyClose G fun p f => ∃ h : IsReplacement G p f,
      Nonempty (Motion G (replace G p f h)) ∧ ∃ δ' > 0, IsBoxed (replace G p f h) δ' := by
  obtain ⟨ε₀, hε₀, hm⟩ := exists_pos_motion hG hflat
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε p f hp hc
  exact hm p f hp (hc.mono hε.2.le)

/-- Some push is in general position and has every property of all close perturbations. -/
theorem exists_generic_push (hη : 0 < η) {Q : Set (ℝ × ℝ)} (hQ : Q.Finite) {H : Set ℝ}
    (hH : H.Finite) {P : (G.Strand → ℝ → Space) → (G.Strand → ℝ → Space) → Prop}
    (hP : EventuallyClose G P) :
    ∃ a, IsGenericMoving G η (pushCurve G η a) Q H ∧ P (pushCurve G η a) (framing G) := by
  obtain ⟨ε, hPε, hε⟩ := (hP.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_isClose_push G η hε)
  obtain ⟨a, ha, hgen⟩ := exists_norm_lt_isGenericMoving (G := G) η hQ hH hr
  exact ⟨a, hgen, hPε _ _ (isPerturbation_push hη a) (hball (by simpa using ha))⟩

end Canon.Skein.RibbonTangle
