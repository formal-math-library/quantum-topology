import Canon.Other.Proofs.Lemmas.Skein.LineKink.Reversal
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.LeftFraming
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.TurnAngles

/-!
# A tangle with immersed projection is isotopic to one framed as in a drawing

A full turn of the framing against the framing of a drawing is collected in a small window of its
strand and exchanged there for a kink. When no turn is left, the framing is deformed into the one
to the left in the plane of the drawing.
-/

noncomputable section

open Set Function Real Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

open LineKink (axis windowCoord oneTurn turnSign twistFrame IsLocalFamily)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ h t₀ : ℝ} {e₀ : G.Strand} {φ : Space → Space} {k : ℤ}

/-- A strand with twist comes between the collars. -/
lemma exists_middle_param (hG : IsBoxed G δ)
    (hreg : IsRegularProjection G) (hk : HasTwist G e₀ k) (hk0 : k ≠ 0) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, G.curve e₀ t₀ ∈ modelBox ∧ |G.curve e₀ t₀ 1| < 1 - δ := by
  rcases e₀ with i | i
  · exact ⟨1 / 2, by norm_num, hG.loop_mem i _⟩
  by_contra hno
  push Not at hno
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ ≤ |G.curve (Sum.inr i) t 1| := by
    intro t ht
    have hc : ContinuousOn (fun u => G.curve (Sum.inr i) u 1) (closure (Ioo 0 1)) := by
      rw [closure_Ioo zero_ne_one]
      exact (contDiffOn_euclidean.1 (contDiffOn_curve G (Sum.inr i)) 1).continuousOn
    exact le_on_closure (fun u hu => hno u hu (hG.edge_mem i u hu)) continuousOn_const hc.abs
      (by rwa [closure_Ioo zero_ne_one])
  obtain ⟨θ, ⟨hθ, hexp⟩, hinc⟩ := hk
  have hcos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < cos (θ t) := by
    intro t ht
    obtain ⟨-, -, hl⟩ := hG.collar i t ht (hlow t ht)
    have hre : 0 < (frameCoord G (Sum.inr i) t).re :=
      div_pos ((isFramedLeft_iff G (Sum.inr i) t).1 hl).2 (planeSq_pos (hreg (Sum.inr i) t ht))
    rw [hexp t ht, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hre
    exact (pos_iff_pos_of_mul_pos hre).1
      (norm_pos_iff.2 ((frameCoord_smooth hreg (Sum.inr i)).2.2 t ht))
  have h1 := hinc 0 (left_mem_Icc.2 zero_le_one) (show (0 : ℝ) + 1 ∈ Icc (0 : ℝ) 1 by norm_num)
  rw [zero_add] at h1
  have h2 : θ 0 + π ∈ uIcc (θ 0) (θ 1) ∨ θ 0 - π ∈ uIcc (θ 0) (θ 1) := by
    rcases (Int.lt_or_gt_of_ne hk0) with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.lt_add_one_iff.1 (by linarith : k < -1 + 1)
      exact .inr ⟨min_le_of_right_le (by nlinarith [pi_pos]),
        le_max_of_le_left (by linarith [pi_pos])⟩
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact .inl ⟨min_le_of_left_le (by linarith [pi_pos]),
        le_max_of_le_right (by nlinarith [pi_pos])⟩
  have hc0 := hcos 0 (left_mem_Icc.2 zero_le_one)
  have hivt := intermediate_value_uIcc (f := θ) (a := 0) (b := 1)
    (hθ.continuousOn.mono (by rw [uIcc_of_le zero_le_one]; exact subset_rfl))
  rw [uIcc_of_le zero_le_one] at hivt
  rcases h2 with h2 | h2
  · obtain ⟨u, hu, e⟩ := hivt h2
    have := hcos u hu
    rw [e, cos_add_pi] at this
    linarith
  · obtain ⟨u, hu, e⟩ := hivt h2
    have := hcos u hu
    rw [e, cos_sub_pi] at this
    linarith

/-- A parameter near an end of the arc is outside the window of double length. -/
lemma IsChartWindow.far_of_near_end (hW : IsChartWindow G e₀ t₀ h δ φ) {t : ℝ}
    {b : Fin 2} (htb : |t - ((b : ℕ) : ℝ)| < h) :
    1 ≤ |windowCoord t₀ (2 * h) t| := by
  have hp := hW.pos
  by_contra hlt
  push Not at hlt
  rw [windowCoord, abs_div, abs_of_pos (by positivity : 0 < 2 * h), div_lt_one (by positivity),
    abs_lt] at hlt
  rw [abs_lt] at htb
  have hl := hW.lt_left
  have hr := hW.lt_right
  fin_cases b <;> simp at htb
  · have h1 : (round (t - t₀) : ℝ) < 0 := by linarith
    have h2 : (-1 : ℝ) < round (t - t₀) := by linarith
    have h1' : round (t - t₀) < 0 := by exact_mod_cast h1
    have h2' : -1 < round (t - t₀) := by exact_mod_cast h2
    omega
  · have h1 : (round (t - t₀) : ℝ) < 1 := by linarith
    have h2 : (0 : ℝ) < round (t - t₀) := by linarith
    have h1' : round (t - t₀) < 1 := by exact_mod_cast h1
    have h2' : 0 < round (t - t₀) := by exact_mod_cast h2
    omega

/-- A window stays one when only the framings are replaced. -/
lemma IsChartWindow.replace_framing (hW : IsChartWindow G e₀ t₀ h δ φ) {p f : G.Strand → ℝ → Space}
    (hr : IsReplacement G p f) (hp : ∀ e t, p e t = G.curve e t) :
    IsChartWindow (replace G p f hr) e₀ t₀ h δ φ where
  pos := hW.pos
  lt_left := hW.lt_left
  lt_right := hW.lt_right
  smooth := hW.smooth
  injOn := hW.injOn
  injective_fderiv := hW.injective_fderiv
  map_axis σ hσ := by
    rw [(replace_apply hr e₀ _).1, hp]
    exact hW.map_axis σ hσ
  fderiv_up := hW.fderiv_up
  fderiv_left σ hσ := by
    rw [(replace_apply hr e₀ _).2.2, show p e₀ = G.curve e₀ from funext (hp e₀),
      ← speed_eq_derivWithin]
    exact hW.fderiv_left σ hσ
  mem := hW.mem
  only q hq e t ht he := by
    rcases e with i | i
    · exact hW.only q hq (Sum.inl i) t ht ((hp _ _).symm.trans he)
    · exact hW.only q hq (Sum.inr i) t ht ((hp _ _).symm.trans he)

/-- An angle with `k` turns gains `k` turns at every shift. -/
lemma angle_add_shift {θ : ℝ → ℝ}
    (hinc : ∀ t ∈ G.domain e₀, t + 1 ∈ G.domain e₀ → θ (t + 1) = θ t + k * (2 * π))
    {n : ℤ} (hn : n ∈ shiftSet G e₀) (t : ℝ) : θ (t + n) = θ t + n * (k * (2 * π)) := by
  rcases e₀ with i | i
  · have hp : Periodic (fun u => θ u - k * (2 * π) * u) 1 := fun u => by
      have := hinc u trivial trivial
      show θ (u + 1) - k * (2 * π) * (u + 1) = θ u - k * (2 * π) * u
      rw [this]; ring
    have := (hp.int_mul n) t
    simp only [mul_one] at this
    linarith
  · obtain rfl : n = 0 := hn
    simp

/-- The framing can be deformed so that in a window it makes one full turn. -/
theorem exists_reframing_turn (hreg : IsRegularProjection G)
    (hW : IsChartWindow G e₀ t₀ h δ φ) (hk : HasTwist G e₀ k) (τ : Bool) :
    ∃ (w : G.Strand → ℝ → Space) (θ' : ℝ → ℝ), IsReframing G w ∧
      (∀ e, e ≠ e₀ → ∀ t ∈ G.domain e, w e t = framing G e t) ∧
      ContDiffOn ℝ ∞ θ' (G.domain e₀) ∧
      (∀ t ∈ G.domain e₀, normalCoord (speed G e₀ t) (w e₀ t) =
        ‖normalCoord (speed G e₀ t) (w e₀ t)‖ * Complex.exp (θ' t * Complex.I)) ∧
      (∀ t ∈ G.domain e₀, t + 1 ∈ G.domain e₀ → θ' (t + 1) = θ' t + k * (2 * π)) ∧
      ∀ σ, |σ| ≤ 1 → θ' (t₀ + h * σ) = -(turnSign τ * oneTurn σ) ∧
        w e₀ (t₀ + h * σ) = fieldVec (speed G e₀ (t₀ + h * σ)) 0
          ((h ^ 2 : ℝ) * Complex.exp ((-(turnSign τ * oneTurn σ) : ℝ) * Complex.I)) := by
  classical
  obtain ⟨θ, ⟨hθ, hexp⟩, hinc⟩ := hk
  have hp := hW.pos
  have h2p : 0 < 2 * h := by linarith
  have h2l : 2 * h < 1 / 2 := by linarith [hW.lt_left, hW.lt_right]
  let g₁ : ℝ → ℝ := fun x => smoothTransition (4 / 3 * (1 - x ^ 2))
  have hg₁0 : ∀ x, 1 ≤ |x| → g₁ x = 0 := fun x hx => smoothTransition.zero_of_nonpos (by
    nlinarith [sq_abs x, abs_nonneg x])
  have hg₁1 : ∀ x, |x| ≤ 1 / 2 → g₁ x = 1 := fun x hx => smoothTransition.one_of_one_le (by
    nlinarith [sq_abs x, abs_nonneg x])
  have hg₁s : ContDiff ℝ ∞ g₁ := smoothTransition.contDiff.comp (by fun_prop)
  let g : ℝ → ℝ := fun x => g₁ x * -θ (t₀ + 2 * h * x) -
    turnSign τ * (oneTurn (2 * x) - 2 * π * smoothTransition (4 * x - 3))
  have hgs : ContDiff ℝ ∞ g := by
    have h2 : ContDiff ℝ ∞ fun x : ℝ =>
        turnSign τ * (oneTurn (2 * x) - 2 * π * smoothTransition (4 * x - 3)) :=
      contDiff_const.mul ((LineKink.contDiff_oneTurn.comp (by fun_prop)).sub
        (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))))
    refine ContDiff.sub ?_ h2
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases lt_or_ge |x| (5 / 4) with hx | hx
    · have hm : t₀ + 2 * h * x ∈ Ioo (0 : ℝ) 1 := by
        have := abs_lt.1 hx
        constructor <;> nlinarith [hW.lt_left, hW.lt_right]
      exact hg₁s.contDiffAt.mul ((hθ.contDiffAt (Filter.mem_of_superset
        (isOpen_Ioo.mem_nhds hm) (Ioo_subset_domain G e₀))).comp x (by fun_prop)).neg
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.tendsto x).eventually
        (eventually_gt_nhds (show (1 : ℝ) < |x| by linarith))] with u hu
      show g₁ u * _ = 0
      rw [hg₁0 u hu.le, zero_mul]
  have hg0 : ∀ x, 1 ≤ |x| → g x = 0 := by
    intro x hx
    simp only [g, hg₁0 x hx, zero_mul, zero_sub, neg_eq_zero]
    rcases le_abs.1 hx with hx | hx
    · rw [LineKink.oneTurn_of_ge (by linarith), smoothTransition.one_of_one_le (by linarith)]
      ring
    · rw [LineKink.oneTurn_of_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
      ring
  obtain ⟨hχs, hχp⟩ := contDiff_comp_windowCoord (t₀ := t₀) hg₁s hg₁0 h2p h2l
  obtain ⟨hDs, hDp⟩ := contDiff_comp_windowCoord (t₀ := t₀) hgs hg0 h2p h2l
  let χ : ℝ → ℝ := fun t => g₁ (windowCoord t₀ (2 * h) t)
  let θ' : ℝ → ℝ := fun t => θ t + g (windowCoord t₀ (2 * h) t)
  let R : ℝ → ℝ := fun t => (1 - χ t) * ‖frameCoord G e₀ t‖ + χ t * h ^ 2
  let c : ℝ → ℝ := fun t => (1 - χ t) * alongCoord (speed G e₀ t) (framing G e₀ t)
  let w₀ : ℝ → Space := fun t =>
    fieldVec (speed G e₀ t) (c t) ((R t : ℂ) * Complex.exp ((θ' t : ℂ) * Complex.I))
  obtain ⟨hsc, hsz, hne⟩ := frameCoord_smooth hreg e₀
  have hθ's : ContDiffOn ℝ ∞ θ' (G.domain e₀) := hθ.add hDs.contDiffOn
  have hR : ∀ t ∈ G.domain e₀, 0 < R t := by
    intro t ht
    have h1 : 0 < ‖frameCoord G e₀ t‖ := norm_pos_iff.2 (hne t ht)
    rcases (smoothTransition.nonneg _ : 0 ≤ χ t).eq_or_lt with e | e
    · have eχ : χ t = 0 := e.symm
      simp only [R, eχ]
      simpa using h1
    · have := mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _ : χ t ≤ 1)) h1.le
      have := mul_pos e (by positivity : 0 < h ^ 2)
      simp only [R]
      linarith
  have hinc' : ∀ t ∈ G.domain e₀, t + 1 ∈ G.domain e₀ → θ' (t + 1) = θ' t + k * (2 * π) := by
    intro t ht ht'
    simp only [θ', hinc t ht ht', show g (windowCoord t₀ (2 * h) (t + 1)) =
      g (windowCoord t₀ (2 * h) t) from hDp t]
    ring
  have hz : ∀ t ∈ G.domain e₀, normalCoord (speed G e₀ t) (w₀ t) =
      (R t : ℂ) * Complex.exp ((θ' t : ℂ) * Complex.I) := fun t ht =>
    (coord_fieldVec (hreg e₀ t ht) _ _).2
  have hfar : ∀ t ∈ G.domain e₀, 1 ≤ |windowCoord t₀ (2 * h) t| →
      θ' t = θ t ∧ w₀ t = framing G e₀ t := by
    intro t ht hx
    have h1 : θ' t = θ t := by simp [θ', hg0 _ hx]
    refine ⟨h1, ?_⟩
    simp only [w₀, c, R, χ, hg₁0 _ hx, h1, sub_zero, one_mul, zero_mul, add_zero]
    rw [← hexp t ht]
    exact fieldVec_coord (hreg e₀ t ht) _
  have hnorm : ∀ t ∈ G.domain e₀, normalCoord (speed G e₀ t) (w₀ t) =
      ‖normalCoord (speed G e₀ t) (w₀ t)‖ * Complex.exp (θ' t * Complex.I) := by
    intro t ht
    rw [hz t ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR t ht),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨update (framing G) e₀ w₀, θ', ?_, fun e he t _ => by rw [update_of_ne he], hθ's,
    fun t ht => by rw [update_self]; exact hnorm t ht, hinc', fun σ hσ => ?_⟩
  · refine ⟨fun e => ?_, fun i t => ?_, fun e => ?_, ⟨h, hp, fun i b _ t ht htb => ?_⟩,
      fun i b _ => ?_⟩
    · rcases eq_or_ne e e₀ with rfl | he
      · rw [update_self]
        have hc : ContDiffOn ℝ ∞ c (G.domain e) :=
          (contDiffOn_const.sub hχs.contDiffOn).mul hsc
        have hR' : ContDiffOn ℝ ∞ R (G.domain e) :=
          ((contDiffOn_const.sub hχs.contDiffOn).mul (hsz.norm ℝ hne)).add
            (hχs.contDiffOn.mul contDiffOn_const)
        exact contDiffOn_fieldVec (contDiffOn_speed G e) hc
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn hR').mul
            ((Complex.ofRealCLM.contDiff.comp_contDiffOn hθ's).mul contDiffOn_const).cexp)
      · rw [update_of_ne he]
        exact contDiffOn_framing G e
    · rcases eq_or_ne (Sum.inl i) e₀ with he | he
      · subst he
        rw [update_self]
        have e1 : Complex.exp (((θ' (t + 1) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((θ' t : ℝ) : ℂ) * Complex.I) :=
          Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by
            rw [hinc' t trivial trivial]; push_cast; ring⟩
        show fieldVec _ _ _ = fieldVec _ _ _
        simp only [c, R, χ, frameCoord, periodic_speed G i t, periodic_framing G i t, e1,
          show g₁ (windowCoord t₀ (2 * h) (t + 1)) = g₁ (windowCoord t₀ (2 * h) t) from hχp t]
      · rw [update_of_ne he]
        exact periodic_framing G i t
    · rcases eq_or_ne e e₀ with rfl | he
      · rw [update_self]
        refine ⟨θ, θ', ⟨hθ, hexp⟩, hθ's, fun t ht => ⟨?_, hnorm t ht⟩, fun t ht ht' => ?_,
          fun i hi => ?_⟩
        · rw [hz t ht]
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hR t ht).ne') (Complex.exp_ne_zero _)
        · rw [hinc' t ht ht', hinc t ht ht']; ring
        · subst hi
          exact (hfar 0 (left_mem_Icc.2 zero_le_one)
            (hW.far_of_near_end (b := 0) (by simpa using hp))).1
      · rw [update_of_ne he]
        obtain ⟨η, hη, hηe⟩ := exists_contDiffOn_angle e (frameCoord_smooth hreg e).2.1
          (frameCoord_smooth hreg e).2.2
        exact ⟨η, η, ⟨hη, hηe⟩, hη,
          fun t ht => ⟨(frameCoord_smooth hreg e).2.2 t ht, hηe t ht⟩, fun _ _ _ => rfl,
          fun _ _ => rfl⟩
    · rcases eq_or_ne (Sum.inr i) e₀ with he | he
      · subst he
        rw [update_self]
        exact (hfar t ht (hW.far_of_near_end htb)).2
      · rw [update_of_ne he]
    · rcases eq_or_ne (Sum.inr i) e₀ with he | he
      · subst he
        rw [update_self]
        exact (hfar _ (end_mem_Icc b)
          (hW.far_of_near_end (b := b) (by simpa using hp))).2
      · rw [update_of_ne he]
  · have hσ' := abs_le.1 hσ
    have hx : windowCoord t₀ (2 * h) (t₀ + h * σ) = σ / 2 := by
      rw [windowCoord_of_near (k := 0) h2l]
      · push_cast; field_simp [hp.ne']; ring
      · push_cast
        rw [show t₀ + h * σ - t₀ - 0 = h * σ by ring, abs_mul, abs_of_pos hp]
        nlinarith
    have hx' : |σ / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_two]; linarith
    have hθval : θ' (t₀ + h * σ) = -(turnSign τ * oneTurn σ) := by
      simp only [θ', g, hx, hg₁1 _ hx', one_mul]
      rw [show 2 * (σ / 2) = σ by ring, show t₀ + 2 * h * (σ / 2) = t₀ + h * σ by ring,
        smoothTransition.zero_of_nonpos (by linarith)]
      ring
    refine ⟨hθval, ?_⟩
    rw [update_self]
    simp only [w₀, c, R, χ, hx, hg₁1 _ hx', hθval, sub_self, zero_mul, zero_add, one_mul]

/-- The framing of the turned axis in a window. -/
lemma IsChartWindow.windowFrame_turned (hW : IsChartWindow G e₀ t₀ h δ φ)
    {β : ℝ × ℝ → Space × Space} {θ : ℝ → ℝ}
    (hβ : ∀ σ, β (0, σ) = (axis σ, twistFrame (θ σ))) {σ : ℝ} (hσ : |σ| ≤ 1) :
    windowFrame φ β (0, σ) = fieldVec (speed G e₀ (t₀ + h * σ)) 0
      ((h ^ 2 : ℝ) * Complex.exp ((-θ σ : ℝ) * Complex.I)) := by
  have hvel : familyVel β (0, σ) = EuclideanSpace.single 1 1 := by
    have : (fun u => (β ((0 : ℝ), u)).1) =
        fun x : ℝ => x • (EuclideanSpace.single 1 1 : Space) := by
      funext x
      rw [hβ]
      ext i; fin_cases i <;> simp [axis]
    show deriv (fun u => (β ((0 : ℝ), u)).1) σ = _
    rw [this]
    simpa using ((hasDerivAt_id' σ).smul_const (EuclideanSpace.single 1 1 : Space)).deriv
  have htw : twistFrame (θ σ) =
      sin (θ σ) • (EuclideanSpace.single 0 1 : Space) + cos (θ σ) • vertical := by
    ext i; fin_cases i <;> simp [twistFrame, vertical]
  have hσ2 : |σ| < 2 := by linarith
  rw [windowFrame, hvel, hβ σ, htw, map_add, map_smul, map_smul, hW.fderiv_left σ hσ2,
    hW.fderiv_up _ (by simpa [axis] using hσ2), hW.fderiv_along hσ2]
  ext i
  fin_cases i <;>
    simp [crossVec, fieldVec, vertical, planeSq, Complex.exp_re, Complex.exp_im, pow_two] <;>
      ring

/-- One turn against the framing of a drawing is exchanged for a kink. -/
theorem exists_less_twist (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hplane : HasPlanarEnds G) (hreg : IsRegularProjection G) (kf : G.Strand → ℤ)
    (hk : ∀ e, HasTwist G e (kf e)) (hne : kf e₀ ≠ 0) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ) (kf' : G'.Strand → ℤ), RelIsotopic G G' ∧ IsBoxed G' δ' ∧
      HasFlatCoupons G' ∧ HasPlanarEnds G' ∧ IsRegularProjection G' ∧
      (HasSeparatedCentres G → HasSeparatedCentres G') ∧
      (∀ e, HasTwist G' e (kf' e)) ∧ ∑ e, (kf' e).natAbs < ∑ e, (kf e).natAbs := by
  classical
  obtain ⟨t₀, ht₀, hmem, hhigh⟩ := exists_middle_param hG hreg (hk e₀) hne
  obtain ⟨h, φ, hW⟩ := exists_isChartWindow hreg ht₀ hmem hhigh
  obtain ⟨τ, hτ⟩ : ∃ τ : Bool, (kf e₀ + cond τ 1 (-1)).natAbs < (kf e₀).natAbs := by
    rcases Int.lt_or_gt_of_ne hne with hk | hk
    · exact ⟨true, by simp; omega⟩
    · exact ⟨false, by simp; omega⟩
  obtain ⟨w, θ', hw, hsame, hθ's, hθ'rep, hinc, hwin⟩ :=
    exists_reframing_turn hreg hW (hk e₀) τ
  obtain ⟨W, hF, hW1⟩ := hw.exists_family hG hreg
  obtain ⟨δ₁, -, hbox₁⟩ := hF.exists_isBoxed hG 1
  set G₁ := replace G _ _ (hF.replacement 1) with hG₁
  have hW₁ : IsChartWindow G₁ e₀ t₀ h δ φ :=
    hW.replace_framing (hF.replacement 1) fun _ _ => rfl
  have hcurve : ∀ (e : G.Strand) (t : ℝ), G₁.curve e t = G.curve e t := fun e t =>
    (replace_apply (hF.replacement 1) e t).1
  have hframe₁ : ∀ (e : G.Strand), ∀ t ∈ G.domain e, framing G₁ e t = w e t := fun e t ht =>
    (replace_apply (hF.replacement 1) e t).2.1.trans (hW1 e t ht)
  have hspeed : ∀ (e : G.Strand) (t : ℝ), speed G₁ e t = speed G e t := fun e t =>
    (replace_apply (hF.replacement 1) e t).2.2.trans (speed_eq_derivWithin G e t).symm
  have hdom : ∀ e : G.Strand, G₁.domain e = G.domain e := by
    rintro (i | i) <;> rfl
  obtain ⟨β, hβ, hβ0, hβ1⟩ := LineKink.exists_turn_family τ
  have hframe : ∀ σ, |σ| ≤ 1 → framing G₁ e₀ (t₀ + h * σ) = windowFrame φ β (0, σ) := by
    intro σ hσ
    rw [hframe₁ e₀ _ (Ioo_subset_domain G e₀ (hW.param_mem (by linarith))), (hwin σ hσ).2,
      hW.windowFrame_turned (θ := fun x => turnSign τ * oneTurn x) hβ0 hσ]
  have hS := hW₁.isReplacementFamily_splice hβ hframe hbox₁ fun σ => by rw [hβ0]
  obtain ⟨δ₂, -, hbox₂⟩ := hS.exists_isBoxed hbox₁ 1
  set G₂ := replace G₁ _ _ (hS.replacement 1)
  let c : ℤ := cond τ 1 (-1)
  have hc : (c : ℝ) = turnSign τ := by cases τ <;> simp [c, turnSign]
  -- the velocity and the framing of the new strands
  have hout : ∀ (e : G.Strand), ∀ t ∈ G.domain e, ¬(e = e₀ ∧ |windowCoord t₀ h t| < 1) →
      speed G₂ e t = speed G e t ∧ framing G₂ e t = w e t := by
    intro e t ht hn
    obtain ⟨-, hf, hs⟩ := replace_apply (hS.replacement 1) e t
    refine ⟨?_, ?_⟩
    · refine hs.trans (?_ : _ = speed G e t)
      exact (hW₁.derivWithin_spliceCurve_of_notMem hβ (e := e) (by rwa [hdom]) hn 1).trans
        (hspeed e t)
    · exact hf.trans ((if_neg hn).trans (hframe₁ e t ht))
  have hin : ∀ t ∈ G.domain e₀, |windowCoord t₀ h t| < 1 → ∃ x : Space,
      (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ speed G₂ e₀ t = x ∧
        framing G₂ e₀ t = fieldVec x 0 ((h ^ 2 : ℝ) : ℂ) := by
    intro t ht hlt
    obtain ⟨-, hf, hs⟩ := replace_apply (hS.replacement 1) e₀ t
    set σ := windowCoord t₀ h t
    set p := (β (1, σ)).1
    set d := fderiv ℝ φ p (familyVel β (1, σ))
    have hbox := IsChartWindow.family_mem hβ 1 hlt.le
    have hup : fderiv ℝ φ p (β (1, σ)).2 = h • vertical := by
      rw [hβ1]
      exact hW.fderiv_up p (lt_of_le_of_lt (hbox 1) one_lt_two)
    have hd : speed G₂ e₀ t = h⁻¹ • d :=
      hs.trans (hW₁.derivWithin_spliceCurve_of_mem hβ (by rwa [hdom]) hlt 1)
    refine ⟨h⁻¹ • d, ?_, hd, ?_⟩
    · by_contra! hn
      simp [hW.pos.ne'] at hn
      have hli := hβ.independent 1 σ
      rw [LinearIndependent.pair_iff] at hli
      have e : fderiv ℝ φ p (h • familyVel β (1, σ) - d 2 • (β (1, σ)).2) = 0 := by
        rw [map_sub, map_smul, map_smul, hup]
        show h • d - d 2 • h • vertical = 0
        ext i
        fin_cases i <;> simp [vertical, hn.1, hn.2]
        ring
      have e' := (hW.injective_fderiv p hbox) (e.trans (map_zero _).symm)
      exact hW.pos.ne' (hli h (-(d 2)) (by
        rw [neg_smul, ← sub_eq_add_neg]; exact e')).1
    · refine hf.trans ?_
      refine (if_pos ⟨rfl, hlt⟩).trans ?_
      show crossVec (fderiv ℝ φ p (β (1, σ)).2) d = _
      rw [hup]
      ext i
      fin_cases i <;> simp [crossVec, fieldVec, vertical, planeSq, pow_two] <;>
        field_simp [hW.pos.ne']
  have htwist : HasTwist G₂ e₀ (kf e₀ + c) := by
    refine ⟨fun t => θ' t + c * turnStair t₀ h t, ⟨?_, fun t ht => ?_⟩, fun t ht ht' => ?_⟩
    · exact (hdom e₀ ▸ hθ's).add
        (contDiffOn_const.mul (contDiff_turnStair hW.pos hW.lt_half).contDiffOn)
    · replace ht : t ∈ G.domain e₀ := by rcases e₀ with i | i <;> exact ht
      by_cases hlt : |windowCoord t₀ h t| < 1
      · obtain ⟨x, hx, hs, hf⟩ := hin t ht hlt
        obtain ⟨n, hn, hn'⟩ := hW.exists_shift ht hlt.le
        have hrnd : round (t - t₀) = n := by
          refine round_eq_of_abs_lt ?_
          have := hW.lt_half
          rw [show t - t₀ - (n : ℝ) = h * windowCoord t₀ h t by linarith, abs_mul,
            abs_of_pos hW.pos]
          nlinarith [hW.pos]
        have hang : θ' t + c * turnStair t₀ h t =
            ((n * kf e₀ + c * n : ℤ) : ℝ) * (2 * π) := by
          have := angle_add_shift (θ := θ') hinc hn (t₀ + h * windowCoord t₀ h t)
          rw [← hn'] at this
          rw [this, (hwin _ hlt.le).1, turnStair, hrnd, ← hc]
          push_cast
          ring
        simp only [frameCoord, hs, hf, (coord_fieldVec hx _ _).2, hang, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (pow_pos hW.pos 2)]
        rw [show ((((n * kf e₀ + c * n : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I =
          ((n * kf e₀ + c * n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · obtain ⟨hs, hf⟩ := hout e₀ t ht fun h' => hlt h'.2
        simp only [frameCoord, hs, hf]
        refine (hθ'rep t ht).trans ?_
        congr 1
        obtain ⟨n, hn⟩ := exists_int_turnStair (t₀ := t₀) (h := h) (t := t)
          (by linarith [not_lt.1 hlt])
        exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-(c * n), by
          rw [hn]; push_cast; ring⟩
    · show θ' (t + 1) + c * turnStair t₀ h (t + 1) = θ' t + c * turnStair t₀ h t + _
      rw [hinc t (by rcases e₀ with i | i <;> exact ht) (by rcases e₀ with i | i <;> exact ht'),
        turnStair_add_one]
      push_cast
      ring
  have hothers : ∀ e : G.Strand, e ≠ e₀ → HasTwist G₂ e (kf e) := by
    intro e he
    obtain ⟨θ, ⟨hθ, hexp⟩, hinc⟩ := hk e
    have hdom₂ : G₂.domain e = G.domain e := by rcases e with i | i <;> rfl
    refine ⟨θ, ⟨hdom₂ ▸ hθ, fun t ht => ?_⟩, fun t ht ht' => ?_⟩
    · replace ht : t ∈ G.domain e := by rcases e with i | i <;> exact ht
      obtain ⟨hs, hf⟩ := hout e t ht fun h' => he h'.1
      simp only [frameCoord, hs, hf, hsame e he t ht]
      exact hexp t ht
    · exact hinc t (by rcases e with i | i <;> exact ht) (by rcases e with i | i <;> exact ht')
  refine ⟨G₂, δ₂, (update kf e₀ (kf e₀ + c) : G.Strand → ℤ), (hF.relIsotopic hG).trans
    (hS.relIsotopic hbox₁), hbox₂, hflat, ?_, ?_, id, ?_, ?_⟩
  · intro i b hb
    obtain ⟨η, hη, hconst⟩ := hplane i b hb
    refine ⟨min η h, lt_min hη hW.pos, fun t ht htb => ?_⟩
    have key : ∀ u ∈ Icc (0 : ℝ) 1, |u - ((b : ℕ) : ℝ)| < h →
        G₂.curve (Sum.inr i) u = G.curve (Sum.inr i) u := by
      intro u hu hub
      obtain ⟨hcv, -, -⟩ := replace_apply (hS.replacement 1) (Sum.inr i : G.Strand) u
      refine hcv.trans ?_
      refine (hW₁.spliceCurve_of_far hβ (e := (Sum.inr i : G.Strand)) hu (fun _ => ?_) 1).trans
        (hcurve _ u)
      have h1 := hW.far_of_near_end hub
      have hp := hW.pos
      have hl := hW.lt_half
      rw [windowCoord, abs_div, abs_of_pos (by positivity : 0 < 2 * h),
        one_le_div (by positivity)] at h1
      rw [windowCoord, abs_div, abs_of_pos hp, lt_div_iff₀ hp]
      linarith
    show (G₂.curve (Sum.inr i) t) 2 = (G₂.curve (Sum.inr i) _) 2
    rw [key t ht (htb.trans_le (min_le_right _ _)), key _ (end_mem_Icc b) (by simpa using hW.pos)]
    exact hconst t ht (htb.trans_le (min_le_left _ _))
  · have key : ∀ e : G.Strand, ∀ t ∈ G.domain e, speed G₂ e t 0 ≠ 0 ∨ speed G₂ e t 1 ≠ 0 := by
      intro e t ht
      by_cases hn : e = e₀ ∧ |windowCoord t₀ h t| < 1
      · obtain ⟨rfl, hlt⟩ := hn
        obtain ⟨x, hx, hs, -⟩ := hin t ht hlt
        rw [hs]; exact hx
      · rw [(hout e t ht hn).1]; exact hreg e t ht
    intro e t ht
    rcases e with i | i <;> exact key _ t ht
  · have key : ∀ e : G.Strand, HasTwist G₂ e (update kf e₀ (kf e₀ + c) e) := by
      intro e
      rcases eq_or_ne e e₀ with rfl | he
      · rwa [update_self]
      · rw [update_of_ne he]
        exact hothers e he
    exact key
  · show ∑ e : G.Strand, (update kf e₀ (kf e₀ + c) e).natAbs < ∑ e, (kf e).natAbs
    refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e₀, Finset.mem_univ _, ?_⟩
    · rcases eq_or_ne e e₀ with rfl | he
      · rw [update_self]; exact hτ.le
      · rw [update_of_ne he]
    · rw [update_self]; exact hτ

/-- A boxed tangle with flat coupons and immersed projection is isotopic, relative to its free
ends, to one that is framed as in a drawing. -/
theorem exists_isLeftFramed (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hplane : HasPlanarEnds G) (hreg : IsRegularProjection G) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ), RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧
      HasPlanarEnds G' ∧ (HasSeparatedCentres G → HasSeparatedCentres G') ∧
      IsLeftFramed G' := by
  choose kf hk using exists_hasTwist hG hflat hreg
  induction hN : ∑ e, (kf e).natAbs using Nat.strong_induction_on generalizing G δ with
  | _ N ih =>
    subst hN
    by_cases h0 : ∀ e, kf e = 0
    · obtain ⟨G', δ', hrel, hbox, hfl, hpl, hsep, hleft⟩ :=
        exists_isLeftFramed_of_twist_zero hG hflat hreg fun e => h0 e ▸ hk e
      exact ⟨G', δ', hrel, hbox, hfl, hpl hplane, hsep, hleft⟩
    · push Not at h0
      obtain ⟨e₀, he₀⟩ := h0
      obtain ⟨G₁, δ₁, kf₁, hrel, hbox, hfl, hpl, hr, hsep, hk₁, hlt⟩ :=
        exists_less_twist hG hflat hplane hreg kf hk he₀
      obtain ⟨G', δ', hrel', hbox', hfl', hpl', hsep', hleft⟩ :=
        ih _ hlt hbox hfl hpl hr kf₁ hk₁ rfl
      exact ⟨G', δ', hrel.trans hrel', hbox', hfl', hpl', fun h => hsep' (hsep h), hleft⟩

end Canon.Skein.RibbonTangle
