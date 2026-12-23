import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The annulus between a circle and a Jordan curve

A Jordan curve outside the closed unit disc either bounds a disc outside it or bounds, together
with the unit circle, an embedded annulus. For the second case the closed disc that the curve
bounds is mapped conformally onto the unit disc, fixing the origin; by the reflection inequality
`‖φ z‖ ≤ ‖φ (ρ² / conj z)‖` for `‖z‖ ≤ ρ` the image of the closed unit disc is star-shaped, so
rays from the origin fill up the annulus.
-/

noncomputable section

open Complex Set Filter Metric Bornology Function
open scoped Topology Real ComplexConjugate

namespace Canon

variable {φ : ℂ → ℂ} {Ω : Set ℂ} {ρ : ℝ} {w z : ℂ}

lemma one_sub_conj_mul_ne_zero_of_norm_le (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj w * z ≠ 0 := fun h ↦ by
  have := congrArg (‖·‖) (sub_eq_zero.1 h)
  simp only [norm_one, norm_mul, norm_conj] at this
  nlinarith [norm_nonneg w, norm_nonneg z]

lemma continuousOn_discShift (hw : ‖w‖ < 1) : ContinuousOn (discShift w) (closedBall 0 1) :=
  (continuousOn_id.sub continuousOn_const).div (by fun_prop)
    fun _ hx ↦ one_sub_conj_mul_ne_zero_of_norm_le hw (mem_closedBall_zero_iff.1 hx)

lemma norm_discShift_eq_one (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) : ‖discShift w z‖ = 1 := by
  have h0 := one_sub_conj_mul_ne_zero_of_norm_le hw hz.le
  have hnum : 1 - conj w * z = z * conj (z - w) := by
    have : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
    rw [map_sub, mul_sub, this]
    ring
  have hne : z - w ≠ 0 := fun h ↦ by rw [sub_eq_zero.1 h] at hz; linarith
  rw [discShift, norm_div, hnum, norm_mul, norm_conj, hz, one_mul,
    div_self (norm_ne_zero_iff.2 hne)]

lemma discShift_neg_discShift (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    discShift (-w) (discShift w z) = z := by
  have h0 := one_sub_conj_mul_ne_zero_of_norm_le hw hz
  have h1 : 1 - conj w * w ≠ 0 := one_sub_conj_mul_ne_zero_of_norm_le hw hw.le
  have h2 : discShift w z * (1 - conj w * z) = z - w := div_mul_cancel₀ _ h0
  have h3 : 1 - conj (-w) * discShift w z ≠ 0 := fun h ↦ h1 (by
    rw [map_neg] at h
    linear_combination (1 - conj w * z) * h - conj w * h2)
  rw [discShift, div_eq_iff h3, map_neg]
  refine mul_left_cancel₀ h0 ?_
  linear_combination (1 - z * conj w) * h2

/-- **Reflection inequality**: a map of a domain into the disc that has modulus one on the
frontier and vanishes only at the origin is smaller inside a circle around the origin than at
the mirror points outside, when the closed disc of this circle lies in the domain. -/
theorem norm_apply_le_norm_apply_reflection (hb : IsBounded Ω) (hΩ : IsOpen Ω)
    (hc : ContinuousOn φ (closure Ω)) (hd : DifferentiableOn ℂ φ Ω)
    (hle : ∀ x ∈ closure Ω, ‖φ x‖ ≤ 1) (hfr : ∀ x ∈ frontier Ω, ‖φ x‖ = 1)
    (hz0 : ∀ x ∈ closure Ω, φ x = 0 → x = 0) (hρ : 0 < ρ) (hball : closedBall 0 ρ ⊆ Ω)
    (hzρ : ‖z‖ ≤ ρ) (hz : z ≠ 0) (hzΩ : (ρ : ℂ) ^ 2 / conj z ∈ Ω) :
    ‖φ z‖ ≤ ‖φ ((ρ : ℂ) ^ 2 / conj z)‖ := by
  obtain ⟨R, hR⟩ : ∃ R, closure Ω ⊆ ball (0 : ℂ) R := hb.closure.subset_ball 0
  set σ : ℂ → ℂ := fun x ↦ (ρ : ℂ) ^ 2 / conj x with hσ
  have hσn : ∀ x, ‖σ x‖ = ρ ^ 2 / ‖x‖ := fun x ↦ by simp [hσ, abs_of_pos hρ]
  have hρR : ρ < R := by
    have := hR (subset_closure (hball (mem_closedBall_zero_iff.2
      (show ‖(ρ : ℂ)‖ ≤ ρ by simp [abs_of_pos hρ]))))
    simpa [abs_of_pos hρ] using this
  have hR0 : 0 < R := hρ.trans hρR
  set V : Set ℂ := (ball 0 ρ \ closedBall 0 (ρ ^ 2 / R)) ∩ σ ⁻¹' Ω with hV
  set S : Set ℂ := closedBall 0 ρ \ ball 0 (ρ ^ 2 / R) with hS
  have hSne : ∀ x ∈ S, x ≠ 0 := fun x hx h ↦ hx.2 (h ▸ mem_ball_self (by positivity))
  have hσc : ContinuousOn σ S :=
    continuousOn_const.div continuous_conj.continuousOn fun x hx ↦ by simpa using hSne x hx
  have hScl : IsClosed S := isClosed_closedBall.sdiff isOpen_ball
  have hVS : V ⊆ S := fun x hx ↦ ⟨ball_subset_closedBall hx.1.1,
    fun h ↦ hx.1.2 (ball_subset_closedBall h)⟩
  have hVo : IsOpen V := by
    refine ContinuousOn.isOpen_inter_preimage (hσc.mono ?_)
      (isOpen_ball.sdiff isClosed_closedBall) hΩ
    exact fun x hx ↦ ⟨ball_subset_closedBall hx.1, fun h ↦ hx.2 (ball_subset_closedBall h)⟩
  have hclS : closure V ⊆ S := hScl.closure_subset_iff.2 hVS
  have hclσ : MapsTo σ (closure V) (closure Ω) :=
    (show MapsTo σ V Ω from fun x hx ↦ hx.2).closure_of_continuousOn (hσc.mono hclS)
  have hclΩ : closure V ⊆ Ω := hclS.trans (sdiff_subset.trans hball)
  have hqne : ∀ x ∈ closure V, conj (φ (σ x)) ≠ 0 := fun x hx h ↦ by
    have := hz0 _ (hclσ hx) (by simpa using h)
    have hn := hσn x
    rw [this, norm_zero] at hn
    exact (div_pos (pow_pos hρ 2) (norm_pos_iff.2 (hSne x (hclS hx)))).ne hn
  set h : ℂ → ℂ := fun x ↦ φ x / conj (φ (σ x)) with hh
  have hcont : ContinuousOn h (closure V) :=
    (hd.continuousOn.mono hclΩ).div
      (continuous_conj.comp_continuousOn (hc.comp (hσc.mono hclS) hclσ)) hqne
  have hdiff : DifferentiableOn ℂ h V := fun x hx ↦ by
    have h1 : DifferentiableAt ℂ φ x :=
      hd.differentiableAt (hΩ.mem_nhds (hclΩ (subset_closure hx)))
    have hx0 := hSne x (hVS hx)
    have h2 : DifferentiableAt ℂ (fun y ↦ conj (φ (conj y))) ((ρ : ℂ) ^ 2 / x) := by
      have hφ : DifferentiableAt ℂ φ (σ x) := hd.differentiableAt (hΩ.mem_nhds hx.2)
      have := hφ.conj_conj
      rwa [show conj (σ x) = (ρ : ℂ) ^ 2 / x by simp [hσ]] at this
    have h3 : DifferentiableAt ℂ (fun y ↦ conj (φ (σ y))) x := by
      have := h2.comp x ((differentiableAt_const ((ρ : ℂ) ^ 2)).div differentiableAt_id hx0)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp [hσ, map_div₀]
    exact (h1.div h3 (hqne x (subset_closure hx))).differentiableWithinAt
  have hbound : ∀ x ∈ frontier V, ‖h x‖ ≤ 1 := fun x hx ↦ by
    rw [hVo.frontier_eq] at hx
    have hxS := hclS hx.1
    simp only [hh, norm_div, norm_conj]
    by_cases hσx : σ x ∈ Ω
    · have : ‖x‖ = ρ := by
        by_contra hne
        have h1 : ‖x‖ < ρ := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hxS.1) hne
        have h2 : ρ ^ 2 / R < ‖x‖ := by
          refine lt_of_le_of_ne (not_lt.1 fun h ↦ hxS.2 (mem_ball_zero_iff.2 h)) fun h ↦ ?_
          have := mem_ball_zero_iff.1 (hR (subset_closure hσx))
          rw [hσn, ← h, div_div_cancel₀ (by positivity)] at this
          exact lt_irrefl _ this
        exact hx.2 ⟨⟨mem_ball_zero_iff.2 h1, fun h ↦ h2.not_ge (mem_closedBall_zero_iff.1 h)⟩, hσx⟩
      have hfix : σ x = x := by
        have hx0 := hSne x hxS
        simp only [hσ]
        rw [div_eq_iff (by simpa using hx0), mul_conj, normSq_eq_norm_sq, this]
        norm_num
      rw [hfix]
      exact div_self_le_one _
    · have hf : σ x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hclσ hx.1, hσx⟩
      rw [hfr _ hf, div_one]
      exact hle _ (subset_closure (hclΩ hx.1))
  rcases hzρ.eq_or_lt with heq | hlt
  · refine (congrArg (fun x ↦ ‖φ x‖) ?_).le
    rw [eq_div_iff (by simpa using hz), mul_conj, normSq_eq_norm_sq, heq]
    norm_num
  · have hzV : z ∈ V := by
      refine ⟨⟨mem_ball_zero_iff.2 hlt, fun hle' ↦ ?_⟩, hzΩ⟩
      have hz' := mem_closedBall_zero_iff.1 hle'
      have := mem_ball_zero_iff.1 (hR (subset_closure hzΩ))
      rw [show ‖(ρ : ℂ) ^ 2 / conj z‖ = ρ ^ 2 / ‖z‖ from hσn z,
        div_lt_iff₀ (norm_pos_iff.2 hz)] at this
      rw [le_div_iff₀ hR0] at hz'
      linarith
    have := Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball.subset (inter_subset_left.trans sdiff_subset)) ⟨hdiff, hcont⟩ hbound
      (subset_closure hzV)
    simp only [hh, norm_div, norm_conj] at this
    exact (div_le_one (by simpa [hσ] using hqne z (subset_closure hzV))).1 this

/-- Radially, such a map grows on the disc: the real part of `z φ'(z) / φ(z)` is nonnegative. -/
theorem re_deriv_mul_div_nonneg (hb : IsBounded Ω) (hΩ : IsOpen Ω)
    (hc : ContinuousOn φ (closure Ω)) (hd : DifferentiableOn ℂ φ Ω)
    (hle : ∀ x ∈ closure Ω, ‖φ x‖ ≤ 1) (hfr : ∀ x ∈ frontier Ω, ‖φ x‖ = 1)
    (hz0 : ∀ x ∈ closure Ω, φ x = 0 → x = 0) (hball : closedBall 0 ‖z‖ ⊆ Ω) (hz : z ≠ 0) :
    0 ≤ (z * deriv φ z / φ z).re := by
  have hzΩ : z ∈ Ω := hball (mem_closedBall_zero_iff.2 le_rfl)
  have hφ : φ z ≠ 0 := fun h ↦ hz (hz0 _ (subset_closure hzΩ) h)
  set c : ℝ → ℂ := fun t ↦ φ ((Real.exp t : ℂ) * z) with hcdef
  have hcd : HasDerivAt c (deriv φ z * z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.exp t : ℂ) * z) z 0 := by
      simpa using ((Real.hasDerivAt_exp 0).ofReal_comp.mul_const z)
    exact (hd.differentiableAt (hΩ.mem_nhds hzΩ)).hasDerivAt.comp_of_eq (0 : ℝ) h1 (by simp)
  set ψ : ℝ → ℝ := fun t ↦ ‖c t‖ ^ 2 with hψ
  have hψd : HasDerivAt ψ (2 * (z * deriv φ z / φ z).re * ‖φ z‖ ^ 2) 0 := by
    refine hcd.norm_sq.congr_deriv ?_
    rw [show c 0 = φ z by simp [hcdef], Complex.inner, ← normSq_eq_norm_sq, mul_assoc,
      mul_assoc (2 : ℝ), show (z * deriv φ z / φ z).re * normSq (φ z) =
        (z * deriv φ z / φ z * (normSq (φ z) : ℂ)).re by simp, ← mul_conj]
    congr 2
    field_simp
  have hud : HasDerivAt (fun t ↦ ψ t - ψ (-t))
      (4 * (z * deriv φ z / φ z).re * ‖φ z‖ ^ 2) 0 := by
    have hneg : HasDerivAt (fun t : ℝ ↦ ψ (-t))
        (2 * (z * deriv φ z / φ z).re * ‖φ z‖ ^ 2 * -1) 0 :=
      HasDerivAt.comp_of_eq (0 : ℝ) hψd (hasDerivAt_neg 0) (neg_zero).symm
    exact (hψd.sub hneg).congr_deriv (by ring)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • ((fun t ↦ ψ t - ψ (-t)) (0 + t) -
      (fun t ↦ ψ t - ψ (-t)) 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (Real.exp t : ℂ) * z) 0 := by fun_prop
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcont.preimage_mem_nhds
      (hΩ.mem_nhds (by simpa using hzΩ)))] with t ht htΩ
    have ht : 0 < t := ht
    have hne : (Real.exp (-t) : ℂ) * z ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne') hz
    have hlt : ‖(Real.exp (-t) : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
    have hrefl : ((‖z‖ : ℝ) : ℂ) ^ 2 / conj ((Real.exp (-t) : ℂ) * z) = (Real.exp t : ℂ) * z := by
      rw [div_eq_iff (by simpa using hz), map_mul, conj_ofReal, Real.exp_neg, ofReal_inv,
        ← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj]
      field_simp [ofReal_ne_zero.2 (Real.exp_pos t).ne']
    have key := norm_apply_le_norm_apply_reflection hb hΩ hc hd hle hfr hz0
      (norm_pos_iff.2 hz) hball hlt hne (hrefl ▸ htΩ)
    rw [hrefl] at key
    simp only [zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul, hψ, hcdef]
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) key 2))
  have h4 := ge_of_tendsto hud.tendsto_slope_zero_right hev
  have h5 : 0 < 4 * ‖φ z‖ ^ 2 := by positivity
  nlinarith

/-- A map of a domain containing the closed unit disc, injective up to the frontier and sending
it to the circle and the origin to the origin, takes the unit circle to a curve that every ray
from the origin meets once. -/
theorem eq_of_apply_eq_ofReal_mul (hb : IsBounded Ω) (hΩ : IsOpen Ω)
    (hc : ContinuousOn φ (closure Ω)) (hd : DifferentiableOn ℂ φ Ω)
    (hle : ∀ x ∈ closure Ω, ‖φ x‖ ≤ 1) (hfr : ∀ x ∈ frontier Ω, ‖φ x‖ = 1)
    (hz0 : ∀ x ∈ closure Ω, φ x = 0 → x = 0) (h00 : φ 0 = 0) (hd0 : deriv φ 0 ≠ 0)
    (hball : closedBall 0 1 ⊆ Ω) {u v : Circle} {c : ℝ} (hcpos : 0 < c)
    (huv : φ u = c * φ v) : u = v := by
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hΩ hball
  rw [cthickening_closedBall hδ.le zero_le_one] at hδΩ
  set B := ball (0 : ℂ) (δ + 1) with hB
  have hBΩ : B ⊆ Ω := ball_subset_closedBall.trans hδΩ
  have hB1 : closedBall (0 : ℂ) 1 ⊆ B := closedBall_subset_ball (by linarith)
  have hB0 : (0 : ℂ) ∈ B := mem_ball_self (by linarith)
  set q := dslope φ 0 with hq
  have hqmul : ∀ x, x * q x = φ x := fun x ↦ by
    simpa [hq, h00, sub_zero, smul_eq_mul] using sub_smul_dslope φ (0 : ℂ) x
  have hqne : ∀ x ∈ B, q x ≠ 0 := fun x hx h ↦ by
    by_cases hx0 : x = 0
    · subst hx0
      exact hd0 (by simpa [hq] using h)
    · exact hx0 (hz0 x (subset_closure (hBΩ hx)) (by rw [← hqmul, h, mul_zero]))
  have hqd : DifferentiableOn ℂ q Ω :=
    (differentiableOn_dslope (hΩ.mem_nhds (hBΩ hB0))).2 hd
  -- the real part of `z φ'(z) / φ z` is positive
  set p : ℂ → ℂ := fun x ↦ deriv φ x / q x with hp
  have hp0 : p 0 = 1 := by simp [hp, hq, hd0]
  have hpnn : ∀ x ∈ B, 0 ≤ (p x).re := fun x hx ↦ by
    by_cases hx0 : x = 0
    · simp [hx0, hp0]
    · have := re_deriv_mul_div_nonneg hb hΩ hc hd hle hfr hz0
        (z := x) ((closedBall_subset_closedBall (mem_ball_zero_iff.1 hx).le).trans hδΩ) hx0
      rwa [← hqmul x, mul_div_mul_left _ _ hx0] at this
  have hppos : ∀ x ∈ B, 0 < (p x).re := fun x hx ↦ by
    have han : AnalyticOnNhd ℂ p B :=
      (((hd.deriv hΩ).mono hBΩ).div (hqd.mono hBΩ) hqne).analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball 0 _).isPreconnected with ⟨k, hk⟩ | hopen
    · rw [hk x hx, ← hk 0 hB0, hp0]; simp
    · refine lt_of_le_of_ne (hpnn x hx) fun h ↦ ?_
      obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hopen B Subset.rfl isOpen_ball) _
        (mem_image_of_mem p hx)
      obtain ⟨y, hy, hpy⟩ := hεs (show p x - (ε / 2 : ℝ) ∈ ball (p x) ε by
        simp [abs_of_pos hε]; linarith)
      have := hpnn y hy
      rw [hpy, sub_re, ofReal_re, ← h] at this
      linarith
  -- the argument along the circle increases
  obtain ⟨θ, hθc, hθ⟩ := hasLogOn_of_convex (convex_ball (0 : ℂ) (δ + 1))
    ((hqd.mono hBΩ).continuousOn) hqne
  have hθd : ∀ x ∈ B, DifferentiableAt ℂ θ x := fun x hx ↦
    differentiableAt_of_exp_eq (hθc.continuousAt (isOpen_ball.mem_nhds hx))
      (eventually_of_mem (isOpen_ball.mem_nhds hx) hθ)
      (hqd.differentiableAt (hΩ.mem_nhds (hBΩ hx)))
  have hφθ : ∀ x ∈ B, φ x = x * exp (θ x) := fun x hx ↦ by rw [hθ x hx, hqmul]
  have hpθ : ∀ x ∈ B, p x = 1 + x * deriv θ x := fun x hx ↦ by
    have hder : deriv φ x = exp (θ x) * (1 + x * deriv θ x) := by
      have heq : φ =ᶠ[𝓝 x] fun y ↦ y * exp (θ y) :=
        eventually_of_mem (isOpen_ball.mem_nhds hx) hφθ
      rw [heq.deriv_eq]
      exact ((hasDerivAt_id x).mul (hθd x hx).hasDerivAt.cexp).deriv.trans (by simp; ring)
    simp only [hp, hder, ← hθ x hx]
    rw [mul_div_cancel_left₀ _ (exp_ne_zero _)]
  set L : ℝ → ℝ := fun t ↦ t + (θ (exp (t * I))).im with hL
  have hmem : ∀ t : ℝ, exp (t * I) ∈ B := fun t ↦
    hB1 (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)
  have hLd : ∀ t : ℝ, HasDerivAt L (p (exp (t * I))).re t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ exp (s * I)) (exp (t * I) * I) t := by
      simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const I).cexp
    have h2 := imCLM.hasFDerivAt.comp_hasDerivAt t
      ((hθd _ (hmem t)).hasDerivAt.comp t h1)
    refine ((hasDerivAt_id t).add h2).congr_deriv ?_
    rw [hpθ _ (hmem t)]
    simp [mul_re, mul_im]
    ring
  have hmono : StrictMono L := strictMono_of_deriv_pos fun t ↦ by
    rw [(hLd t).deriv]; exact hppos _ (hmem t)
  have hpolar : ∀ t : ℝ, φ (exp (t * I)) = (Real.exp (θ (exp (t * I))).re : ℂ) * exp (L t * I) :=
    fun t ↦ by
      rw [hφθ _ (hmem t), ofReal_exp, ← exp_add, ← exp_add]
      congr 1
      apply Complex.ext <;> simp [hL, add_comm]
  set s := arg (u : ℂ)
  set t := arg (v : ℂ)
  have hu : exp (s * I) = u := by rw [← Circle.coe_exp, Circle.exp_arg]
  have hv : exp (t * I) = v := by rw [← Circle.coe_exp, Circle.exp_arg]
  rw [← hu, ← hv, hpolar, hpolar, ← mul_assoc, ← ofReal_mul] at huv
  have hn := congrArg (‖·‖) huv
  simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos hcpos, abs_of_pos (Real.exp_pos _)] at hn
  rw [hn] at huv
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀
    (ofReal_ne_zero.2 (mul_pos hcpos (Real.exp_pos _)).ne') huv)
  have hk' : L s = L t + k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa using this
  have hex : exp (((t + k * (2 * π) : ℝ) : ℂ) * I) = exp (t * I) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  have hst : L s = L (t + k * (2 * π)) := by
    rw [hk']
    simp only [hL, hex]
    ring
  refine Subtype.ext ?_
  rw [← hu, hmono.injective hst, hex, hv]

/-- A Jordan curve in the open annulus `1 < ‖z‖ < R` bounds a disc in it or bounds, together with
the unit circle, an annulus in `1 ≤ ‖z‖ < R`. -/
theorem exists_jordan_disc_or_annulus {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ)
    {R : ℝ} (hR : ∀ u, 1 < ‖γ u‖ ∧ ‖γ u‖ < R) :
    (∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = range γ ∧ ∀ x ∈ closedBall 0 1, 1 < ‖F x‖ ∧ ‖F x‖ < R) ∨
    ∃ A : Circle × unitInterval → ℂ, Continuous A ∧ Injective A ∧
      (∀ u, A (u, 0) = u) ∧ (range fun u ↦ A (u, 1)) = range γ ∧
      ∀ x, 1 ≤ ‖A x‖ ∧ ‖A x‖ < R := by
  obtain ⟨Ω, hΩo, hΩc, hΩb, hdisj, hfrγ, hΩcc⟩ := exists_jordanDomain hγ hinj
  obtain ⟨f, g, hf, hm, hg, hgm, hinv⟩ := exists_invOn_ball_of_hasLogOn hΩo hΩc hΩb
    fun h hh h0 ↦ hasLogOn_of_isPreconnected_compl hΩo hΩb hΩcc hh.continuousOn h0
  obtain ⟨F, hFc, hFi, hFeq, hFS⟩ := exists_continuousOn_closedBall_extension hΩo
    hΩc.isPreconnected hfrγ hdisj hγ hinj hΩb hf hm hg.continuousOn hgm hinv
  have himage : F '' ball 0 1 = Ω := by
    rw [hFeq.image_eq]
    exact hm.image_subset.antisymm fun x hx ↦ ⟨g x, hgm hx, hinv.2 hx⟩
  have hcl : F '' closedBall 0 1 = closure Ω := by
    refine subset_antisymm ?_ ?_
    · rw [← closure_ball (0 : ℂ) one_ne_zero, ← himage]
      exact (hFc.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure
    · exact closure_minimal (himage ▸ image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn hFc).isClosed
  have hsphere : F '' sphere 0 1 = range γ := by
    obtain ⟨e, he⟩ : ∃ e : Circle ≃ₜ range γ, ∀ u, (e u : ℂ) = γ u :=
      ⟨(hγ.isClosedEmbedding hinj).isEmbedding.toHomeomorph, fun _ ↦ rfl⟩
    have hcirc : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u ↦
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
    refine hFS.image_subset.antisymm ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := surjective_of_injective_circle
      (h := fun u ↦ e.symm ⟨F u, hFS (hcirc u)⟩) (e.symm.continuous.comp
        ((hFc.comp_continuous continuous_subtype_val fun u ↦
          sphere_subset_closedBall (hcirc u)).subtype_mk _))
      (fun u v huv ↦ Subtype.ext (hFi (sphere_subset_closedBall (hcirc u))
        (sphere_subset_closedBall (hcirc v)) (congrArg Subtype.val (e.symm.injective huv)))) v
    refine ⟨u, hcirc u, ?_⟩
    rw [← he v, ← hu, e.apply_symm_apply]
  have hfr : frontier Ω = F '' sphere 0 1 := by
    refine subset_antisymm (hsphere ▸ hfrγ) ?_
    rw [hΩo.frontier_eq, ← hcl]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem F (sphere_subset_closedBall hx),
      fun h ↦ disjoint_left.1 hdisj h (hFS hx)⟩
  obtain ⟨r, hr1, hr⟩ : ∃ r, r < R ∧ ∀ u, ‖γ u‖ ≤ r := by
    obtain ⟨u, -, hu⟩ := (isCompact_univ (X := Circle)).exists_isMaxOn univ_nonempty
      (continuous_norm.comp hγ).continuousOn
    exact ⟨‖γ u‖, (hR u).2, fun v ↦ hu (mem_univ v)⟩
  have hout : closure Ω ⊆ closedBall 0 r := by
    refine closure_subset_of_frontier_subset isBounded_closedBall
      (isPreconnected_compl_closedBall 0 r) hΩo hΩb (hfrγ.trans ?_)
    rintro _ ⟨u, rfl⟩
    exact mem_closedBall_zero_iff.2 (hr u)
  have hltR : ∀ x ∈ closure Ω, ‖x‖ < R := fun x hx ↦
    (mem_closedBall_zero_iff.1 (hout hx)).trans_lt hr1
  have hsplit : closedBall (0 : ℂ) 1 ⊆ Ω ∨ closedBall (0 : ℂ) 1 ⊆ (closure Ω)ᶜ :=
    IsPreconnected.subset_or_subset hΩo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx ↦ by
        by_contra h
        simp only [mem_union, mem_compl_iff, not_or, not_not] at h
        have hf : x ∈ frontier Ω := by rw [hΩo.frontier_eq]; exact ⟨h.2, h.1⟩
        obtain ⟨u, rfl⟩ := hfrγ hf
        exact (hR u).1.not_ge (mem_closedBall_zero_iff.1 hx))
      (convex_closedBall _ _).isPreconnected
  rcases hsplit.symm with hball | hball
  · exact .inl ⟨F, hFc, hFi, hsphere, fun x hx ↦
      ⟨not_le.1 fun h ↦ hball (mem_closedBall_zero_iff.2 h) (hcl ▸ mem_image_of_mem F hx),
        hltR _ (hcl ▸ mem_image_of_mem F hx)⟩⟩
  right
  -- the inverse of the extension, composed with the shift that fixes the origin
  let G : ℂ → ℂ := Function.invFunOn F (closedBall 0 1)
  have hGF : ∀ x ∈ closedBall (0 : ℂ) 1, G (F x) = x := fun x hx ↦ hFi.leftInvOn_invFunOn hx
  have hGm : MapsTo G (closure Ω) (closedBall 0 1) := hcl ▸ fun y hy ↦ Function.invFunOn_mem hy
  have hFG : ∀ y ∈ closure Ω, F (G y) = y := hcl ▸ fun y hy ↦ Function.invFunOn_eq hy
  have hGc : ContinuousOn G (closure Ω) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨F '' (closedBall 0 1 ∩ C), (((isCompact_closedBall _ _).inter_right hC)
      |>.image_of_continuousOn (hFc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyc⟩
      exact ⟨⟨G y, ⟨hGm hyc, hy⟩, hFG y hyc⟩, hyc⟩
    · rintro ⟨⟨x, hx, rfl⟩, hyc⟩
      exact ⟨by rw [mem_preimage, hGF x hx.1]; exact hx.2, hyc⟩
  have hGg : EqOn G g Ω := fun y hy ↦ by
    rw [← hinv.2 hy, ← hFeq (hgm hy), hGF _ (ball_subset_closedBall (hgm hy)), hFeq (hgm hy),
      hinv.2 hy]
  set w := g 0 with hwdef
  have h0Ω : (0 : ℂ) ∈ Ω := hball (mem_closedBall_self zero_le_one)
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.1 (hgm h0Ω)
  set φ : ℂ → ℂ := fun y ↦ discShift w (G y) with hφ
  have hφG : ∀ y ∈ closure Ω, F (discShift (-w) (φ y)) = y := fun y hy ↦ by
    simp only [hφ, discShift_neg_discShift hw (mem_closedBall_zero_iff.1 (hGm hy)), hFG y hy]
  have hφc : ContinuousOn φ (closure Ω) := (continuousOn_discShift hw).comp hGc hGm
  have hφd : DifferentiableOn ℂ φ Ω := by
    refine DifferentiableOn.congr (f := discShift w ∘ g) (fun y hy ↦ ?_)
      fun y hy ↦ by simp [hφ, hGg hy]
    exact ((hasDerivAt_discShift hw (mem_ball_zero_iff.1 (hgm hy))).differentiableAt.comp y
      (hg.differentiableAt (hΩo.mem_nhds hy))).differentiableWithinAt
  have hφfr : ∀ y ∈ frontier Ω, ‖φ y‖ = 1 := by
    rw [hfr]
    rintro _ ⟨x, hx, rfl⟩
    simp only [hφ, hGF x (sphere_subset_closedBall hx)]
    exact norm_discShift_eq_one hw (mem_sphere_zero_iff_norm.1 hx)
  have hφle : ∀ y ∈ closure Ω, ‖φ y‖ ≤ 1 := fun y hy ↦ by
    rcases (mem_closedBall_zero_iff.1 (hGm hy)).eq_or_lt with h | h
    · exact (norm_discShift_eq_one hw h).le
    · exact (norm_discShift_lt_one hw h).le
  have hφlt : ∀ y ∈ Ω, ‖φ y‖ < 1 := fun y hy ↦ by
    simp only [hφ, hGg hy]; exact norm_discShift_lt_one hw (mem_ball_zero_iff.1 (hgm hy))
  have h00 : φ 0 = 0 := by
    show discShift w (G 0) = 0
    rw [hGg h0Ω, ← hwdef, discShift, sub_self, zero_div]
  have hφz : ∀ y ∈ closure Ω, φ y = 0 → y = 0 := fun y hy h ↦ by
    have := hφG y hy
    rw [h, ← h00, hφG 0 (subset_closure h0Ω)] at this
    exact this.symm
  set Ψ : ℂ → ℂ := fun x ↦ F (discShift (-w) x) with hΨ
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hsm : MapsTo (discShift (-w)) (closedBall 0 1) (closedBall 0 1) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rcases hx.eq_or_lt with h | h
    · exact (norm_discShift_eq_one hw' h).le
    · exact (norm_discShift_lt_one hw' h).le
  have hΨc : ContinuousOn Ψ (closedBall 0 1) := hFc.comp (continuousOn_discShift hw') hsm
  have hφΨ : ∀ x ∈ closedBall (0 : ℂ) 1, φ (Ψ x) = x := fun x hx ↦ by
    simp only [hφ, hΨ, hGF _ (hsm hx)]
    have := discShift_neg_discShift hw' (mem_closedBall_zero_iff.1 hx)
    rwa [neg_neg] at this
  have hΨm : MapsTo Ψ (closedBall 0 1) (closure Ω) := fun x hx ↦
    hcl ▸ mem_image_of_mem F (hsm hx)
  have hd0 : deriv φ 0 ≠ 0 := by
    have h1 : DifferentiableAt ℂ (f ∘ discShift (-w)) (φ 0) := by
      rw [h00]
      refine (hf.differentiableAt (isOpen_ball.mem_nhds ?_)).comp 0
        (hasDerivAt_discShift hw' (by simp)).differentiableAt
      simpa [mem_ball_zero_iff] using norm_discShift_lt_one hw' (z := 0) (by simp)
    have h2 : (f ∘ discShift (-w)) ∘ φ =ᶠ[𝓝 0] id := by
      refine eventually_of_mem (hΩo.mem_nhds h0Ω) fun y hy ↦ ?_
      show f (discShift (-w) (discShift w (G y))) = y
      rw [hGg hy, discShift_neg_discShift hw (mem_ball_zero_iff.1 (hgm hy)).le, hinv.2 hy]
    intro h
    have := h2.deriv_eq
    rw [deriv_comp 0 h1 (hφd.differentiableAt (hΩo.mem_nhds h0Ω)), h, mul_zero,
      show (id : ℂ → ℂ) = fun x ↦ x from rfl, deriv_id''] at this
    exact zero_ne_one this
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ Ω := fun u ↦
    hball (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
  have hcne : ∀ u : Circle, φ u ≠ 0 := fun u h ↦
    Circle.coe_ne_zero u (hφz _ (subset_closure (hcirc u)) h)
  -- the ray through `φ u`
  set s : Circle × unitInterval → ℝ := fun x ↦ 1 - x.2 + (x.2 : ℝ) / ‖φ x.1‖ with hs
  set W : Circle × unitInterval → ℂ := fun x ↦ (s x : ℂ) * φ x.1 with hW
  have hpos : ∀ x, 0 < s x := fun x ↦ by
    have hn := norm_pos_iff.2 (hcne x.1)
    rcases x.2.2.2.eq_or_lt with h | h
    · simp [hs, h, hn]
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (div_nonneg x.2.2.1 hn.le)
  have hnW : ∀ x, ‖W x‖ = (1 - x.2) * ‖φ x.1‖ + x.2 := fun x ↦ by
    rw [hW, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (hpos x), hs]
    field_simp [norm_ne_zero_iff.2 (hcne x.1)]
  have hWmem : ∀ x, W x ∈ closedBall (0 : ℂ) 1 := fun x ↦ by
    rw [mem_closedBall_zero_iff, hnW]
    nlinarith [hφlt _ (hcirc x.1), x.2.2.2]
  have hWc : Continuous W := by
    have h1 : Continuous fun x : Circle × unitInterval ↦ φ x.1 :=
      hφd.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
        fun x ↦ hcirc x.1
    exact ((continuous_ofReal.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_snd).div₀ h1.norm
        fun x ↦ norm_ne_zero_iff.2 (hcne x.1)))).mul h1 :)
  set A : Circle × unitInterval → ℂ := fun x ↦ Ψ (W x) with hA
  have hAc : Continuous A := hΨc.comp_continuous hWc hWmem
  have hWi : Injective W := fun x y h ↦ by
    have he : x.1 = y.1 := by
      refine eq_of_apply_eq_ofReal_mul hΩb hΩo hφc hφd hφle hφfr hφz h00 hd0 hball
        (div_pos (hpos y) (hpos x)) ?_
      have hsx := ofReal_ne_zero.2 (hpos x).ne'
      have h' : (s x : ℂ) * φ x.1 = s y * φ y.1 := h
      push_cast
      field_simp
      linear_combination h'
    refine Prod.ext he (Subtype.ext ?_)
    have hn := congrArg (‖·‖) h
    simp only [hnW, he] at hn
    have := sub_pos.2 (hφlt _ (hcirc y.1))
    nlinarith
  have hAi : Injective A := fun x y h ↦ hWi (by
    rw [← hφΨ _ (hWmem x), ← hφΨ _ (hWmem y)]; exact congrArg φ h)
  have hA0 : ∀ u : Circle, A (u, 0) = u := fun u ↦ by
    simp only [hA, hW, hs, Icc.coe_zero, sub_zero, zero_div, add_zero, ofReal_one, one_mul]
    exact hφG _ (subset_closure (hcirc u))
  have hA1 : ∀ u, A (u, 1) ∈ F '' sphere 0 1 := fun u ↦ by
    refine ⟨_, mem_sphere_zero_iff_norm.2 (norm_discShift_eq_one hw' ?_), rfl⟩
    rw [hnW]; simp
  refine ⟨A, hAc, hAi, hA0, ?_, fun x ↦ ⟨?_, hltR _ (hΨm (hWmem x))⟩⟩
  · refine subset_antisymm (range_subset_iff.2 fun u ↦ hsphere ▸ hA1 u) ?_
    obtain ⟨e, he⟩ : ∃ e : Circle ≃ₜ range γ, ∀ u, (e u : ℂ) = γ u :=
      ⟨(hγ.isClosedEmbedding hinj).isEmbedding.toHomeomorph, fun _ ↦ rfl⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := surjective_of_injective_circle
      (h := fun u ↦ e.symm ⟨A (u, 1), hsphere ▸ hA1 u⟩) (e.symm.continuous.comp
        ((hAc.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
      (fun u v huv ↦ congrArg Prod.fst (hAi (congrArg Subtype.val (e.symm.injective huv)))) v
    refine ⟨u, ?_⟩
    rw [← he v, ← hu, e.apply_symm_apply]
  · by_contra hlt
    have hγ1 : 1 < ‖A (x.1, 1)‖ := by
      obtain ⟨v, hv⟩ := (hsphere ▸ hA1 x.1 : A (x.1, 1) ∈ range γ)
      exact hv ▸ (hR v).1
    have hc : Continuous fun t : unitInterval ↦ ‖A (x.1, t)‖ :=
      continuous_norm.comp (hAc.comp (continuous_const.prodMk continuous_id))
    have hx1 : x.2 ≤ 1 := x.2.2.2
    have hivt := (isPreconnected_Icc (a := x.2) (b := (1 : unitInterval))).intermediate_value
      (left_mem_Icc.2 hx1) (right_mem_Icc.2 hx1) hc.continuousOn
    obtain ⟨t, ht, hnorm⟩ := hivt
      (show (1 : ℝ) ∈ Icc ‖A (x.1, x.2)‖ ‖A (x.1, 1)‖ from ⟨(not_le.1 hlt).le, hγ1.le⟩)
    have hv : A (x.1, t) = A ((⟨A (x.1, t), mem_sphere_zero_iff_norm.2 hnorm⟩ : Circle), 0) :=
      (hA0 ⟨A (x.1, t), mem_sphere_zero_iff_norm.2 hnorm⟩).symm
    have h0 : t = 0 := congrArg Prod.snd (hAi hv)
    have h2 : x = (x.1, 0) :=
      Prod.ext rfl (le_antisymm (h0 ▸ ht.1 : x.2 ≤ 0) x.2.2.1)
    rw [h2, hA0, Circle.norm_coe] at hlt
    exact hlt le_rfl

end Canon
