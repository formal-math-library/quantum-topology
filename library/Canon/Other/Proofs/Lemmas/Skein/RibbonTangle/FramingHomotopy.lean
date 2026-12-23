import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FrameAngle
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReplaceFamily

/-!
# Twist numbers and deformations of framings

Along a strand with immersed projection the framing has an angle against the framing of a drawing.
It gains an integral number of turns along the strand, which is the twist number. Two framings of
the same cores whose angles agree at the ends are joined by a motion.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The framing of a strand in coordinates normal to the strand. -/
def frameCoord (G : Tangle κ Coupon) (e : G.Strand) (t : ℝ) : ℂ :=
  normalCoord (speed G e t) (framing G e t)

/-- The function `θ` is an angle of the framing of the strand. -/
def IsAngle (G : Tangle κ Coupon) (e : G.Strand) (θ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ θ (G.domain e) ∧ ∀ t ∈ G.domain e,
    frameCoord G e t = ‖frameCoord G e t‖ * Complex.exp (θ t * Complex.I)

/-- The framing of the strand makes `k` full turns against the framing of a drawing. -/
def HasTwist (G : Tangle κ Coupon) (e : G.Strand) (k : ℤ) : Prop :=
  ∃ θ, IsAngle G e θ ∧ ∀ t ∈ G.domain e, t + 1 ∈ G.domain e → θ (t + 1) = θ t + k * (2 * π)

/-- A coordinate of a velocity is the derivative of that coordinate. -/
lemma speed_apply (G : Tangle κ Coupon) (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) (j : Fin 3) :
    speed G e t j = derivWithin (fun u => G.curve e u j) (G.domain e) t := by
  rw [speed_eq_derivWithin]
  have h := (((contDiffOn_curve G e).differentiableOn (by simp)) t ht).hasDerivWithinAt
  have h2 := (EuclideanSpace.proj j (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h
  exact (h2.derivWithin (uniqueDiffOn_domain G e t ht)).symm

/-- An arc near a free end lies in the middle plane, framed as in a drawing. -/
lemma IsBoxed.exists_free_end {δ : ℝ} (hG : IsBoxed G δ) {i : Fin G.numEdges} {b : Fin 2}
    (hb : IsFreeEnd G i b) : ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
      speed G (Sum.inr i) t 2 = 0 ∧ framing G (Sum.inr i) t 2 = 0 ∧
      0 < speed G (Sum.inr i) t 0 * framing G (Sum.inr i) t 1 -
        speed G (Sum.inr i) t 1 * framing G (Sum.inr i) t 0 := by
  have hc : ContinuousWithinAt (fun t => G.curve (Sum.inr i) t 1) (Icc 0 1) ((b : ℕ) : ℝ) :=
    ((contDiffOn_euclidean.1 (contDiffOn_curve G (Sum.inr i)) 1).continuousOn _ (end_mem_Icc b))
  have h1 : |G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1| = 1 := (hG.free_mem i b hb).2.1
  have hev := (continuousWithinAt_const (b := 1 - δ)).eventually_lt hc.abs
    (by linarith [hG.pos, h1])
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨η, hη, fun t ht hd => ?_⟩
  have hout : 1 - δ < |G.curve (Sum.inr i) t 1| := hη' (by rwa [Real.dist_eq]) ht
  obtain ⟨-, -, hl⟩ := hG.collar i t ht hout.le
  refine ⟨?_, ((isFramedLeft_iff G (Sum.inr i) t).1 hl).1,
    ((isFramedLeft_iff G (Sum.inr i) t).1 hl).2⟩
  rw [speed_apply G (Sum.inr i) ht]
  have hz : (fun u => G.curve (Sum.inr i) u 2) =ᶠ[𝓝[Icc 0 1] t] fun _ => (0 : ℝ) := by
    have hout' := (continuousWithinAt_const.eventually_lt
      ((contDiffOn_euclidean.1 (contDiffOn_curve G (Sum.inr i)) 1).continuousOn t ht).abs hout)
    filter_upwards [hout', self_mem_nhdsWithin] with u hu hu'
    exact (hG.collar i u hu' hu.le).1
  show derivWithin _ (Icc 0 1) t = 0
  rw [hz.derivWithin_eq (hz.eq_of_nhdsWithin ht), derivWithin_fun_const]
  rfl

/-- At an attached end an arc is vertical in its plane, framed as in a drawing. -/
lemma HasFlatCoupons.attached_end (hflat : HasFlatCoupons G) {i : Fin G.numEdges} {b : Fin 2}
    (hb : ¬IsFreeEnd G i b) : speed G (Sum.inr i) ((b : ℕ) : ℝ) 0 = 0 ∧
      speed G (Sum.inr i) ((b : ℕ) : ℝ) 2 = 0 ∧ framing G (Sum.inr i) ((b : ℕ) : ℝ) 2 = 0 ∧
      framing G (Sum.inr i) ((b : ℕ) : ℝ) 1 = 0 ∧
      0 < speed G (Sum.inr i) ((b : ℕ) : ℝ) 0 * framing G (Sum.inr i) ((b : ℕ) : ℝ) 1 -
        speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 * framing G (Sum.inr i) ((b : ℕ) : ℝ) 0 := by
  obtain ⟨⟨c, p⟩, hp⟩ : ∃ q, G.endpoint (i, b) = Sum.inl q := by
    rcases e : G.endpoint (i, b) with q | k
    · exact ⟨q, rfl⟩
    · exact absurd ⟨k, e⟩ hb
  obtain ⟨-, -, -, a, e, -, hae, hv, hn⟩ := G.attached i b c p hp
  obtain ⟨q, r, h, hr, hh, hflat⟩ := hflat c
  rw [differential_coupon_of_flat hflat (CouponLabel.portPoint_mem _ p)] at hv hn
  have hv' : speed G (Sum.inr i) ((b : ℕ) : ℝ) = a • ((r * 0) • EuclideanSpace.single 0 1 +
      (h * 1) • (EuclideanSpace.single 1 1 : Space)) := hv
  have hn' : framing G (Sum.inr i) ((b : ℕ) : ℝ) = e • ((r * 1) • EuclideanSpace.single 0 1 +
      (h * 0) • (EuclideanSpace.single 1 1 : Space)) := hn
  rw [hv', hn']
  simp
  nlinarith [mul_pos hr hh]

/-- At either end an arc of a boxed tangle with flat coupons is framed as in a drawing. -/
lemma IsBoxed.frameCoord_end {δ : ℝ} (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (i : Fin G.numEdges) (b : Fin 2) : (frameCoord G (Sum.inr i) ((b : ℕ) : ℝ)).im = 0 ∧
      0 < (frameCoord G (Sum.inr i) ((b : ℕ) : ℝ)).re := by
  have h : speed G (Sum.inr i) ((b : ℕ) : ℝ) 2 = 0 ∧ framing G (Sum.inr i) ((b : ℕ) : ℝ) 2 = 0 ∧
      0 < speed G (Sum.inr i) ((b : ℕ) : ℝ) 0 * framing G (Sum.inr i) ((b : ℕ) : ℝ) 1 -
        speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 * framing G (Sum.inr i) ((b : ℕ) : ℝ) 0 := by
    by_cases hb : IsFreeEnd G i b
    · obtain ⟨η, hη, h⟩ := hG.exists_free_end hb
      exact h _ (end_mem_Icc b) (by simpa using hη)
    · obtain ⟨-, h2, h3, -, h4⟩ := hflat.attached_end hb
      exact ⟨h2, h3, h4⟩
  obtain ⟨h2, h3, h4⟩ := h
  refine ⟨by simp [frameCoord, normalCoord, h2, h3], div_pos h4 (planeSq_pos ?_)⟩
  by_contra! hn
  simp [hn.1, hn.2] at h4

/-- The normal coordinates of the framing are smooth and nowhere zero. -/
lemma frameCoord_smooth (hreg : IsRegularProjection G) (e : G.Strand) :
    ContDiffOn ℝ ∞ (fun t => alongCoord (speed G e t) (framing G e t)) (G.domain e) ∧
    ContDiffOn ℝ ∞ (frameCoord G e) (G.domain e) ∧ ∀ t ∈ G.domain e, frameCoord G e t ≠ 0 :=
  ⟨(contDiffOn_coord (contDiffOn_speed G e) (contDiffOn_framing G e) (hreg e)).1,
    (contDiffOn_coord (contDiffOn_speed G e) (contDiffOn_framing G e) (hreg e)).2,
    fun t ht => normalCoord_ne_zero (hreg e t ht) (independent G e ht)⟩

/-- A continuous nowhere zero complex function on the parameters of a strand, smooth there, has a
smooth angle. -/
lemma exists_contDiffOn_angle (e : G.Strand) {z : ℝ → ℂ}
    (hz : ContDiffOn ℝ ∞ z (G.domain e)) (hne : ∀ t ∈ G.domain e, z t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (G.domain e) ∧
      ∀ t ∈ G.domain e, z t = ‖z t‖ * Complex.exp (θ t * Complex.I) := by
  obtain ⟨ρ, hρc, hρ, hρid⟩ : ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ t, ρ t ∈ G.domain e) ∧
      ∀ t ∈ G.domain e, ρ t = t := by
    rcases e with i | i
    · exact ⟨id, continuous_id, fun t => mem_univ t, fun t _ => rfl⟩
    · exact ⟨fun t => (projIcc 0 1 zero_le_one t : ℝ),
        continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)),
        fun t => (projIcc 0 1 zero_le_one t).2,
        fun t ht => congrArg Subtype.val (projIcc_of_mem zero_le_one ht)⟩
  have hcz : Continuous fun t => z (ρ t) := hz.continuousOn.comp_continuous hρc hρ
  let g : ℝ → Circle := fun t => ⟨z (ρ t) / (‖z (ρ t)‖ : ℂ), by
    simp [Submonoid.unitSphere, div_self (norm_ne_zero_iff.2 (hne _ (hρ t)))]⟩
  have hg : Continuous g := Continuous.subtype_mk (hcz.div (Complex.continuous_ofReal.comp hcz.norm)
    fun t => by simpa using hne _ (hρ t)) _
  obtain ⟨θ, hθc, hθ⟩ := exists_continuous_circleExp_lift hg
  have hexp : ∀ t ∈ G.domain e, z t = ‖z t‖ * Complex.exp (θ t * Complex.I) := by
    intro t ht
    have := congrArg Subtype.val (hθ t)
    simp only [Circle.coe_exp, g, hρid t ht] at this
    rw [this, mul_div_cancel₀]
    simpa using hne t ht
  refine ⟨θ, ?_, hexp⟩
  have hL : ContDiffOn ℝ ∞ (fun t => (Real.log ‖z t‖ : ℂ) + θ t * Complex.I) (G.domain e) := by
    refine contDiffOn_of_exp_eq ?_ hz fun t ht => ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn (hz.continuousOn.norm.log fun t ht =>
        norm_ne_zero_iff.2 (hne t ht))).add
        ((Complex.continuous_ofReal.comp hθc).mul continuous_const).continuousOn
    · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne t ht))]
      exact (hexp t ht).symm
  exact (Complex.imCLM.contDiff.comp_contDiffOn hL).congr fun t _ => by simp

/-- The angle of a positive real number is a multiple of a full turn. -/
lemma exists_int_of_exp_angle {x : ℂ} {a : ℝ} (him : x.im = 0) (hre : 0 < x.re)
    (h : x = ‖x‖ * Complex.exp (a * Complex.I)) : ∃ m : ℤ, a = m * (2 * π) := by
  have hn : ‖x‖ = x.re := by
    rw [show x = (x.re : ℂ) from Complex.ext rfl (by simp [him]), Complex.norm_real,
      Real.norm_eq_abs, Complex.ofReal_re, abs_of_pos hre]
  have h1 := congrArg Complex.re h
  simp [hn, Complex.exp_ofReal_mul_I_re] at h1
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff a).1 ((mul_eq_left₀ hre.ne').1 h1.symm)
  exact ⟨m, hm.symm⟩

/-- Every strand of a boxed tangle with flat coupons and immersed projection has a twist
number. -/
theorem exists_hasTwist {δ : ℝ} (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hreg : IsRegularProjection G) (e : G.Strand) : ∃ k : ℤ, HasTwist G e k := by
  obtain ⟨-, hz, hne⟩ := frameCoord_smooth hreg e
  obtain ⟨θ, hθ, hexp⟩ := exists_contDiffOn_angle e hz hne
  rcases e with i | i
  · have hθc : Continuous θ := continuousOn_univ.1 hθ.continuousOn
    have hstep : ∀ t, ∃ n : ℤ, θ (t + 1) - θ t = n * (2 * π) := by
      intro t
      have hp : frameCoord G (Sum.inl i) (t + 1) = frameCoord G (Sum.inl i) t := by
        rw [frameCoord, frameCoord, periodic_framing G i t, periodic_speed G i t]
      have e1 := hexp (t + 1) (mem_univ _)
      rw [hp] at e1
      have := e1.symm.trans (hexp t (mem_univ _))
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀
        (by simpa using hne t (mem_univ _)) this)
      exact ⟨n, by
        have := congrArg Complex.im hn
        simp at this
        linarith⟩
    obtain ⟨k, hk⟩ := hstep 0
    refine ⟨k, θ, ⟨hθ, hexp⟩, fun t _ _ => ?_⟩
    have := eq_of_forall_mem_two_pi_multiples
      (f := fun t => θ (t + 1) - θ t) (by fun_prop) hstep t 0
    linarith
  · have hend : ∀ b : Fin 2, ∃ m : ℤ, θ ((b : ℕ) : ℝ) = m * (2 * π) := fun b =>
      exists_int_of_exp_angle (hG.frameCoord_end hflat i b).1 (hG.frameCoord_end hflat i b).2
        (hexp _ (end_mem_Icc b))
    obtain ⟨m₀, h₀⟩ := hend 0
    obtain ⟨m₁, h₁⟩ := hend 1
    simp at h₀ h₁
    refine ⟨m₁ - m₀, θ, ⟨hθ, hexp⟩, fun t ht ht' => ?_⟩
    obtain rfl : t = 0 := le_antisymm (by linarith [ht'.2]) ht.1
    rw [zero_add, h₀, h₁]
    push_cast
    ring

/-- The framings `w` have the same angle change as those of the tangle: angles of both differ by
a periodic function that vanishes at the free ends together with the change of the framing, and
at the attached ends, where the framing is kept. -/
structure IsReframing (G : Tangle κ Coupon) (w : G.Strand → ℝ → Space) : Prop where
  smooth : ∀ e, ContDiffOn ℝ ∞ (w e) (G.domain e)
  periodic : ∀ i, Periodic (w (Sum.inl i)) 1
  exists_angle : ∀ e, ∃ θ θ' : ℝ → ℝ, IsAngle G e θ ∧ ContDiffOn ℝ ∞ θ' (G.domain e) ∧
    (∀ t ∈ G.domain e, normalCoord (speed G e t) (w e t) ≠ 0 ∧
      normalCoord (speed G e t) (w e t) =
        ‖normalCoord (speed G e t) (w e t)‖ * Complex.exp (θ' t * Complex.I)) ∧
    (∀ t ∈ G.domain e, t + 1 ∈ G.domain e → θ' (t + 1) - θ' t = θ (t + 1) - θ t) ∧
    ∀ i, e = Sum.inr i → θ' 0 = θ 0
  free : ∃ η > 0, ∀ i b, IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
    w (Sum.inr i) t = framing G (Sum.inr i) t
  attached : ∀ i (b : Fin 2), ¬IsFreeEnd G i b →
    w (Sum.inr i) ((b : ℕ) : ℝ) = framing G (Sum.inr i) ((b : ℕ) : ℝ)

/-- Two angles that agree at one point of an interval and have the same sine and cosine on it
agree on it. -/
lemma eqOn_of_exp_eq {S : Set ℝ} (hS : IsPreconnected S) {θ θ' : ℝ → ℝ} (hθ : ContinuousOn θ S)
    (hθ' : ContinuousOn θ' S)
    (h : ∀ t ∈ S, Complex.exp (θ t * Complex.I) = Complex.exp (θ' t * Complex.I)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ S) (h₀ : θ' t₀ = θ t₀) : ∀ t ∈ S, θ' t = θ t := by
  intro t ht
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hc : Continuous fun x : S => θ' x - θ x :=
    (hθ'.domRestrict).sub (hθ.domRestrict)
  have := eq_of_forall_mem_two_pi_multiples hc (fun x => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x x.2)
    exact ⟨-n, by
      have := congrArg Complex.im hn
      simp at this
      push_cast
      linarith⟩) ⟨t, ht⟩ ⟨t₀, ht₀⟩
  simp at this
  linarith

/-- A framing with the same angle change is joined to that of the tangle by a motion that keeps
the cores. -/
theorem IsReframing.exists_family {w : G.Strand → ℝ → Space} (h : IsReframing G w) {δ : ℝ}
    (hG : IsBoxed G δ) (hreg : IsRegularProjection G) :
    ∃ W : G.Strand → ℝ × ℝ → Space, IsReplacementFamily G (fun e p => G.curve e p.2) W ∧
      ∀ e, ∀ t ∈ G.domain e, W e (1, t) = w e t := by
  choose θ θ' hθ hθ' hz' hper hend using h.exists_angle
  let v : G.Strand → ℝ → Space := fun e t => speed G e t
  let r : G.Strand → ℝ → ℝ := fun e t => ‖frameCoord G e t‖
  let r' : G.Strand → ℝ → ℝ := fun e t => ‖normalCoord (v e t) (w e t)‖
  let C : G.Strand → ℝ × ℝ → ℝ := fun e p =>
    (1 - smoothTransition p.1) * alongCoord (v e p.2) (framing G e p.2) +
      smoothTransition p.1 * alongCoord (v e p.2) (w e p.2)
  let Z : G.Strand → ℝ × ℝ → ℂ := fun e p =>
    (((1 - smoothTransition p.1) * r e p.2 + smoothTransition p.1 * r' e p.2 : ℝ) : ℂ) *
      Complex.exp ((((1 - smoothTransition p.1) * θ e p.2 +
        smoothTransition p.1 * θ' e p.2 : ℝ) : ℂ) * Complex.I)
  have hpos : ∀ e s t, t ∈ G.domain e →
      0 < (1 - smoothTransition s) * r e t + smoothTransition s * r' e t := by
    intro e s t ht
    have h1 : 0 < r e t := norm_pos_iff.2 ((frameCoord_smooth hreg e).2.2 t ht)
    have h2 : 0 < r' e t := norm_pos_iff.2 (hz' e t ht).1
    rcases (smoothTransition.nonneg s).eq_or_lt with e0 | e0
    · rw [← e0]; simpa using h1
    · have := mul_nonneg (sub_nonneg.2 (smoothTransition.le_one s)) h1.le
      linarith [mul_pos e0 h2]
  have hone : ∀ e, ∀ t ∈ G.domain e, fieldVec (v e t) (C e (1, t)) (Z e (1, t)) = w e t := by
    intro e t ht
    simp only [C, Z, smoothTransition.one, sub_self, zero_mul, zero_add, one_mul]
    rw [← (hz' e t ht).2]
    exact fieldVec_coord (hreg e t ht) _
  refine ⟨fun e p => fieldVec (v e p.2) (C e p) (Z e p), ⟨fun e => ?_, fun e => ?_,
    fun s => ⟨fun e => contDiffOn_curve G e, fun e => ?_, periodic_curve G, fun i t => ?_,
      fun e t ht => ?_, fun a b ha hb => sameParam_of_curve_eq G ha hb,
      fun e t ht c => curve_notMem_coupon G e ht c, fun _ _ => rfl, fun i b hb => ⟨?_, ?_⟩⟩,
    fun e t ht => ⟨rfl, ?_⟩, fun s e t ht => ?_, ?_⟩, hone⟩
  · exact (contDiffOn_curve G e).comp contDiff_snd.contDiffOn fun p hp => hp.2
  · have hσ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => smoothTransition p.1) (univ ×ˢ G.domain e) :=
      (smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    have hsnd : MapsTo Prod.snd (univ ×ˢ G.domain e : Set (ℝ × ℝ)) (G.domain e) := fun p hp => hp.2
    have hv : ContDiffOn ℝ ∞ (v e) (G.domain e) := contDiffOn_speed G e
    have hc := (frameCoord_smooth hreg e).1.comp contDiff_snd.contDiffOn hsnd
    have hw := contDiffOn_coord hv (h.smooth e) (hreg e)
    have hc' := hw.1.comp contDiff_snd.contDiffOn hsnd
    have hr := ((frameCoord_smooth hreg e).2.1.norm ℝ (frameCoord_smooth hreg e).2.2).comp
      contDiff_snd.contDiffOn hsnd
    have hr' := (hw.2.norm ℝ fun t ht => (hz' e t ht).1).comp contDiff_snd.contDiffOn hsnd
    have ha := (hθ e).1.comp contDiff_snd.contDiffOn hsnd
    have ha' := (hθ' e).comp contDiff_snd.contDiffOn hsnd
    refine contDiffOn_fieldVec (hv.comp contDiff_snd.contDiffOn hsnd)
      (((contDiffOn_const.sub hσ).mul hc).add (hσ.mul hc')) ?_
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((contDiffOn_const.sub hσ).mul hr).add (hσ.mul hr'))).mul
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((contDiffOn_const.sub hσ).mul ha).add (hσ.mul ha'))).mul contDiffOn_const).cexp
  · have hv : ContDiffOn ℝ ∞ (v e) (G.domain e) := contDiffOn_speed G e
    have hw := contDiffOn_coord hv (h.smooth e) (hreg e)
    have hr := (frameCoord_smooth hreg e).2.1.norm ℝ (frameCoord_smooth hreg e).2.2
    have hr' := hw.2.norm ℝ fun t ht => (hz' e t ht).1
    have h1 : ContDiffOn ℝ ∞ (fun _ : ℝ => 1 - smoothTransition s) (G.domain e) := contDiffOn_const
    have h2 : ContDiffOn ℝ ∞ (fun _ : ℝ => smoothTransition s) (G.domain e) := contDiffOn_const
    refine contDiffOn_fieldVec hv ((h1.mul (frameCoord_smooth hreg e).1).add (h2.mul hw.1)) ?_
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn ((h1.mul hr).add (h2.mul hr'))).mul
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((h1.mul (hθ e).1).add (h2.mul (hθ' e)))).mul contDiffOn_const).cexp
  · have hf := periodic_framing G i
    have hs := periodic_speed G i
    have hd := hper (Sum.inl i) t (mem_univ _) (mem_univ _)
    obtain ⟨n, hn⟩ : ∃ n : ℤ, θ (Sum.inl i) (t + 1) - θ (Sum.inl i) t = n * (2 * π) := by
      have hp : frameCoord G (Sum.inl i) (t + 1) = frameCoord G (Sum.inl i) t := by
        rw [frameCoord, frameCoord, hf t, hs t]
      have e1 := (hθ (Sum.inl i)).2 (t + 1) (mem_univ _)
      rw [hp] at e1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀
        (by simpa using (frameCoord_smooth hreg _).2.2 t (mem_univ _))
        (e1.symm.trans ((hθ (Sum.inl i)).2 t (mem_univ _))))
      exact ⟨n, by
        have := congrArg Complex.im hn
        simp at this
        linarith⟩
    have e2 : Complex.exp ((((1 - smoothTransition s) * θ (Sum.inl i) (t + 1) +
          smoothTransition s * θ' (Sum.inl i) (t + 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((1 - smoothTransition s) * θ (Sum.inl i) t +
          smoothTransition s * θ' (Sum.inl i) t : ℝ) : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by
        have : θ' (Sum.inl i) (t + 1) = θ' (Sum.inl i) t + n * (2 * π) := by linarith
        rw [this, show θ (Sum.inl i) (t + 1) = θ (Sum.inl i) t + n * (2 * π) by linarith]
        push_cast; ring⟩
    show fieldVec (v (Sum.inl i) (t + 1)) _ _ = fieldVec (v (Sum.inl i) t) _ _
    simp only [C, Z, e2]
    simp only [v, r, r', frameCoord, hs t, hf t, h.periodic i t]
  · rw [← speed_eq_derivWithin]
    exact linearIndependent_fieldVec (hreg e t ht) _ (mul_ne_zero
      (Complex.ofReal_ne_zero.2 (hpos e s t ht).ne') (Complex.exp_ne_zero _))
  · exact (speed_eq_derivWithin G (Sum.inr i) _).symm
  · set x := ((b : ℕ) : ℝ)
    have hwa : w (Sum.inr i) x = framing G (Sum.inr i) x := h.attached i b hb
    have hx : x ∈ G.domain (Sum.inr i) := end_mem_Icc b
    have hθθ : θ' (Sum.inr i) x = θ (Sum.inr i) x := by
      have h0 := hend (Sum.inr i) i rfl
      fin_cases b
      · simpa [x] using h0
      · have := hper (Sum.inr i) 0 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
          (show (0 : ℝ) + 1 ∈ Icc (0 : ℝ) 1 by norm_num)
        simp [x] at this ⊢
        linarith
    show fieldVec _ _ _ = _
    simp only [C, Z, r, r', v, frameCoord, hwa, hθθ, ← add_mul, sub_add_cancel, one_mul]
    have := (hθ (Sum.inr i)).2 x hx
    simp only [frameCoord] at this
    rw [← this]
    exact fieldVec_coord (hreg (Sum.inr i) x hx) _
  · show fieldVec _ _ _ = _
    simp only [C, Z, smoothTransition.zero, sub_zero, zero_mul, add_zero, one_mul, r]
    rw [← (hθ e).2 t ht]
    exact fieldVec_coord (hreg e t ht) _
  · rcases e with i | i
    · exact (hG.loop_mem i t).1
    · exact hG.edge_mem i t (by simpa [EmbeddedRibbonGraph.domain] using ht)
  · obtain ⟨η, hη, hfree⟩ := h.free
    refine ⟨min η (1 / 2), lt_min hη (by norm_num), fun i b hb s t ht htb => ⟨rfl, ?_⟩⟩
    set S := {x | x ∈ Icc (0 : ℝ) 1 ∧ |x - ((b : ℕ) : ℝ)| < min η (1 / 2)}
    have hS : IsPreconnected S := by
      have : S = Icc (0 : ℝ) 1 ∩ Metric.ball ((b : ℕ) : ℝ) (min η (1 / 2)) := by
        ext x
        simp [S, Metric.mem_ball, Real.dist_eq]
      rw [this]
      exact ((convex_Icc (0 : ℝ) 1).inter (convex_ball _ _)).isPreconnected
    have hangle := eqOn_of_exp_eq hS ((hθ (Sum.inr i)).1.continuousOn.mono fun x hx => hx.1)
      ((hθ' (Sum.inr i)).continuousOn.mono fun x hx => hx.1) (fun x hx => by
        have h1 := (hθ (Sum.inr i)).2 x hx.1
        have h2 := (hz' (Sum.inr i) x hx.1).2
        rw [hfree i b hb x hx.1 (hx.2.trans_le (min_le_left _ _))] at h2
        exact mul_left_cancel₀ (by simpa using (frameCoord_smooth hreg (Sum.inr i)).2.2 x hx.1)
          (h1.symm.trans h2)) (t₀ := ((b : ℕ) : ℝ)) ⟨end_mem_Icc b, by simpa using hη⟩ (by
        have h0 := hend (Sum.inr i) i rfl
        fin_cases b
        · simpa using h0
        · have := hper (Sum.inr i) 0 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
            (show (0 : ℝ) + 1 ∈ Icc (0 : ℝ) 1 by norm_num)
          simp at this ⊢
          linarith) t ⟨ht, htb⟩
    show fieldVec _ _ _ = _
    simp only [C, Z, r, r', hfree i b hb t ht (htb.trans_le (min_le_left _ _)), hangle]
    simp only [← add_mul, sub_add_cancel, one_mul, v, frameCoord]
    have := (hθ (Sum.inr i)).2 t ht
    simp only [frameCoord] at this
    rw [← this]
    exact fieldVec_coord (hreg (Sum.inr i) t ht) _

end Canon.Skein.RibbonTangle
