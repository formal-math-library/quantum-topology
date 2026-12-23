import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClearCoupons
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FramingHomotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Framings without twist become framings of a drawing

When no strand has twist, the framing is deformed with fixed cores into the one that points to the
left in the plane of the drawing, nothing being changed near the free ends.
-/

noncomputable section

open Set Function Real Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The strands of a tangle with replaced strands. -/
lemma replace_apply {p f : G.Strand → ℝ → Space} (h : IsReplacement G p f) (e : G.Strand) (t : ℝ) :
    (replace G p f h).curve e t = p e t ∧ framing (replace G p f h) e t = f e t ∧
      speed (replace G p f h) e t = derivWithin (p e) (G.domain e) t := by
  refine ⟨by rcases e with i | i <;> rfl, by rcases e with i | i <;> rfl, ?_⟩
  refine (speed_eq_derivWithin (replace G p f h) e t).trans ?_
  rcases e with i | i <;> rfl

/-- The weight that is one near the free ends of an arc and zero away from them. -/
def endWeight (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) (t : ℝ) : ℝ :=
  open Classical in
  Sum.elim (fun _ => 0)
    (fun i => ∑ b : Fin 2,
      if IsFreeEnd G i b then smoothTransition (2 - 2 * ((t - ((b : ℕ) : ℝ)) / η) ^ 2) else 0) e

/-- A boxed tangle without twist moves to one framed as in a drawing, the cores staying. -/
theorem exists_isLeftFramed_of_twist_zero {δ : ℝ} (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hreg : IsRegularProjection G) (hk : ∀ e, HasTwist G e 0) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ), RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧
      (HasPlanarEnds G → HasPlanarEnds G') ∧ (HasSeparatedCentres G → HasSeparatedCentres G') ∧
      IsLeftFramed G' := by
  classical
  choose θ hθ hinc using hk
  obtain ⟨η, hη, hη2, hfree⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ ∀ i b, IsFreeEnd G i b →
      ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
      speed G (Sum.inr i) t 2 = 0 ∧ framing G (Sum.inr i) t 2 = 0 ∧
      0 < speed G (Sum.inr i) t 0 * framing G (Sum.inr i) t 1 -
        speed G (Sum.inr i) t 1 * framing G (Sum.inr i) t 0 := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (1 / 2) ∧ ∀ (i : Fin G.numEdges) (b : Fin 2),
        IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
        speed G (Sum.inr i) t 2 = 0 ∧ framing G (Sum.inr i) t 2 = 0 ∧
        0 < speed G (Sum.inr i) t 0 * framing G (Sum.inr i) t 1 -
          speed G (Sum.inr i) t 1 * framing G (Sum.inr i) t 0 := by
      refine (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num)) ?_)
      refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
      by_cases hb : IsFreeEnd G i b
      · obtain ⟨η, hη, h⟩ := hG.exists_free_end hb
        filter_upwards [Ioo_mem_nhdsGT hη] with x hx _ t ht htb
        exact h t ht (htb.trans hx.2)
      · exact Eventually.of_forall fun _ h => absurd h hb
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ := hev.exists
    exact ⟨η, h1, h2.le, h3⟩
  set ρ := endWeight G η with hρdef
  have hzero : ∀ i (t : ℝ), (∀ b, IsFreeEnd G i b → η ≤ |t - ((b : ℕ) : ℝ)|) →
      ρ (Sum.inr i) t = 0 := by
    intro i t ht
    simp only [hρdef, endWeight, Sum.elim_inr]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hb
    · refine smoothTransition.zero_of_nonpos ?_
      have h1 : 1 ≤ |(t - ((b : ℕ) : ℝ)) / η| := by
        rw [abs_div, abs_of_pos hη, le_div_iff₀ hη, one_mul]
        exact ht b hb
      nlinarith [sq_abs ((t - ((b : ℕ) : ℝ)) / η), abs_nonneg ((t - ((b : ℕ) : ℝ)) / η)]
    · rfl
  have hone : ∀ i b, IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η / 2 →
      ρ (Sum.inr i) t = 1 := by
    intro i b hb t ht htb
    simp only [hρdef, endWeight, Sum.elim_inr]
    rw [Finset.sum_eq_single b]
    · rw [if_pos hb]
      refine smoothTransition.one_of_one_le ?_
      have h1 : |(t - ((b : ℕ) : ℝ)) / η| < 1 / 2 := by
        rw [abs_div, abs_of_pos hη, div_lt_iff₀ hη]
        linarith
      nlinarith [sq_abs ((t - ((b : ℕ) : ℝ)) / η), abs_nonneg ((t - ((b : ℕ) : ℝ)) / η)]
    · intro b' _ hne
      split_ifs
      · refine smoothTransition.zero_of_nonpos ?_
        have h0 : η ≤ |t - ((b' : ℕ) : ℝ)| := by
          have := abs_lt.1 htb
          fin_cases b <;> fin_cases b' <;> simp at hne this ⊢ <;>
            rw [le_abs] <;> first | (left; linarith) | (right; linarith)
        have h1 : 1 ≤ |(t - ((b' : ℕ) : ℝ)) / η| := by
          rw [abs_div, abs_of_pos hη, le_div_iff₀ hη, one_mul]
          exact h0
        nlinarith [sq_abs ((t - ((b' : ℕ) : ℝ)) / η), abs_nonneg ((t - ((b' : ℕ) : ℝ)) / η)]
      · rfl
    · simp
  have hcv : ∀ e, ∀ t ∈ G.domain e,
      ρ e t * alongCoord (speed G e t) (framing G e t) * speed G e t 2 = 0 := by
    rintro (i | i) t ht
    · simp [hρdef, endWeight]
    · by_cases hb : ∃ b, IsFreeEnd G i b ∧ |t - ((b : ℕ) : ℝ)| < η
      · obtain ⟨b, hb, htb⟩ := hb
        rw [(hfree i b hb t ht htb).1, mul_zero]
      · push Not at hb
        rw [hzero i t hb, zero_mul, zero_mul]
  let w : G.Strand → ℝ → Space := fun e t =>
    fieldVec (speed G e t) (ρ e t * alongCoord (speed G e t) (framing G e t)) ‖frameCoord G e t‖
  have hsmooth := frameCoord_smooth hreg
  have hpos : ∀ e, ∀ t ∈ G.domain e, 0 < ‖frameCoord G e t‖ := fun e t ht =>
    norm_pos_iff.2 ((hsmooth e).2.2 t ht)
  have hleft : ∀ e, ∀ t ∈ G.domain e, w e t 2 = 0 ∧
      0 < speed G e t 0 * w e t 1 - speed G e t 1 * w e t 0 := by
    intro e t ht
    refine ⟨by simpa [w] using hcv e t ht, ?_⟩
    have h1 := mul_pos (hpos e t ht) (planeSq_pos (hreg e t ht))
    simp [w]
    unfold planeSq at h1
    linarith
  have hcoordEnd : ∀ i (b : Fin 2), frameCoord G (Sum.inr i) ((b : ℕ) : ℝ) =
      (‖frameCoord G (Sum.inr i) ((b : ℕ) : ℝ)‖ : ℂ) := by
    intro i b
    obtain ⟨him, hre⟩ := hG.frameCoord_end hflat i b
    conv_lhs => rw [show frameCoord G (Sum.inr i) ((b : ℕ) : ℝ) =
      ((frameCoord G (Sum.inr i) ((b : ℕ) : ℝ)).re : ℂ) from Complex.ext rfl (by simp [him])]
    rw [show ‖frameCoord G (Sum.inr i) ((b : ℕ) : ℝ)‖ = (frameCoord G (Sum.inr i) _).re by
      rw [show frameCoord G (Sum.inr i) ((b : ℕ) : ℝ) =
        ((frameCoord G (Sum.inr i) ((b : ℕ) : ℝ)).re : ℂ) from Complex.ext rfl (by simp [him]),
        Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_pos hre]]
  have hw : IsReframing G w := by
    refine ⟨fun e => ?_, fun i t => ?_, fun e => ?_,
      ⟨η / 2, half_pos hη, fun i b hb t ht htb => ?_⟩, fun i b hb => ?_⟩
    · refine contDiffOn_fieldVec (contDiffOn_speed G e) ?_
        (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hsmooth e).2.1.norm ℝ (hsmooth e).2.2))
      refine ContDiffOn.mul ?_ (hsmooth e).1
      rcases e with i | i
      · exact (contDiffOn_const (c := (0 : ℝ))).congr fun t _ => by simp [hρdef, endWeight]
      · refine (ContDiffOn.sum (s := (Finset.univ : Finset (Fin 2))) (f := fun b t =>
          if IsFreeEnd G i b then smoothTransition (2 - 2 * ((t - ((b : ℕ) : ℝ)) / η) ^ 2) else 0)
          fun b _ => ?_).congr fun t _ => by simp only [hρdef, endWeight, Sum.elim_inr]
        split_ifs
        · exact (smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
        · exact contDiffOn_const
    · show fieldVec _ _ _ = fieldVec _ _ _
      simp only [hρdef, endWeight, Sum.elim_inl, frameCoord, periodic_speed G i t,
        periodic_framing G i t]
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ i, e = Sum.inr i → θ e 0 = m * (2 * π) := by
        rcases e with j | j
        · exact ⟨0, fun i h => by simp at h⟩
        · obtain ⟨m, hm⟩ := exists_int_of_exp_angle (hG.frameCoord_end hflat j 0).1
            (hG.frameCoord_end hflat j 0).2 ((hθ (Sum.inr j)).2 _ (end_mem_Icc 0))
          exact ⟨m, fun i _ => by simpa using hm⟩
      refine ⟨θ e, fun _ => (m : ℝ) * (2 * π), hθ e, contDiffOn_const, fun t ht => ?_,
        fun t ht ht' => ?_, fun i hi => (hm i hi).symm⟩
      · have hz : normalCoord (speed G e t) (w e t) = (‖frameCoord G e t‖ : ℂ) :=
          (coord_fieldVec (hreg e t ht) _ _).2
        rw [hz]
        refine ⟨Complex.ofReal_ne_zero.2 (hpos e t ht).ne', ?_⟩
        rw [Complex.norm_real, norm_norm, show (((m : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I =
          m * (2 * π * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · rw [hinc e t ht ht']
        simp
    · show fieldVec _ _ _ = _
      have hgood := hfree i b hb t ht (htb.trans (half_lt_self hη))
      rw [hone i b hb t ht htb, one_mul]
      have hre : 0 < (frameCoord G (Sum.inr i) t).re :=
        div_pos hgood.2.2 (planeSq_pos (hreg (Sum.inr i) t ht))
      have him : (frameCoord G (Sum.inr i) t).im = 0 := by
        simp [frameCoord, normalCoord, hgood.1, hgood.2.1]
      have hz : frameCoord G (Sum.inr i) t = ((frameCoord G (Sum.inr i) t).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre, ← hz]
      exact fieldVec_coord (hreg (Sum.inr i) t ht) _
    · show fieldVec _ _ _ = _
      obtain ⟨h0, h2, hw2, hw1, -⟩ := hflat.attached_end hb
      have hc : alongCoord (speed G (Sum.inr i) ((b : ℕ) : ℝ))
          (framing G (Sum.inr i) ((b : ℕ) : ℝ)) = 0 := by
        simp [alongCoord, h0, h2, hw1]
      rw [hc, mul_zero, ← hcoordEnd i b]
      have := fieldVec_coord (hreg (Sum.inr i) _ (end_mem_Icc b))
        (framing G (Sum.inr i) ((b : ℕ) : ℝ))
      rwa [hc] at this
  obtain ⟨W, hW, hW1⟩ := hw.exists_family hG hreg
  obtain ⟨δ', -, hbox⟩ := hW.exists_isBoxed hG 1
  refine ⟨_, δ', hW.relIsotopic hG, hbox, hflat, fun h i b hb => h i b hb, id, ?_⟩
  have key : ∀ e : G.Strand, ∀ t ∈ G.domain e,
      IsFramedLeft (ribbonPointAt (replace G _ _ (hW.replacement 1)) e t) := by
    intro e t ht
    obtain ⟨-, hf, hs⟩ := replace_apply (hW.replacement 1) e t
    have hs' : speed (replace G _ _ (hW.replacement 1)) e t = speed G e t :=
      hs.trans (speed_eq_derivWithin G e t).symm
    refine (isFramedLeft_iff (replace G _ _ (hW.replacement 1)) e t).2 ?_
    rw [hf, hs', hW1 e t ht]
    exact hleft e t ht
  intro e t ht
  rcases e with i | i <;> exact key _ t ht

end Canon.Skein.RibbonTangle
