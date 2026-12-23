/-
The circles of the dots as meridians pushed off the surface.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleCurves
import Canon.Trisection.Proofs.Evaluation.PlumbingDot
import Canon.Trisection.Proofs.Flat.Charts

/-!
# From the meridian of a handle to the circle of a dot

In the coordinates of a handle the meridian, traversed backwards and pushed off to the positive
side, is deformed in three stages: its width becomes half the sine, it tilts along the rim, and
it becomes the circle of a dot.  All stages miss what is seen of the surface from above, and the
direction along the rim, tilted upwards with the loop, is nowhere tangent.

## Main definitions

* `HandleCalculus.Flat.dotLoop`: the loops.
* `HandleCalculus.Flat.frameDir`: the direction carried along.

## Main results

* `HandleCalculus.Flat.handlePoint_dotLoop_one`: the last loop is the circle of the dot.
* `HandleCalculus.Flat.not_isVisible_dotLoop`: the loops miss what is seen from above.
* `HandleCalculus.Flat.linearIndependent_dotLoop`: the direction is nowhere tangent.
-/

open Set Function Real
open scoped ContDiff Topology Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (unitLoop)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The half width of the meridian against the cosine of the angle from its lowest point. -/
def meridianAmp (C : ℝ) : ℝ := √(meridianFactor ((1 - C) / 4)) / 4

theorem meridianAmp_pos (C : ℝ) : 0 < meridianAmp C :=
  div_pos (Real.sqrt_pos.2 (meridianFactor_pos _)) (by norm_num)

theorem contDiff_meridianAmp : ContDiff ℝ ∞ meridianAmp :=
  ((contDiff_meridianFactor.comp (by fun_prop)).sqrt
    fun _ => (meridianFactor_pos _).ne').div_const 4

/-- On the circle the square of the half width times the sine is the potential. -/
theorem sq_sin_mul_meridianAmp {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) :
    (S * meridianAmp C) ^ 2 = potential 0 ((1 - C) / 4) := by
  have hC : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg S])
  rw [abs_le] at hC
  rw [potential_eq_meridianFactor ⟨by linarith, by linarith⟩, meridianAmp, mul_pow, div_pow,
    Real.sq_sqrt (meridianFactor_pos _).le]
  linear_combination meridianFactor ((1 - C) / 4) / 16 * h

/-- The width in the first stage, where it becomes half the sine. -/
def dotStretch (ε u C : ℝ) : ℝ :=
  (1 - smoothTransition (3 * u)) * (meridianAmp C * (1 + ε)) + smoothTransition (3 * u) / 2

/-- The width in all stages. -/
def dotWidth (ε u C : ℝ) : ℝ :=
  (1 - smoothTransition (3 * u - 2)) * dotStretch ε u C +
    smoothTransition (3 * u - 2) * ((1 + 2 * C ^ 2) / 4)

/-- The point of the loop with the cosine `C` and the sine `S`. -/
def dotPoint (ε u C S : ℝ) : ℝ × ℝ × ℝ :=
  (smoothTransition (3 * u - 1) * (5 / 64 * C), -(S * dotWidth ε u C),
    (1 - smoothTransition (3 * u - 2)) * (1 / 4 - (1 / 4 + ε) * C - (S * dotStretch ε u C) ^ 2) +
      smoothTransition (3 * u - 2) * (1 / 2 - smoothTransition (C + 1 / 2)))

/-- The loop at the push `ε` and the stage `u`. -/
def dotLoop (ε u t : ℝ) : ℝ × ℝ × ℝ := dotPoint ε u (cos (2 * π * t)) (sin (2 * π * t))

/-- The direction along the rim, which becomes vertical as the loop tilts. -/
def frameDir (u : ℝ) : ℝ × ℝ × ℝ :=
  (1 - smoothTransition (3 * u - 1), 0, smoothTransition (3 * u - 1))

theorem periodic_dotLoop (ε u : ℝ) : Periodic (dotLoop ε u) 1 := fun t => by
  simp [dotLoop, mul_add, cos_add_two_pi, sin_add_two_pi]

theorem contDiff_frameDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ fun x => frameDir (b x) := by
  have h := smoothTransition.contDiff.comp ((hb.const_smul (3 : ℝ)).sub contDiff_const)
    (n := ∞) (g := smoothTransition) (f := fun x => (3 : ℝ) • b x - 1)
  simp only [smul_eq_mul] at h
  exact (contDiff_const.sub h).prodMk (contDiff_const.prodMk h)

theorem contDiff_dotLoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun x => dotLoop (a x) (b x) (c x) := by
  have hA := contDiff_meridianAmp
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  simp only [dotLoop, dotPoint, dotWidth, dotStretch]
  fun_prop

theorem dotStretch_pos {ε : ℝ} (hε : -1 < ε) (u C : ℝ) : 0 < dotStretch ε u C := by
  have h1 := smoothTransition.le_one (3 * u)
  have h2 : 0 < meridianAmp C * (1 + ε) := mul_pos (meridianAmp_pos C) (by linarith)
  rw [dotStretch]
  rcases (smoothTransition.nonneg (3 * u)).eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith

theorem dotWidth_pos {ε : ℝ} (hε : -1 < ε) (u C : ℝ) : 0 < dotWidth ε u C := by
  have h1 := smoothTransition.le_one (3 * u - 2)
  have h2 := dotStretch_pos hε u C
  rw [dotWidth]
  rcases (smoothTransition.nonneg (3 * u - 2)).eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [sq_nonneg C]

/-- In the last stage the first two are over. -/
theorem last_stage {u : ℝ} (h : smoothTransition (3 * u - 2) ≠ 0) :
    smoothTransition (3 * u) = 1 ∧ smoothTransition (3 * u - 1) = 1 := by
  have h' : 0 < 3 * u - 2 := not_le.1 fun hle => h (smoothTransition.zero_of_nonpos hle)
  exact ⟨smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)⟩

/-- The cosine and sine of a point of a loop, as a function of the point. -/
def dotInv (ε u : ℝ) (q : ℝ × ℝ × ℝ) : ℂ :=
  if smoothTransition (3 * u - 2) = 0 then
    Complex.equivRealProdCLM.symm ((1 / 4 - (q.2.2 + q.2.1 ^ 2)) / (1 / 4 + ε),
      -q.2.1 / dotWidth ε u ((1 / 4 - (q.2.2 + q.2.1 ^ 2)) / (1 / 4 + ε)))
  else Complex.equivRealProdCLM.symm (64 / 5 * q.1, -q.2.1 / dotWidth ε u (64 / 5 * q.1))

variable {ε : ℝ}

theorem differentiable_dotInv (hε : 0 ≤ ε) (u : ℝ) : Differentiable ℝ (dotInv ε u) := by
  have hA := contDiff_meridianAmp.differentiable (by simp)
  have hne : ∀ C, dotWidth ε u C ≠ 0 := fun C => (dotWidth_pos (by linarith) u C).ne'
  have hd : Differentiable ℝ (dotWidth ε u) := by
    unfold dotWidth dotStretch
    fun_prop
  have key : ∀ f : ℝ × ℝ × ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ fun q =>
      Complex.equivRealProdCLM.symm (f q, -q.2.1 / dotWidth ε u (f q)) := fun f hf => by
    have hden : Differentiable ℝ fun q => dotWidth ε u (f q) := hd.comp hf
    have hnum : Differentiable ℝ fun q : ℝ × ℝ × ℝ => -q.2.1 := by fun_prop
    simp only [div_eq_mul_inv]
    exact Complex.equivRealProdCLM.symm.differentiable.comp
      (hf.prodMk (hnum.fun_mul (hden.fun_inv fun q => hne (f q))))
  unfold dotInv
  split_ifs
  exacts [key _ (by fun_prop), key _ (by fun_prop)]

theorem hasDerivAt_dotLoop (ε u t : ℝ) :
    HasDerivAt (dotLoop ε u) (deriv (dotLoop ε u) t) t :=
  ((contDiff_dotLoop (a := fun _ => ε) (b := fun _ => u) contDiff_const contDiff_const
    contDiff_id).differentiable (by simp) t).hasDerivAt

theorem dotInv_dotLoop (hε : 0 ≤ ε) (u t : ℝ) : dotInv ε u (dotLoop ε u t) = unitLoop t := by
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  have hne : dotWidth ε u C ≠ 0 := (dotWidth_pos (by linarith) u C).ne'
  refine Complex.equivRealProdCLM.injective ?_
  rw [dotInv]
  split_ifs with h <;> rw [ContinuousLinearEquiv.apply_symm_apply] <;>
    refine Eq.trans ?_ (Prod.ext (unitLoop_re t) (unitLoop_im t) :
      Complex.equivRealProdCLM (unitLoop t) = (C, S)).symm <;>
    simp only [dotLoop, dotPoint]
  · have hw : dotWidth ε u C = dotStretch ε u C := by rw [dotWidth, h]; ring
    have e : (1 / 4 - ((1 - smoothTransition (3 * u - 2)) *
        (1 / 4 - (1 / 4 + ε) * C - (S * dotStretch ε u C) ^ 2) +
        smoothTransition (3 * u - 2) * (1 / 2 - smoothTransition (C + 1 / 2)) +
        (-(S * dotWidth ε u C)) ^ 2)) / (1 / 4 + ε) = C := by
      rw [h, hw]
      field_simp
      ring
    rw [e, neg_neg, mul_div_assoc, div_self hne, mul_one]
  · rw [(last_stage h).2, show 64 / 5 * (1 * (5 / 64 * C)) = C by ring, neg_neg, mul_div_assoc,
      div_self hne, mul_one]

/-- The loops are embedded. -/
theorem dotLoop_eq_imp (hε : 0 ≤ ε) {u s t : ℝ} (h : dotLoop ε u s = dotLoop ε u t) :
    ∃ k : ℤ, t = s + k :=
  RegularFunction.unitLoop_injective_mod (by rw [← dotInv_dotLoop hε u s, h, dotInv_dotLoop hε u t])

/-- The loops are immersed. -/
theorem deriv_dotLoop_ne_zero (hε : 0 ≤ ε) (u t : ℝ) : deriv (dotLoop ε u) t ≠ 0 := by
  intro h0
  have hd := (differentiable_dotInv hε u (dotLoop ε u t)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_dotLoop ε u t)
  rw [h0, map_zero] at hd
  have he := hd.unique ((RegularFunction.hasDerivAt_unitLoop t).congr_of_eventuallyEq
    (.of_forall fun s => dotInv_dotLoop hε u s))
  exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [RegularFunction.norm_unitLoop]; norm_num))
    (mul_ne_zero (Complex.ofReal_ne_zero.2 two_pi_pos.ne') Complex.I_ne_zero) he.symm

/-- Half the sine is at least the half width times the sine where the meridian is low. -/
theorem sq_sin_mul_meridianAmp_le {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (hε : 0 ≤ ε) (u : ℝ)
    (hC : 0 ≤ C) : (1 - C) / 4 ≤ (S * dotStretch ε u C) ^ 2 := by
  have hC1 : C ≤ 1 := by nlinarith [sq_nonneg S]
  have hA := meridianAmp_pos C
  have hpot := sq_sin_mul_meridianAmp h
  rw [potential_eq_self_of_le (by linarith)] at hpot
  rw [← hpot, mul_pow, mul_pow]
  rcases eq_or_ne S 0 with hS | hS
  · simp [hS]
  have hS2 : 0 < S ^ 2 := by positivity
  have hhalf : meridianAmp C ≤ 1 / 2 := by
    have h2 : S ^ 2 * meridianAmp C ^ 2 ≤ S ^ 2 * (1 / 2) ^ 2 := by
      rw [← mul_pow, hpot]
      nlinarith
    exact (pow_le_pow_iff_left₀ hA.le (by norm_num) two_ne_zero).1
      (le_of_mul_le_mul_left h2 hS2)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le ?_ 2) hS2.le
  rw [dotStretch]
  linarith [mul_nonneg (sub_nonneg.2 (smoothTransition.le_one (3 * u))) (mul_nonneg hA.le hε),
    mul_nonneg (smoothTransition.nonneg (3 * u)) (sub_nonneg.2 hhalf)]

/-- The loops miss the strip of the plane under the arch. -/
theorem dotLoop_off_ground (hε : 0 < ε) (u t : ℝ) :
    ¬((dotLoop ε u t).2.2 = 0 ∧ (dotLoop ε u t).2.1 ^ 2 < 1 / 16) := by
  simp only [dotLoop, dotPoint]
  have hCS : cos (2 * π * t) ^ 2 + sin (2 * π * t) ^ 2 = 1 := cos_sq_add_sin_sq _
  generalize cos (2 * π * t) = C at hCS
  generalize sin (2 * π * t) = S at hCS
  rintro ⟨hH, hq⟩
  rcases (smoothTransition.nonneg (3 * u - 2)).eq_or_lt with h0 | h0
  · -- before the last stage the loop is above the meridian where it is low
    simp only [dotWidth, ← h0, sub_zero, one_mul, zero_mul, add_zero, neg_sq] at hH hq
    have hC : 0 < C := by
      by_contra hC
      nlinarith [mul_nonpos_iff.2 (.inl ⟨(show (0 : ℝ) ≤ 1 / 4 + ε by linarith), not_lt.1 hC⟩)]
    linarith [sq_sin_mul_meridianAmp_le hCS hε.le u hC.le, mul_pos hε hC]
  · -- in the last stage the height has the sign opposite to the cosine
    have hst : dotStretch ε u C = 1 / 2 := by rw [dotStretch, (last_stage h0.ne').1]; ring
    have e : 1 / 4 - (1 / 4 + ε) * C - (S * (1 / 2)) ^ 2 = C * (C / 4 - 1 / 4 - ε) := by
      linear_combination (-1 / 4 : ℝ) * hCS
    rw [hst, e] at hH
    have hC1 : C ≤ 1 := by nlinarith [sq_nonneg S]
    have hs1 := sub_nonneg.2 (smoothTransition.le_one (3 * u - 2))
    have hK : C / 4 - 1 / 4 - ε < 0 := by linarith
    have hC : C = 0 := by
      rcases lt_trichotomy C 0 with hC | hC | hC
      · have h := smoothTransition_lt_half (x := C + 1 / 2) (by linarith)
        linarith [mul_nonneg hs1 (mul_pos_of_neg_of_neg hC hK).le,
          mul_pos h0 (show 0 < 1 / 2 - smoothTransition (C + 1 / 2) by linarith)]
      · exact hC
      · have h := smoothTransition_lt_half (x := 1 - (C + 1 / 2)) (by linarith)
        rw [smoothTransition_one_sub] at h
        linarith [mul_nonpos_of_nonneg_of_nonpos hs1 (mul_neg_of_pos_of_neg hC hK).le,
          mul_neg_of_pos_of_neg h0 (show 1 / 2 - smoothTransition (C + 1 / 2) < 0 by linarith)]
    have hw : 1 / 4 ≤ dotWidth ε u C := by
      rw [dotWidth, hst, hC]
      linarith [smoothTransition.le_one (3 * u - 2)]
    have hS : S ^ 2 = 1 := by rw [hC] at hCS; linarith
    rw [neg_sq, mul_pow, hS, one_mul] at hq
    linarith [pow_le_pow_left₀ (by norm_num) hw 2]

/-- The bounds on the loops, which stay below the arch. -/
theorem dotLoop_bounds (hε : 0 < ε) (hε' : ε ≤ 1 / 16) (u t : ℝ) :
    |(dotLoop ε u t).1| ≤ 5 / 64 ∧ |(dotLoop ε u t).2.1| < 1 ∧ |(dotLoop ε u t).2.2| < 4 ∧
      (dotLoop ε u t).2.2 + (dotLoop ε u t).2.1 ^ 2 < 1 := by
  simp only [dotLoop, dotPoint]
  have hdot := abs_dotOffset_le (2 * π * t)
  rw [dotOffset] at hdot
  have hCS : cos (2 * π * t) ^ 2 + sin (2 * π * t) ^ 2 = 1 := cos_sq_add_sin_sq _
  generalize cos (2 * π * t) = C at hCS hdot
  generalize sin (2 * π * t) = S at hCS hdot
  have hC : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg S])
  have hSS : |S| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg C])
  obtain ⟨hC0, hC1⟩ := abs_le.1 hC
  have hs0 := smoothTransition.nonneg (3 * u - 2)
  have hs1 := sub_nonneg.2 (smoothTransition.le_one (3 * u - 2))
  have hA := meridianAmp_pos C
  have hSA : |S| * meridianAmp C ≤ 3 / 4 := by
    have hple : potential 0 ((1 - C) / 4) ≤ (1 - C) / 4 :=
      mul_le_of_le_one_right (by linarith) (weight_le_one _)
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [mul_pow, sq_abs, ← mul_pow, sq_sin_mul_meridianAmp hCS]
    linarith
  have hσ1 := sub_nonneg.2 (smoothTransition.le_one (3 * u))
  set a := |S| * dotStretch ε u C with ha
  have haS : (S * dotStretch ε u C) ^ 2 = a ^ 2 := by rw [ha, mul_pow, mul_pow, sq_abs]
  have ha0 : 0 ≤ a := mul_nonneg (abs_nonneg S) (dotStretch_pos (by linarith) u C).le
  have ha1 : a ≤ 4 / 5 := by
    have hA' : |S| * (meridianAmp C * (1 + ε)) ≤ 4 / 5 := by
      rw [← mul_assoc]
      exact (mul_le_mul hSA (by linarith : 1 + ε ≤ 17 / 16) (by linarith) (by norm_num)).trans
        (by norm_num)
    rw [ha, dotStretch]
    linarith [mul_le_mul_of_nonneg_left hA' hσ1,
      mul_le_mul_of_nonneg_left hSS (smoothTransition.nonneg (3 * u)),
      smoothTransition.nonneg (3 * u)]
  set b := |S| * ((1 + 2 * C ^ 2) / 4) with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 3 / 8 := by
    rw [abs_mul, abs_of_pos (show 0 < 1 + 2 * C ^ 2 by positivity)] at hdot
    linarith
  have hW : |-(S * dotWidth ε u C)| = (1 - smoothTransition (3 * u - 2)) * a +
      smoothTransition (3 * u - 2) * b := by
    rw [abs_neg, abs_mul, abs_of_pos (dotWidth_pos (by linarith) u C), dotWidth, ha, hb]
    ring
  have hW2 : (-(S * dotWidth ε u C)) ^ 2 ≤ (1 - smoothTransition (3 * u - 2)) * a ^ 2 +
      smoothTransition (3 * u - 2) * b ^ 2 := by
    rw [← sq_abs, hW]
    nlinarith [mul_nonneg (mul_nonneg hs0 hs1) (sq_nonneg (a - b))]
  have ha2 : a ^ 2 ≤ 16 / 25 := (pow_le_pow_left₀ ha0 ha1 2).trans (by norm_num)
  have hb2 : b ^ 2 ≤ 9 / 64 := (pow_le_pow_left₀ hb0 hb1 2).trans (by norm_num)
  have hεC := abs_le.1 (show |(1 / 4 + ε) * C| ≤ 5 / 16 by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 + ε by linarith)]
    exact (mul_le_of_le_one_right (by linarith) hC).trans (by linarith))
  have hT0 := smoothTransition.nonneg (C + 1 / 2)
  have hT1 := smoothTransition.le_one (C + 1 / 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 5 / 64)]
    exact (mul_le_of_le_one_left (by positivity) (smoothTransition.le_one _)).trans
      (mul_le_of_le_one_right (by norm_num) hC)
  · rw [hW]
    linarith [mul_le_mul_of_nonneg_left ha1 hs1, mul_le_mul_of_nonneg_left hb1 hs0]
  · rw [haS, abs_lt]
    have hX : -2 ≤ 1 / 4 - (1 / 4 + ε) * C - a ^ 2 ∧ 1 / 4 - (1 / 4 + ε) * C - a ^ 2 ≤ 1 :=
      ⟨by linarith, by linarith [sq_nonneg a]⟩
    have hY : -2 ≤ 1 / 2 - smoothTransition (C + 1 / 2) ∧
        1 / 2 - smoothTransition (C + 1 / 2) ≤ 1 := ⟨by linarith, by linarith⟩
    constructor <;> linarith [mul_le_mul_of_nonneg_left hX.1 hs1,
      mul_le_mul_of_nonneg_left hX.2 hs1, mul_le_mul_of_nonneg_left hY.1 hs0,
      mul_le_mul_of_nonneg_left hY.2 hs0]
  · rw [haS]
    linarith [mul_le_mul_of_nonneg_left hb2 hs0,
      mul_le_mul_of_nonneg_left (show 1 / 4 - (1 / 4 + ε) * C ≤ 9 / 16 by linarith) hs1,
      mul_le_mul_of_nonneg_left (show 1 / 2 - smoothTransition (C + 1 / 2) ≤ 1 / 2 by linarith) hs0]

/-- Along the loops the direction carried along is not tangent. -/
theorem linearIndependent_dotLoop (hε : 0 ≤ ε) (u t : ℝ) :
    LinearIndependent ℝ ![deriv (dotLoop ε u) t, frameDir u] := by
  refine (LinearIndependent.pair_iff' (deriv_dotLoop_ne_zero hε u t)).2 fun c hc => ?_
  set C := cos (2 * π * t) with hC
  set S := sin (2 * π * t) with hS
  have hd := hasDerivAt_dotLoop ε u t
  obtain ⟨hx, hw, hh⟩ := hasDerivAt_components hd
  have hθ : HasDerivAt (fun s => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  simp only [dotLoop, dotPoint] at hx hw hh
  have ex : (deriv (dotLoop ε u) t).1 =
      smoothTransition (3 * u - 1) * (5 / 64 * (-S * (2 * π))) :=
    hx.unique ((hθ.cos.const_mul (5 / 64)).const_mul (smoothTransition (3 * u - 1)))
  have hne : frameDir u ≠ 0 := fun h => by
    have h1 : 1 - smoothTransition (3 * u - 1) = 0 := congrArg Prod.fst h
    have h2 : smoothTransition (3 * u - 1) = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    linarith
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [← hc, h0, zero_smul])
  obtain ⟨hc1, hc2, hc3⟩ : c * (deriv (dotLoop ε u) t).1 = (1 - smoothTransition (3 * u - 1)) ∧
      c * (deriv (dotLoop ε u) t).2.1 = 0 ∧
      c * (deriv (dotLoop ε u) t).2.2 = smoothTransition (3 * u - 1) :=
    ⟨congrArg Prod.fst hc, congrArg (fun q => q.2.1) hc, congrArg (fun q => q.2.2) hc⟩
  have hw0 : (deriv (dotLoop ε u) t).2.1 = 0 := (mul_eq_zero.1 hc2).resolve_left hc0
  have hwd : Differentiable ℝ fun x => dotWidth ε u (cos (2 * π * x)) := by
    have hA := contDiff_meridianAmp.differentiable (by simp)
    unfold dotWidth dotStretch
    fun_prop
  have ew := hw.unique ((hθ.sin.fun_mul (hwd t).hasDerivAt).fun_neg)
  have hCS : C ^ 2 + S ^ 2 = 1 := cos_sq_add_sin_sq _
  rcases (smoothTransition.nonneg (3 * u - 1)).eq_or_lt with h0 | h0
  · -- flat: only the direction along the rim
    rw [ex, ← h0] at hc1
    simp at hc1
  rcases (smoothTransition.le_one (3 * u - 1)).eq_or_lt with h1 | h1
  · -- upright: the sine would vanish, and then the cosine
    rw [ex, h1] at hc1
    have hS0 : S = 0 := by simpa [hc0, pi_ne_zero] using hc1
    rw [hw0] at ew
    simp only [← hC, ← hS, hS0, zero_mul, add_zero] at ew
    have hw' := dotWidth_pos (show (-1 : ℝ) < ε by linarith) u C
    have hC0 : C = 0 := by simpa [hw'.ne', pi_ne_zero] using ew
    rw [hC0, hS0] at hCS
    norm_num at hCS
  · -- tilting: the width is half the sine
    have hu : 0 < 3 * u - 1 := not_le.1 fun h => h0.ne' (smoothTransition.zero_of_nonpos h)
    have hu' : 3 * u - 2 ≤ 0 :=
      le_of_not_gt fun h => h1.ne (smoothTransition.one_of_one_le (by linarith))
    have hst : ∀ C', dotStretch ε u C' = 1 / 2 := fun C' => by
      rw [dotStretch, smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith)]; ring
    have hwi : ∀ C', dotWidth ε u C' = 1 / 2 := fun C' => by
      rw [dotWidth, hst, smoothTransition.zero_of_nonpos hu']; ring
    simp only [hwi] at hw
    have hC0 : C = 0 := by
      have e := (hw.unique ((hθ.sin.mul_const (1 / 2)).fun_neg)).symm.trans hw0
      simpa [pi_ne_zero, ← hC] using e
    simp only [hst, smoothTransition.zero_of_nonpos hu', sub_zero, one_mul, zero_mul,
      add_zero] at hh
    have eh := hh.unique (((hθ.cos.const_mul (1 / 4 + ε)).const_sub (1 / 4)).fun_sub
      ((hθ.sin.mul_const (1 / 2)).fun_pow 2))
    rw [ex] at hc1
    rw [eh, ← hC, ← hS, hC0] at hc3
    set r := smoothTransition (3 * u - 1)
    set z := c * (S * (2 * π))
    have f1 : z * (r * (5 / 64)) = -(1 - r) := by rw [← hc1]; ring
    have f3 : z * (1 / 4 + ε) = r := by rw [← hc3]; simp [z]; ring
    have hz : 0 < z := (pos_iff_pos_of_mul_pos (f3 ▸ h0)).2 (by linarith)
    nlinarith [mul_pos hz (mul_pos h0 (show (0 : ℝ) < 5 / 64 by norm_num))]

/-- The first loop at no push is the meridian backwards. -/
theorem dotLoop_zero_zero (t : ℝ) : dotLoop 0 0 t = meridianDisc (unitLoop (1 / 2 - t)) := by
  have h0 : ∀ x : ℝ, x ≤ 0 → smoothTransition x = 0 := fun _ => smoothTransition.zero_of_nonpos
  simp only [dotLoop, dotPoint, dotWidth, dotStretch, meridianAmp, meridianDisc, unitLoop_re,
    unitLoop_im, show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, cos_pi_sub, sin_pi_sub,
    h0 (3 * 0) (by norm_num), h0 (3 * 0 - 1) (by norm_num), h0 (3 * 0 - 2) (by norm_num),
    ← sub_eq_add_neg, zero_mul]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring_nf

section

variable {n : ℕ} (w : BraidWord (n + 1))

/-- The loops miss what is seen from above. -/
theorem not_isVisible_dotLoop (hε : 0 < ε) (hε' : ε ≤ 1 / 16) (k : Fin (codeWord w).length)
    (u t : ℝ) : ¬IsVisible w (handlePoint w k (dotLoop ε u t)) := fun h => by
  obtain ⟨hX, hW, -, hy⟩ := dotLoop_bounds hε hε' u t
  rcases (h.isShown rfl (by linarith)).ground_or_arch (hX.trans (by norm_num)) with ⟨h0, hq⟩ | hq
  · exact dotLoop_off_ground hε u t ⟨h0, by rwa [h0, zero_add] at hq⟩
  · linarith

/-- The last loop is the circle of the dot. -/
theorem handlePoint_dotLoop_one {N : ℕ} {σ : Fin N → Fin (codeWord w).length} (hσ : Injective σ)
    (i : Fin N) (t : ℝ) :
    handlePoint w (σ i) (dotLoop ε 1 t) = (charts w σ hσ).dot 0 i t := by
  have h1 : ∀ x : ℝ, 1 ≤ x → smoothTransition x = 1 := fun _ => smoothTransition.one_of_one_le
  have e : dotLoop ε 1 t = (5 / 8 * (dotShape 0 t).2, -(dotShape 0 t).1 / 4,
      1 / 2 - smoothTransition (cos (2 * π * t) + 1 / 2)) := by
    norm_num [dotLoop, dotPoint, dotWidth, dotStretch, dotShape, dotOffset, h1]
    constructor <;> ring
  rw [e]
  ext l
  fin_cases l
  · exact handlePoint_apply_of_ne_two w (σ i) _ _ _ 0 (i := 0) (by decide)
  · exact handlePoint_apply_of_ne_two w (σ i) _ _ _ 0 (i := 1) (by decide)
  · show handlePoint w (σ i) _ 2 = dotHeight (handleScale / 2) handleScale (2 * π * t)
    rw [apply_two_handlePoint, dotHeight]
    ring

/-- The differential of a handle point upwards. -/
theorem fderiv_handlePoint_up (k : Fin (codeWord w).length) (q : ℝ × ℝ × ℝ) (c : ℝ) :
    fderiv ℝ (handlePoint w k) q (0, 0, c) =
      (handleScale * c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hl : HasDerivAt (fun s : ℝ => q + s • ((0, 0, c) : ℝ × ℝ × ℝ)) (0, 0, c) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add q).congr_deriv (one_smul _ _)
  refine (((contDiff_handlePoint w k).differentiable (by simp)
    q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have he : ∀ s : ℝ, handlePoint w k (q + s • (0, 0, c)) =
      handlePoint w k q + (handleScale * c * s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro s
    obtain ⟨x, y, h⟩ := q
    ext l
    fin_cases l
    · simpa using handlePoint_apply_of_ne_two w k x y (h + s * c) h (i := 0) (by decide)
    · simpa using handlePoint_apply_of_ne_two w k x y (h + s * c) h (i := 1) (by decide)
    · simp [apply_two_handlePoint]
      ring
  exact (((((hasDerivAt_id' (0 : ℝ)).const_mul (handleScale * c)).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add _).congr_deriv
      (by rw [mul_one])).congr_of_eventuallyEq (.of_forall he)

/-- The directions in space along the loops are nowhere tangent. -/
theorem linearIndependent_handlePoint_dotLoop (hε : 0 < ε) (hε' : ε ≤ 1 / 16)
    (k : Fin (codeWord w).length) (u t : ℝ) :
    LinearIndependent ℝ ![deriv (fun s => handlePoint w k (dotLoop ε u s)) t,
      fderiv ℝ (handlePoint w k) (dotLoop ε u t) (frameDir u)] := by
  obtain ⟨hX, hW, hH, -⟩ := dotLoop_bounds hε hε' u t
  have hbox : dotLoop ε u t ∈ handleBox := by
    rw [abs_le] at hX
    rw [abs_lt] at hW hH
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hd := ((contDiff_handlePoint w k).differentiable (by simp)
    (dotLoop ε u t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dotLoop ε u t)
  have hder : deriv (fun s => handlePoint w k (dotLoop ε u s)) t =
      fderiv ℝ (handlePoint w k) (dotLoop ε u t) (deriv (dotLoop ε u) t) := hd.deriv
  rw [hder]
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1
    (linearIndependent_dotLoop hε.le u t) a b
    (injective_fderiv_handlePoint_of_mem w k hbox ?_)
  rwa [map_add, map_smul, map_smul, map_zero]

end

end HandleCalculus.Flat

end
