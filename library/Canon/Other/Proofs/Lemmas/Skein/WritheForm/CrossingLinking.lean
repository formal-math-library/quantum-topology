import Canon.Other.Proofs.Lemmas.Knot.LinkingEmbedding
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The linking of the two strands of a crossing

In the cube of a crossing the upper strand closes up along the floor to a loop in the plane of the
upper strand, run through in its direction above. A loop that runs in the direction of the lower
strand at a small height and closes up far above links it once positively.
-/

noncomputable section

open Set
open scoped Real ContDiff Matrix

namespace Canon.Skein.WritheForm

/-- The loop over the middle of the upper strand and back along the floor. -/
def spanLoop (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  modelPoint (-(3 / 4) * Real.cos (2 * π * t)) 0
    (bend ((3 / 4 * Real.cos (2 * π * t)) ^ 2) *
      Real.smoothTransition (2 * Real.sin (2 * π * t)))

/-- The loop along the lower strand at height `ε`, closed up above. -/
def lineLoop (ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  modelPoint 0 (Real.sin (2 * π * t)) (ε + Real.smoothTransition (-2 * Real.cos (2 * π * t)))

lemma contDiff_modelPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f g h : X → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun x => modelPoint (f x) (g x) (h x) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simpa

lemma bend_zero : bend 0 = 1 / 16 := by
  simp [bend, Real.smoothTransition.one_of_one_le]

lemma contDiff_spanLoop : ContDiff ℝ ∞ spanLoop := by
  unfold spanLoop
  refine contDiff_modelPoint (by fun_prop) contDiff_const
    ((contDiff_bend.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma contDiff_lineLoop (ε : ℝ) : ContDiff ℝ ∞ (lineLoop ε) :=
  contDiff_modelPoint contDiff_const (by fun_prop)
    (contDiff_const.add (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma periodic_spanLoop : Function.Periodic spanLoop 1 := fun t => by
  simp [spanLoop, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma periodic_lineLoop (ε : ℝ) : Function.Periodic (lineLoop ε) 1 := fun t => by
  simp [lineLoop, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma areDisjointLoops_spanLoop {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 16) :
    AreDisjointLoops spanLoop (lineLoop ε) where
  contDiff_left := contDiff_spanLoop.of_le (by simp)
  contDiff_right := (contDiff_lineLoop ε).of_le (by simp)
  periodic_left := periodic_spanLoop
  periodic_right := periodic_lineLoop ε
  apply_ne s t e := by
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp [spanLoop, lineLoop] at e0 e1 e2
    rw [e0, mul_zero, zero_pow two_ne_zero, bend_zero] at e2
    have hs := Real.sin_sq_add_cos_sq (2 * π * s)
    have ht := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [e0] at hs
    rw [← e1] at ht
    rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * s) ^ 2 = 1) with hsin | hsin
    · rw [hsin, Real.smoothTransition.one_of_one_le (by norm_num)] at e2
      rcases sq_eq_one_iff.1 (by linarith : Real.cos (2 * π * t) ^ 2 = 1) with hc | hc <;>
        norm_num [hc, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
          at e2 <;> linarith
    · rw [hsin, Real.smoothTransition.zero_of_nonpos (by norm_num)] at e2
      linarith [Real.smoothTransition.nonneg (-(2 * Real.cos (2 * π * t)))]

/-- The shear that turns the plane of the two loops towards the eye. -/
def shear : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => modelPoint (p 0) (p 2 + p 1) (-p 1)
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [mul_add] }

lemma shear_apply (p : EuclideanSpace ℝ (Fin 3)) :
    shear p = modelPoint (p 0) (p 2 + p 1) (-p 1) :=
  rfl

/-- The two loops of a crossing link once positively. -/
theorem gaussLinkingIntegral_spanLoop {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 16) :
    gaussLinkingIntegral spanLoop (lineLoop ε) = 1 := by
  have hd := areDisjointLoops_spanLoop h0 h1
  have hdet : 0 < (Matrix.of fun i j => shear (EuclideanSpace.single j 1) i).det := by
    simp [Matrix.det_fin_three, shear_apply]
  rw [← gaussLinkingIntegral_comp_linear hd shear hdet]
  have hinj : Function.Injective shear := fun p q e => by
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp [shear_apply] at e0 e1 e2
    ext i
    fin_cases i <;> simp <;> linarith
  have hT : AreDisjointLoops (fun t => shear (spanLoop t)) fun t => shear (lineLoop ε t) :=
    ⟨shear.contDiff.comp hd.contDiff_left, shear.contDiff.comp hd.contDiff_right,
      hd.periodic_left.comp shear, hd.periodic_right.comp shear,
      fun s t e => hd.apply_ne s t (hinj e)⟩
  set y₀ := 1 / 16 - ε
  have hy0 : 0 < y₀ := by simp only [y₀]; linarith
  have hy1 : y₀ < 1 / 16 := by simp only [y₀]; linarith
  set u₀ := Real.arcsin y₀ / (2 * π)
  have hu : 2 * π * u₀ = Real.arcsin y₀ := by simp only [u₀]; field_simp
  have hsin : Real.sin (2 * π * u₀) = y₀ := by
    rw [hu, Real.sin_arcsin (by linarith) (by linarith)]
  have hcos : 7 / 8 < Real.cos (2 * π * u₀) := by
    rw [hu, Real.cos_arcsin]
    refine (Real.lt_sqrt (by norm_num)).2 ?_
    nlinarith
  -- the only passage of the line below the span
  have hcross : ∀ a b, shear (spanLoop a) 0 = shear (lineLoop ε b) 0 →
      shear (spanLoop a) 1 = shear (lineLoop ε b) 1 →
      shear (lineLoop ε b) 2 < shear (spanLoop a) 2 →
      (∃ k : ℤ, a = 1 / 4 + k) ∧ ∃ k : ℤ, b = u₀ + k := by
    intro a b e0 e1 e2
    simp [shear_apply, spanLoop, lineLoop] at e0 e1 e2
    rw [e0, mul_zero, zero_pow two_ne_zero, bend_zero] at e1
    have hs := Real.sin_sq_add_cos_sq (2 * π * a)
    rw [e0] at hs
    have hn := Real.smoothTransition.nonneg (-(2 * Real.cos (2 * π * b)))
    rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * a) ^ 2 = 1) with ha | ha
    · rw [ha, Real.smoothTransition.one_of_one_le (by norm_num)] at e1
      have hb := Real.sin_sq_add_cos_sq (2 * π * b)
      have hbc : 0 < Real.cos (2 * π * b) := by
        by_contra hle
        have : Real.cos (2 * π * b) ≤ -(1 / 2) := by nlinarith
        rw [Real.smoothTransition.one_of_one_le (show 1 ≤ -(2 * Real.cos (2 * π * b)) by linarith)]
          at e1
        linarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at e1
      have hby : Real.sin (2 * π * b) = y₀ := by simp only [y₀]; linarith
      have hbc' : Real.cos (2 * π * b) = Real.cos (2 * π * u₀) := by
        have := Real.sin_sq_add_cos_sq (2 * π * u₀)
        rw [hsin] at this
        rw [hby] at hb
        rcases sq_eq_sq_iff_eq_or_eq_neg.1
          (show Real.cos (2 * π * b) ^ 2 = Real.cos (2 * π * u₀) ^ 2 by linarith) with h | h
        · exact h
        · linarith
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj (θ := 2 * π * a) (ψ := π / 2) (by simp [e0]) (by simp [ha]))
        exact ⟨k, by apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity); linarith⟩
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj hbc' (hby.trans hsin.symm))
        exact ⟨k, by apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity); linarith⟩
    · rw [ha, Real.smoothTransition.zero_of_nonpos (by norm_num)] at e1
      linarith
  have hq : 2 * π * (1 / 4) = π / 2 := by ring
  have hspan : spanLoop (1 / 4) = modelPoint 0 0 (1 / 16) := by
    rw [spanLoop, hq, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_zero,
      zero_pow two_ne_zero, bend_zero, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  have hline : lineLoop ε u₀ = modelPoint 0 y₀ ε := by
    rw [lineLoop, hsin, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  have hx : shear (spanLoop (1 / 4)) 0 = shear (lineLoop ε u₀) 0 ∧
      shear (spanLoop (1 / 4)) 1 = shear (lineLoop ε u₀) 1 ∧
      shear (lineLoop ε u₀) 2 < shear (spanLoop (1 / 4)) 2 := by
    simp only [hspan, hline, shear_apply, modelPoint_zero, modelPoint_one, modelPoint_two]
    exact ⟨trivial, by simp only [y₀]; ring, by linarith⟩
  have hder : ∀ (η : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t d : ℝ),
      Differentiable ℝ η → HasDerivAt (fun u => η u i) d t → deriv η t i = d :=
    fun η i t d hη hd' => ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hη t).hasDerivAt).unique hd'
  have hg0 : deriv (fun t => shear (spanLoop t)) (1 / 4) 0 = 3 * π / 2 := by
    refine hder _ 0 _ _ (hT.contDiff_left.differentiable one_ne_zero) ?_
    simp only [shear_apply, modelPoint_zero, spanLoop]
    refine ((((hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * π)).cos).const_mul
      (-(3 / 4))).congr_deriv ?_
    simp only [id, hq, Real.sin_pi_div_two]
    ring
  have hd0 : deriv (fun t => shear (lineLoop ε t)) u₀ 0 = 0 := by
    refine hder _ 0 _ _ (hT.contDiff_right.differentiable one_ne_zero) ?_
    simpa [shear_apply, lineLoop] using hasDerivAt_const u₀ (0 : ℝ)
  have hd1 : deriv (fun t => shear (lineLoop ε t)) u₀ 1 =
      2 * π * Real.cos (2 * π * u₀) := by
    refine hder _ 1 _ _ (hT.contDiff_right.differentiable one_ne_zero) ?_
    have hev : (fun t => shear (lineLoop ε t) 1) =ᶠ[nhds u₀]
        fun t => ε + Real.sin (2 * π * t) := by
      filter_upwards [(show Continuous fun t : ℝ => Real.cos (2 * π * t) by fun_prop).continuousAt
        |>.eventually_const_lt (show 0 < Real.cos (2 * π * u₀) by linarith)] with t ht
      simp [shear_apply, lineLoop,
        Real.smoothTransition.zero_of_nonpos (show -(2 * Real.cos (2 * π * t)) ≤ 0 by linarith)]
    refine (((((hasDerivAt_id u₀).const_mul (2 * π)).sin).const_add ε).congr_deriv ?_
      ).congr_of_eventuallyEq hev
    simp
    ring
  have hplus : 0 < Link.planeCross
      (deriv (fun t => shear (spanLoop t)) (1 / 4) 0, deriv (fun t => shear (spanLoop t)) (1 / 4) 1)
      (deriv (fun t => shear (lineLoop ε t)) u₀ 0, deriv (fun t => shear (lineLoop ε t)) u₀ 1) := by
    simp only [Link.planeCross, hg0, hd0, hd1]
    have := Real.pi_pos
    nlinarith [mul_pos this this]
  have hu01 : u₀ ∈ Ico (0 : ℝ) 1 := by
    have := Real.arcsin_nonneg.2 hy0.le
    have := Real.arcsin_le_pi_div_two y₀
    have := Real.pi_pos
    exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩
  have hlk := linkingNumber_eq_sum_underSign hT (ι := Unit) (fun _ => 1 / 4) (fun _ => u₀)
    (fun _ => hu01) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨hx.1, hx.2.1⟩) (fun _ => hx.2.2)
    (fun _ a e0 e1 => (hcross a u₀ e0 e1 (by
      have : shear (spanLoop a) 2 = shear (spanLoop (1 / 4)) 2 := by simp [shear_apply, spanLoop]
      rw [this]; exact hx.2.2)).1)
    (fun a b e0 e1 e2 => ⟨(), (hcross a b e0 e1 e2).2⟩) (fun _ => hplus.ne')
  rw [Finset.sum_const, if_pos hplus] at hlk
  rw [← linkingNumber_cast hT, hlk]
  simp

end Canon.Skein.WritheForm

end
