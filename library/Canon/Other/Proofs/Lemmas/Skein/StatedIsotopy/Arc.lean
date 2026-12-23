import Canon.Other.Proofs.Lemmas.Skein.Stated.Turnback

/-!
# The U-shaped arc is isotopic to the half circle

Over the half plane the straight line family between the U-shaped arc, traced backwards, and the
half circle is a family of tangles with the same signs at the higher and the lower end.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The first coordinate of the arc between the U-shaped arc and the half circle. -/
def bentX (σ t : ℝ) : ℝ := (1 - σ) * arcX (arcAngle (1 - t)) + σ * (sin (π * t) / 2)

/-- The second coordinate of that arc. -/
def bentY (σ t : ℝ) : ℝ := (1 - σ) * turnY (arcAngle (1 - t)) + σ * (-cos (π * t) / 2)

lemma contDiff_reverseAngle : ContDiff ℝ ∞ fun t => arcAngle (1 - t) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))

lemma contDiff_bentX (σ : ℝ) : ContDiff ℝ ∞ (bentX σ) :=
  (contDiff_const.mul (contDiff_arcX.comp contDiff_reverseAngle)).add
    (contDiff_const.mul ((contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2))

lemma contDiff_bentY (σ : ℝ) : ContDiff ℝ ∞ (bentY σ) :=
  (contDiff_const.mul (contDiff_turnY.comp contDiff_reverseAngle)).add
    (contDiff_const.mul ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg.div_const 2))

variable {σ : ℝ}

lemma convex_pos (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - σ) * a + σ * b := by
  rcases h₀.lt_or_eq with h | h
  · nlinarith [mul_pos h hb]
  · rw [← h]; linarith

lemma bentX_zero (σ : ℝ) : bentX σ 0 = 0 := by simp [bentX, arcAngle_one, arcX_end]

lemma bentX_one (σ : ℝ) : bentX σ 1 = 0 := by simp [bentX, arcAngle_zero, arcX_start]

lemma bentY_zero (σ : ℝ) : bentY σ 0 = -((1 - σ) / 4 + σ / 2) := by
  simp [bentY, arcAngle_one, turnY_end]; ring

lemma bentY_one (σ : ℝ) : bentY σ 1 = (1 - σ) / 4 + σ / 2 := by
  simp [bentY, arcAngle_zero, turnY_start]; ring

lemma bentX_pos (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < bentX σ t := by
  refine convex_pos h₀ h₁ (arcX_pos ?_ ?_)
    (div_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (by nlinarith [pi_pos, ht.2])) two_pos)
  all_goals simp only [arcAngle]; nlinarith [pi_pos, ht.1, ht.2]

lemma deriv_bentX (σ t : ℝ) : deriv (bentX σ) t =
    (1 - σ) * (deriv arcX (arcAngle (1 - t)) * -(5 * π / 3)) + σ * (cos (π * t) * π / 2) := by
  have ha : HasDerivAt (fun t => arcAngle (1 - t)) (-(5 * π / 3)) t :=
    ((((hasDerivAt_id' t).const_sub 1).const_mul (5 * π / 3)).const_add (π / 6)).congr_deriv
      (by ring)
  exact (((((contDiff_arcX.differentiable (by simp)) _).hasDerivAt.comp t ha).const_mul
    (1 - σ)).add ((((hasDerivAt_sin _).comp t ((hasDerivAt_id' t).const_mul π)).div_const
      2).const_mul σ)).deriv.trans (by ring)

lemma deriv_bentX_pos (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / 2) :
    0 < deriv (bentX σ) t := by
  rw [deriv_bentX]
  have hπ := pi_pos
  refine convex_pos h₀ h₁ (mul_pos_of_neg_of_neg (deriv_arcX_neg ?_ ?_) (by linarith))
    (div_pos (mul_pos (cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩) hπ) two_pos)
  all_goals simp only [arcAngle]; nlinarith

lemma deriv_bentX_neg (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {t : ℝ} (ht : 1 / 2 < t) (ht' : t ≤ 1) :
    deriv (bentX σ) t < 0 := by
  rw [deriv_bentX]
  have hπ := pi_pos
  have h := convex_pos h₀ h₁
    (mul_pos (deriv_arcX_pos (θ := arcAngle (1 - t))
      (by simp only [arcAngle]; nlinarith) (by simp only [arcAngle]; nlinarith))
      (show 0 < 5 * π / 3 by positivity))
    (div_pos (mul_pos (neg_pos.2 (cos_neg_of_pi_div_two_lt_of_lt (x := π * t) (by nlinarith)
      (by nlinarith))) hπ) two_pos)
  linarith

lemma bentY_sign (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t < 1 / 2 → bentY σ t < 0) ∧ (t = 1 / 2 → bentY σ t = 0) ∧
      (1 / 2 < t → 0 < bentY σ t) := by
  have hπ := pi_pos
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hs : sin (arcAngle (1 - t)) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := arcAngle (1 - t) - π)
        (by simp only [arcAngle]; nlinarith) (by simp only [arcAngle]; nlinarith [ht.1])
      rw [sin_sub_pi] at this
      linarith
    have := convex_pos h₀ h₁ (neg_pos.2 (turnWidth_neg (show 2 * sin (arcAngle (1 - t)) < 0 by
      linarith))) (div_pos (cos_pos_of_mem_Ioo (x := π * t)
        ⟨by nlinarith [ht.1], by nlinarith⟩) two_pos)
    simp only [bentY, turnY]
    linarith
  · subst h
    rw [bentY, show arcAngle (1 - 1 / 2) = π by simp [arcAngle]; ring, turnY, sin_pi, mul_zero,
      turnWidth_zero, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]
    simp
  · refine convex_pos h₀ h₁ (turnWidth_pos (mul_pos two_pos (sin_pos_of_pos_of_lt_pi ?_ ?_)))
      (div_pos (neg_pos.2 (cos_neg_of_pi_div_two_lt_of_lt (by nlinarith)
        (by nlinarith [ht.2]))) two_pos)
    all_goals simp only [arcAngle]; nlinarith [ht.2]

lemma isTangleBand_bent (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => fun t => verticalPoint (bentX σ t)
      (bentY σ t) (1 / 2 - (1 / 2 - σ / 4) * bentY σ t) (1 / 2)) := by
  have hπ := pi_pos
  refine isTangleBand_single (by norm_num) (contDiff_bentX σ) (contDiff_bentY σ)
    (contDiff_const.sub (contDiff_const.mul (contDiff_bentY σ))) (bentX_zero σ) (bentX_one σ)
    (fun t ht => bentX_pos h₀ h₁ ht) (fun t _ => ?_) ?_
    (deriv_bentX_pos h₀ h₁ le_rfl (by norm_num)).ne'
    (deriv_bentX_neg h₀ h₁ (by norm_num) le_rfl).ne (fun t ht => ?_)
    fun s hs t ht hx hy _ => ?_
  · have ha := abs_le.1 (abs_turnWidth_le (2 * sin (arcAngle (1 - t))))
    have hb : -(1 / 2) ≤ bentY σ t ∧ bentY σ t ≤ 1 / 2 := by
      simp only [bentY, turnY]
      constructor <;> nlinarith [neg_one_le_cos (π * t), cos_le_one (π * t)]
    constructor <;> nlinarith
  · rw [bentY_zero, bentY_one]
    intro e
    nlinarith
  · rcases lt_trichotomy t (1 / 2) with h | h | h
    · exact .inl (deriv_bentX_pos h₀ h₁ ht.1 h).ne'
    · subst h
      right
      have hA : HasDerivAt (fun t => arcAngle (1 - t)) (-(5 * π / 3)) (1 / 2) :=
        ((((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1).const_mul (5 * π / 3)).const_add
          (π / 6)).congr_deriv (by ring)
      have e : arcAngle (1 - 1 / 2) = π := by simp [arcAngle]; ring
      have hY : HasDerivAt turnY (cos π) (arcAngle (1 - 1 / 2)) := by
        rw [e]; exact hasDerivAt_turnY sin_pi
      have hd : HasDerivAt (bentY σ) ((1 - σ) * (5 * π / 3) + σ * (π / 2)) (1 / 2) :=
        (((hY.comp (1 / 2 : ℝ) hA).const_mul (1 - σ)).add
          ((((hasDerivAt_cos _).comp (1 / 2 : ℝ)
            ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul π)).neg.div_const 2).const_mul
              σ)).congr_deriv (by
          rw [cos_pi, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two]; ring)
      rw [hd.deriv]
      exact (convex_pos h₀ h₁ (show 0 < 5 * π / 3 by positivity) (half_pos hπ)).ne'
    · exact .inl (deriv_bentX_neg h₀ h₁ h ht.2).ne
  · obtain ⟨ns, zs, ps⟩ := bentY_sign h₀ h₁ hs
    obtain ⟨nt, zt, pt⟩ := bentY_sign h₀ h₁ ht
    have mono : StrictMonoOn (bentX σ) (Icc 0 (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_bentX σ).continuous.continuousOn
        fun x hx => by
          rw [interior_Icc] at hx
          exact deriv_bentX_pos h₀ h₁ hx.1.le hx.2
    have anti : StrictAntiOn (bentX σ) (Icc (1 / 2) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (contDiff_bentX σ).continuous.continuousOn
        fun x hx => by
          rw [interior_Icc] at hx
          exact deriv_bentX_neg h₀ h₁ hx.1 hx.2.le
    rcases lt_trichotomy s (1 / 2) with a | a | a <;>
      rcases lt_trichotomy t (1 / 2) with b | b | b <;>
      first
      | exact a.trans b.symm
      | exact mono.injOn ⟨hs.1, a.le⟩ ⟨ht.1, b.le⟩ hx
      | exact anti.injOn ⟨a.le, hs.2⟩ ⟨b.le, ht.2⟩ hx
      | linarith [ns a, zt b]
      | linarith [ns a, pt b]
      | linarith [zs a, nt b]
      | linarith [zs a, pt b]
      | linarith [ps a, nt b]
      | linarith [ps a, zt b]

/-- The U-shaped arc is isotopic to the half circle with the same signs. -/
theorem uStated_isIsotopic_capStated (ε ε' : ℤˣ) :
    (uStated ε ε').IsIsotopic (capStated ε ε') := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - smoothTransition p.1 :=
    contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)
  have h₀ : ∀ s : ℝ, 0 ≤ 1 - smoothTransition s := fun s => by
    linarith [smoothTransition.le_one s]
  have h₁ : ∀ s : ℝ, 1 - smoothTransition s ≤ 1 := fun s => by
    linarith [smoothTransition.nonneg s]
  let Ψ : ℝ × ℝ → FramedPoint (EuclideanHalfSpace 2) := fun p =>
    verticalPoint (bentX (1 - smoothTransition p.1) p.2) (bentY (1 - smoothTransition p.1) p.2)
      (1 / 2 - (1 / 2 - (1 - smoothTransition p.1) / 4) * bentY (1 - smoothTransition p.1) p.2)
      (1 / 2)
  refine .symm _ _ (.rel _ _ ⟨Equiv.refl _, fun _ => true, ⟨Equiv.refl _, fun i => i.elim0,
    fun i => i.elim0, fun _ => Ψ, fun i => i.elim0, fun _ => ?_, fun s => ?_, fun i => i.elim0,
    fun _ t _ => ?_, fun i => i.elim0, fun _ t _ => ?_⟩, fun i b => ?_⟩)
  · have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => bentX (1 - smoothTransition p.1) p.2 :=
      ((contDiff_const.sub hs).mul (contDiff_arcX.comp (contDiff_reverseAngle.comp
        contDiff_snd))).add (hs.mul
          ((contDiff_sin.comp (contDiff_const.mul contDiff_snd)).div_const 2))
    have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => bentY (1 - smoothTransition p.1) p.2 :=
      ((contDiff_const.sub hs).mul (contDiff_turnY.comp (contDiff_reverseAngle.comp
        contDiff_snd))).add (hs.mul
          ((contDiff_cos.comp (contDiff_const.mul contDiff_snd)).neg.div_const 2))
    refine contMDiffOn_verticalPoint _ hX.contDiffOn hY.contDiffOn
      (contDiff_const.sub ((contDiff_const.sub (hs.div_const 4)).mul hY)).contDiffOn
      fun p hp => ?_
    rcases eq_or_lt_of_le hp.2.1 with e | e
    · rw [← e, bentX_zero]
    rcases eq_or_lt_of_le hp.2.2 with e' | e'
    · rw [e', bentX_one]
    exact (bentX_pos (h₀ _) (h₁ _) ⟨e, e'⟩).le
  · exact Eq.mp (by congr 1; funext i; exact i.elim0) (isTangleBand_bent (h₀ s) (h₁ s))
  · show Ψ (0, t) = capBand t
    simp [Ψ, capBand, bentX, bentY]
    congr 1
    ring
  · show Ψ (1, t) = uBand (1 - t)
    simp [Ψ, uBand, bentX, bentY]
    congr 1
    ring
  · cases b <;> rfl

end Canon.Skein

end
