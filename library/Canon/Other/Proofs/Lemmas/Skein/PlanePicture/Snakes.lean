import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.States

/-!
# The two zigzag lines of the smoothings

When a crossing between two neighbouring strands is resolved in a state, one of the two results
contains a line that winds through the picture. The two such lines are written down, with unit
speed outside their turns, and then run through on the parameters of the cap with the same ends.

## Main definitions

* `Canon.Skein.PlanePicture.nestedPath`: the line from the nested state, to the left;
* `Canon.Skein.PlanePicture.pairsPath`: the line from the state of two pairs, in the middle.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

/-- One step from zero to one around zero. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (t + 1 / 2)

/-- A half turn of the height around zero. -/
def turn (t : ℝ) : ℝ := arch t + t

lemma step_eq (t : ℝ) : step t = shoulder t + 1 / 2 := by simp [step, shoulder]

lemma step_of_le {t : ℝ} (h : t ≤ -(1 / 2)) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma step_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma step_mem {t : ℝ} (h : |t| < 1 / 2) : step t ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.pos_of_pos (by linarith [(abs_lt.1 h).1]),
    Real.smoothTransition.lt_one_of_lt_one (by linarith [(abs_lt.1 h).2])⟩

lemma turn_of_le {t : ℝ} (h : t ≤ -(1 / 2)) : turn t = 0 := by
  rw [turn, arch_of_le (le_abs'.2 (.inl h)), abs_of_neg (by linarith), neg_add_cancel]

lemma turn_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : turn t = 2 * t := by
  rw [turn, arch_of_le (le_abs'.2 (.inr h)), abs_of_pos (by linarith)]; ring

lemma one_quarter_le_arch (u : ℝ) : 1 / 4 ≤ arch u := by
  rcases le_or_gt (1 / 4) |u| with h | h
  · exact h.trans (abs_le_arch u)
  · have h1 : 1 / 2 ≤ Real.smoothTransition (1 - 4 * u ^ 2) := by
      have h3 : 1 / 2 ≤ 1 - 4 * u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      exact smoothTransition_half ▸ Real.smoothTransition.monotone h3
    refine Real.le_sqrt_of_sq_le ?_
    rw [bend]
    nlinarith [sq_nonneg u]

lemma shoulder_neg (u : ℝ) : shoulder (-u) = -shoulder u := by
  have h : ∀ x : ℝ, Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := fun x => by
    have := (Real.smoothTransition.pos_denom x).ne'
    simp only [Real.smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - x))]
    field_simp
    ring
  rw [shoulder, shoulder, show -u + 1 / 2 = 1 - (u + 1 / 2) by ring, h]
  ring

lemma contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma contDiff_turn : ContDiff ℝ ∞ turn := contDiff_arch.add contDiff_id

lemma hasDerivAt_step (t : ℝ) : HasDerivAt step (deriv step t) t :=
  (contDiff_step.differentiable (by simp) t).hasDerivAt

lemma deriv_step_nonneg (t : ℝ) : 0 ≤ deriv step t :=
  (Real.smoothTransition.monotone.comp (monotone_id.add_const (1 / 2))).deriv_nonneg

lemma deriv_step_eq_zero {t : ℝ} (h : 1 / 2 ≤ |t|) : deriv step t = 0 := by
  rcases le_abs'.1 h with h' | h'
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
      rw [step_of_le h']; exact Real.smoothTransition.nonneg _)
  · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
      rw [step_of_ge h']; exact Real.smoothTransition.le_one _)

lemma deriv_step_pos {t : ℝ} (h : |t| < 1 / 2) : 0 < deriv step t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [show step = fun x => Real.smoothTransition (x + 1 / 2) from rfl, deriv_comp_add_const]
  exact deriv_smoothTransition_pos (by linarith) (by linarith)

lemma step_injOn {a b : ℝ} (ha : |a| < 1 / 2) (hb : |b| < 1 / 2) (h : step a = step b) : a = b := by
  have := strictMonoOn_shoulder.injOn ⟨(abs_lt.1 ha).1.le, (abs_lt.1 ha).2.le⟩
    ⟨(abs_lt.1 hb).1.le, (abs_lt.1 hb).2.le⟩ (show shoulder a = shoulder b by
      rw [step_eq, step_eq] at h; linarith)
  exact this

/-- The line of the nested state, with unit speed outside its three turns. -/
def nestedSnake (w : ℝ) : ℂ :=
  ⟨1 - step (w - 3) - step (w - 6) + 3 * step (w - 11),
    w - turn (w - 3) + turn (w - 6) - turn (w - 11)⟩

/-- The line of the state of two pairs, with unit speed outside its three turns. -/
def pairsSnake (w : ℝ) : ℂ :=
  ⟨-1 + step (w - 3) + step (w - 6) + step (w - 9),
    w - turn (w - 3) + turn (w - 6) - turn (w - 9)⟩

/-- The seven stretches of a zigzag with turns at `3`, `6` and `a`. -/
lemma snake_cases {a : ℝ} (ha : 7 ≤ a) (w : ℝ) :
    (w ≤ 5 / 2 ∧ step (w - 3) = 0 ∧ step (w - 6) = 0 ∧ step (w - a) = 0 ∧
        w - turn (w - 3) + turn (w - 6) - turn (w - a) = w) ∨
      (|w - 3| < 1 / 2 ∧ step (w - 6) = 0 ∧ step (w - a) = 0 ∧
        w - turn (w - 3) + turn (w - 6) - turn (w - a) = 3 - arch (w - 3)) ∨
      (7 / 2 ≤ w ∧ w ≤ 11 / 2 ∧ step (w - 3) = 1 ∧ step (w - 6) = 0 ∧ step (w - a) = 0 ∧
        w - turn (w - 3) + turn (w - 6) - turn (w - a) = 6 - w) ∨
      (|w - 6| < 1 / 2 ∧ step (w - 3) = 1 ∧ step (w - a) = 0 ∧
        w - turn (w - 3) + turn (w - 6) - turn (w - a) = arch (w - 6)) ∨
      (13 / 2 ≤ w ∧ w ≤ a - 1 / 2 ∧ step (w - 3) = 1 ∧ step (w - 6) = 1 ∧ step (w - a) = 0 ∧
        w - turn (w - 3) + turn (w - 6) - turn (w - a) = w - 6) ∨
      (|w - a| < 1 / 2 ∧ step (w - 3) = 1 ∧ step (w - 6) = 1 ∧
        w - turn (w - 3) + turn (w - 6) - turn (w - a) = a - 6 - arch (w - a)) ∨
      (a + 1 / 2 ≤ w ∧ step (w - 3) = 1 ∧ step (w - 6) = 1 ∧ step (w - a) = 1 ∧
        w - turn (w - 3) + turn (w - 6) - turn (w - a) = 2 * a - 6 - w) := by
  rcases le_or_gt w (5 / 2) with h1 | h1
  · refine .inl ⟨h1, ?_, ?_, ?_, ?_⟩ <;>
      simp only [step_of_le (show w - 3 ≤ -(1 / 2) by linarith),
        step_of_le (show w - 6 ≤ -(1 / 2)
            by linarith), step_of_le (show w - a ≤ -(1 / 2) by linarith),
        turn_of_le (show w - 3 ≤ -(1 / 2)
            by linarith), turn_of_le (show w - 6 ≤ -(1 / 2) by linarith),
        turn_of_le (show w - a ≤ -(1 / 2) by linarith), sub_zero, add_zero]
  rcases lt_or_ge w (7 / 2) with h2 | h2
  · refine .inr (.inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, step_of_le (by linarith),
      step_of_le (by linarith), ?_⟩)
    rw [turn_of_le (show w - 6 ≤ -(1 / 2) by linarith),
      turn_of_le (show w - a ≤ -(1 / 2) by linarith), turn]
    ring
  have s3 := step_of_ge (show 1 / 2 ≤ w - 3 by linarith)
  have t3 := turn_of_ge (show 1 / 2 ≤ w - 3 by linarith)
  rcases le_or_gt w (11 / 2) with h3 | h3
  · refine .inr (.inr (.inl ⟨h2, h3, s3, step_of_le (by linarith), step_of_le (by linarith), ?_⟩))
    rw [t3, turn_of_le (show w - 6 ≤ -(1 / 2) by linarith),
      turn_of_le (show w - a ≤ -(1 / 2) by linarith)]
    ring
  rcases lt_or_ge w (13 / 2) with h4 | h4
  · refine .inr (.inr (.inr (.inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, s3,
      step_of_le (by linarith), ?_⟩)))
    rw [t3, turn_of_le (show w - a ≤ -(1 / 2) by linarith), turn]
    ring
  have s6 := step_of_ge (show 1 / 2 ≤ w - 6 by linarith)
  have t6 := turn_of_ge (show 1 / 2 ≤ w - 6 by linarith)
  rcases le_or_gt w (a - 1 / 2) with h5 | h5
  · refine .inr (.inr (.inr (.inr (.inl ⟨h4, h5, s3, s6, step_of_le (by linarith), ?_⟩))))
    rw [t3, t6, turn_of_le (show w - a ≤ -(1 / 2) by linarith)]
    ring
  rcases lt_or_ge w (a + 1 / 2) with h6 | h6
  · refine .inr (.inr (.inr (.inr (.inr (.inl
      ⟨abs_lt.2 ⟨by linarith, by linarith⟩, s3, s6, ?_⟩)))))
    rw [t3, t6, turn]
    ring
  refine .inr (.inr (.inr (.inr (.inr (.inr ⟨h6, s3, s6, step_of_ge (by linarith), ?_⟩)))))
  rw [t3, t6, turn_of_ge (show 1 / 2 ≤ w - a by linarith)]
  ring

lemma nestedSnake_re (w : ℝ) :
    (nestedSnake w).re = 1 - step (w - 3) - step (w - 6) + 3 * step (w - 11) := rfl

lemma nestedSnake_im (w : ℝ) :
    (nestedSnake w).im = w - turn (w - 3) + turn (w - 6) - turn (w - 11) := rfl

lemma pairsSnake_re (w : ℝ) :
    (pairsSnake w).re = -1 + step (w - 3) + step (w - 6) + step (w - 9) := rfl

lemma pairsSnake_im (w : ℝ) :
    (pairsSnake w).im = w - turn (w - 3) + turn (w - 6) - turn (w - 9) := rfl

theorem injective_nestedSnake : Injective nestedSnake := fun u v e => by
  obtain ⟨ex, ez⟩ := Complex.ext_iff.1 e
  rw [nestedSnake_re, nestedSnake_re] at ex
  rw [nestedSnake_im, nestedSnake_im] at ez
  have := arch_pos (u - 6)
  have := arch_pos (v - 6)
  have := arch_pos (u - 3)
  have := arch_pos (v - 3)
  have := arch_pos (u - 11)
  have := arch_pos (v - 11)
  rcases snake_cases (a := 11) (by norm_num) u with
      ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases snake_cases (a := 11) (by norm_num) v with
      ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ |
      ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4, b5⟩
  all_goals (try have i1 := step_mem a1)
  all_goals (try have j1 := step_mem b1)
  all_goals (try have k1 := arch_lt_one a1)
  all_goals (try have l1 := arch_lt_one b1)
  all_goals simp only [*, Set.mem_Ioo] at *
  all_goals first
    | linarith
    | (have h := step_injOn a1 b1 (by linarith); linarith)

theorem injective_pairsSnake : Injective pairsSnake := fun u v e => by
  obtain ⟨ex, ez⟩ := Complex.ext_iff.1 e
  rw [pairsSnake_re, pairsSnake_re] at ex
  rw [pairsSnake_im, pairsSnake_im] at ez
  rcases snake_cases (a := 9) (by norm_num) u with
      ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases snake_cases (a := 9) (by norm_num) v with
      ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ |
      ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4, b5⟩
  all_goals (try have i1 := step_mem a1)
  all_goals (try have j1 := step_mem b1)
  all_goals simp only [*, Set.mem_Ioo] at *
  all_goals first
    | linarith
    | (have h := step_injOn a1 b1 (by linarith); linarith)

lemma contDiff_nestedSnake : ContDiff ℝ ∞ nestedSnake := by
  have h := fun a : ℝ => contDiff_step.comp (contDiff_id.sub (contDiff_const (c := a)))
  have h' := fun a : ℝ => contDiff_turn.comp (contDiff_id.sub (contDiff_const (c := a)))
  exact contDiff_mk (((contDiff_const.sub (h 3)).sub (h 6)).add (contDiff_const.mul (h 11)))
    (((contDiff_id.sub (h' 3)).add (h' 6)).sub (h' 11))

lemma contDiff_pairsSnake : ContDiff ℝ ∞ pairsSnake := by
  have h := fun a : ℝ => contDiff_step.comp (contDiff_id.sub (contDiff_const (c := a)))
  have h' := fun a : ℝ => contDiff_turn.comp (contDiff_id.sub (contDiff_const (c := a)))
  exact contDiff_mk (((contDiff_const.add (h 3)).add (h 6)).add (h 9))
    (((contDiff_id.sub (h' 3)).add (h' 6)).sub (h' 9))

lemma hasDerivAt_snake (x₀ k₃ k₆ k a w : ℝ) :
    HasDerivAt (fun w => (⟨x₀ + k₃ * step (w - 3) + k₆ * step (w - 6) + k * step (w - a),
        w - turn (w - 3) + turn (w - 6) - turn (w - a)⟩ : ℂ))
      ⟨k₃ * deriv step (w - 3) + k₆ * deriv step (w - 6) + k * deriv step (w - a),
        1 - deriv turn (w - 3) + deriv turn (w - 6) - deriv turn (w - a)⟩ w := by
  have hs := fun b : ℝ => (hasDerivAt_step (w - b)).comp_sub_const w b
  have ht := fun b : ℝ => ((contDiff_turn.differentiable (by simp)
    (w - b)).hasDerivAt).comp_sub_const w b
  exact hasDerivAt_mk (((((hs 3).const_mul k₃).const_add x₀).add ((hs 6).const_mul k₆)).add
    ((hs a).const_mul k)) ((((hasDerivAt_id w).sub (ht 3)).add (ht 6)).sub (ht a))

lemma deriv_turn {t : ℝ} (h : 1 / 2 ≤ |t|) : deriv turn t = t / |t| + 1 := by
  have hd : HasDerivAt turn (deriv arch t + 1) t :=
    (contDiff_arch.differentiable (by simp) t).hasDerivAt.add (hasDerivAt_id t)
  rw [hd.deriv, deriv_arch h, arch_of_le h]

/-- Outside its turns a zigzag is vertical with unit speed, and in a turn it is not vertical. -/
lemma deriv_snake_ne {x₀ k₃ k₆ k a w : ℝ} (ha : 7 ≤ a) (h₃ : k₃ ≠ 0) (h₆ : k₆ ≠ 0) (hk : k ≠ 0) :
    deriv (fun w => (⟨x₀ + k₃ * step (w - 3) + k₆ * step (w - 6) + k * step (w - a),
        w - turn (w - 3) + turn (w - 6) - turn (w - a)⟩ : ℂ)) w ≠ 0 := by
  rw [(hasDerivAt_snake x₀ k₃ k₆ k a w).deriv]
  intro h
  obtain ⟨hx, hz⟩ := Complex.ext_iff.1 h
  simp only [Complex.zero_re, Complex.zero_im] at hx hz
  by_cases h1 : |w - 3| < 1 / 2
  · rw [deriv_step_eq_zero (t := w - 6) (le_abs'.2 (.inl (by linarith [(abs_lt.1 h1).2]))),
      deriv_step_eq_zero (t := w - a) (le_abs'.2 (.inl (by linarith [(abs_lt.1 h1).2]))),
      mul_zero, mul_zero, add_zero, add_zero] at hx
    exact (deriv_step_pos h1).ne' ((mul_eq_zero.1 hx).resolve_left h₃)
  by_cases h2 : |w - 6| < 1 / 2
  · rw [deriv_step_eq_zero (le_of_not_gt h1),
      deriv_step_eq_zero (t := w - a) (le_abs'.2 (.inl (by linarith [(abs_lt.1 h2).2]))),
      mul_zero, mul_zero, zero_add, add_zero] at hx
    exact (deriv_step_pos h2).ne' ((mul_eq_zero.1 hx).resolve_left h₆)
  rw [deriv_step_eq_zero (le_of_not_gt h1), deriv_step_eq_zero (le_of_not_gt h2), mul_zero,
    mul_zero, zero_add, zero_add] at hx
  by_cases h3 : |w - a| < 1 / 2
  · exact (deriv_step_pos h3).ne' ((mul_eq_zero.1 hx).resolve_left hk)
  rw [not_lt] at h1 h2 h3
  rw [deriv_turn h1, deriv_turn h2, deriv_turn h3] at hz
  have sgn : ∀ {t : ℝ}, 1 / 2 ≤ |t| → t / |t| = if t < 0 then -1 else 1 := fun {t} ht => by
    split_ifs with h0
    · rw [abs_of_neg h0, div_neg, div_self h0.ne]
    · rw [abs_of_nonneg (not_lt.1 h0), div_self]
      rintro rfl; simp at ht; linarith
  rw [sgn h1, sgn h2, sgn h3] at hz
  split_ifs at hz <;> linarith

theorem deriv_nestedSnake_ne (w : ℝ) : deriv nestedSnake w ≠ 0 := by
  have e : nestedSnake = fun w => (⟨1 + -1 * step (w - 3) + -1 * step (w - 6) + 3 * step (w - 11),
      w - turn (w - 3) + turn (w - 6) - turn (w - 11)⟩ : ℂ) := funext fun w => by
    apply Complex.ext <;> simp [nestedSnake, sub_eq_add_neg]
  rw [e]
  exact deriv_snake_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem deriv_pairsSnake_ne (w : ℝ) : deriv pairsSnake w ≠ 0 := by
  have e : pairsSnake = fun w => (⟨-1 + 1 * step (w - 3) + 1 * step (w - 6) + 1 * step (w - 9),
      w - turn (w - 3) + turn (w - 6) - turn (w - 9)⟩ : ℂ) := funext fun w => by
    apply Complex.ext <;> simp [pairsSnake]
  rw [e]
  exact deriv_snake_ne (by norm_num) one_ne_zero one_ne_zero one_ne_zero

/-- A parameter of the nested zigzag that runs through all turns while `|u| < 1/2`. -/
def nestedTime (u : ℝ) : ℝ :=
  u + 2 + 31 / 4 * Real.smoothTransition (4 * u + 2) + 2 * Real.smoothTransition (4 * u + 1) +
    9 / 4 * Real.smoothTransition (4 * u)

/-- A parameter of the middle zigzag that runs through all turns while `|u| < 1/2`. -/
def pairsTime (u : ℝ) : ℝ := u + 2 + 8 * step u

/-- A line run through by a parameter, with the ends of a cap of height two. -/
def retimed (N : ℝ → ℂ) (φ : ℝ → ℝ) (u : ℝ) : ℂ :=
  N (φ u) + ((2 * plateau u - 2 : ℝ) : ℂ) * Complex.I

/-- The nested zigzag with the parameter and the ends of a cap. -/
def nestedPath : ℝ → ℂ := retimed nestedSnake nestedTime

/-- The middle zigzag with the parameter and the ends of a cap. -/
def pairsPath : ℝ → ℂ := retimed pairsSnake pairsTime

lemma retimed_of_le {N : ℝ → ℂ} {φ : ℝ → ℝ} {u : ℝ} (hu : |u| ≤ 1) :
    retimed N φ u = N (φ u) := by
  simp [retimed, plateau_of_le hu]

lemma contDiff_retimed {N : ℝ → ℂ} {φ : ℝ → ℝ} (hN : ContDiff ℝ ∞ N) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (retimed N φ) :=
  (hN.comp hφ).add ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_plateau).sub contDiff_const)).mul contDiff_const)

lemma contDiff_nestedTime : ContDiff ℝ ∞ nestedTime := by
  have h := fun b : ℝ => Real.smoothTransition.contDiff.comp (f := fun u : ℝ => 4 * u + b)
    (n := ∞) ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact (((contDiff_id.add contDiff_const).add (contDiff_const.mul (h 2))).add
    (contDiff_const.mul (h 1))).add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

lemma contDiff_pairsTime : ContDiff ℝ ∞ pairsTime :=
  (contDiff_id.add contDiff_const).add (contDiff_const.mul contDiff_step)

lemma nestedTime_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : nestedTime u = u + 2 := by
  simp [nestedTime, Real.smoothTransition.zero_of_nonpos (show 4 * u + 2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 4 * u + 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 4 * u ≤ 0 by linarith)]

lemma nestedTime_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : nestedTime u = u + 14 := by
  simp [nestedTime, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * u + 2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * u + 1 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * u by linarith)]
  ring

lemma nestedTime_values : nestedTime (-(1 / 4)) = 19 / 2 ∧ nestedTime 0 = 47 / 4 := by
  constructor <;> norm_num [nestedTime, Real.smoothTransition.zero_of_nonpos,
    Real.smoothTransition.one_of_one_le]

lemma strictMono_nestedTime : StrictMono nestedTime := fun a b h => by
  have hm := fun c : ℝ => Real.smoothTransition.monotone (show 4 * a + c ≤ 4 * b + c by linarith)
  have := hm 2
  have := hm 1
  have := Real.smoothTransition.monotone (show 4 * a ≤ 4 * b by linarith)
  simp only [nestedTime]
  linarith

lemma strictMono_pairsTime : StrictMono pairsTime := fun a b h => by
  have := Real.smoothTransition.monotone (show a + 1 / 2 ≤ b + 1 / 2 by linarith)
  simp only [pairsTime, step]
  linarith

lemma one_le_deriv_nestedTime (u : ℝ) : 1 ≤ deriv nestedTime u := by
  have hd := fun b : ℝ => ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (4 * u + b)).hasDerivAt.comp u (((hasDerivAt_id u).const_mul 4).add_const b)
  have hd0 := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (4 * u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul 4)
  have h : HasDerivAt nestedTime _ u := (((hasDerivAt_id u).add_const 2).add
    ((hd 2).const_mul (31 / 4))).add ((hd 1).const_mul 2) |>.add (hd0.const_mul (9 / 4))
  rw [h.deriv]
  have := fun x : ℝ => Real.smoothTransition.monotone.deriv_nonneg (x := x)
  linarith [this (4 * u + 2), this (4 * u + 1), this (4 * u)]

lemma one_le_deriv_pairsTime (u : ℝ) : 1 ≤ deriv pairsTime u := by
  have h : HasDerivAt pairsTime _ u :=
    ((hasDerivAt_id u).add_const 2).add ((hasDerivAt_step u).const_mul 8)
  rw [h.deriv]
  linarith [deriv_step_nonneg u]

theorem nestedPath_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : nestedPath u = cap (3 / 2) 1 2 u := by
  rcases le_abs'.1 h with h' | h'
  · have hs : ∀ b : ℝ, 3 ≤ b → step (u + 2 - b) = 0 ∧ turn (u + 2 - b) = 0 := fun b hb =>
      ⟨step_of_le (by linarith), turn_of_le (by linarith)⟩
    rw [nestedPath, retimed, nestedTime_of_le h']
    apply Complex.ext <;>
      simp [nestedSnake, hs 3
          (by norm_num), hs 6 (by norm_num), hs 11 (by norm_num), cap, shoulder_of_le h', arch_of_le
                h,
        abs_of_neg (show u < 0 by linarith)] <;> ring
  · have hs : ∀ b : ℝ, b ≤ 11 → step (u + 14 - b) = 1 ∧ turn (u + 14 - b) = 2 * (u + 14 - b) :=
      fun b hb => ⟨step_of_ge (by linarith), turn_of_ge (by linarith)⟩
    rw [nestedPath, retimed, nestedTime_of_ge h']
    apply Complex.ext <;>
      simp [nestedSnake, hs 3
          (by norm_num), hs 6 (by norm_num), hs 11 (by norm_num), cap, shoulder_of_ge h', arch_of_le
                h,
        abs_of_pos (show 0 < u by linarith)] <;> ring

theorem pairsPath_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : pairsPath u = cap (1 / 2) 3 2 u := by
  rcases le_abs'.1 h with h' | h'
  · have hs : ∀ b : ℝ, 3 ≤ b → step (u + 2 - b) = 0 ∧ turn (u + 2 - b) = 0 := fun b hb =>
      ⟨step_of_le (by linarith), turn_of_le (by linarith)⟩
    rw [pairsPath, retimed, pairsTime, step_of_le h', mul_zero, add_zero]
    apply Complex.ext <;>
      simp [pairsSnake, hs 3
          (by norm_num), hs 6 (by norm_num), hs 9 (by norm_num), cap, shoulder_of_le h', arch_of_le
                h,
        abs_of_neg (show u < 0 by linarith)] <;> ring
  · have hs : ∀ b : ℝ, b ≤ 9 → step (u + 10 - b) = 1 ∧ turn (u + 10 - b) = 2 * (u + 10 - b) :=
      fun b hb => ⟨step_of_ge (by linarith), turn_of_ge (by linarith)⟩
    rw [pairsPath, retimed, pairsTime, step_of_ge h', show u + 2 + 8 * 1 = u + 10 by ring]
    apply Complex.ext <;>
      simp [pairsSnake, hs 3
          (by norm_num), hs 6 (by norm_num), hs 9 (by norm_num), cap, shoulder_of_ge h', arch_of_le
                h,
        abs_of_pos (show 0 < u by linarith)] <;> ring

/-- Retimed by an increasing parameter, a line without double points or stops has none, if beyond
the middle it is a cap. -/
theorem retimed_embedded {N : ℝ → ℂ} {φ : ℝ → ℝ} {c k : ℝ} (hk : 0 < k) (hN : ContDiff ℝ ∞ N)
    (hφ : ContDiff ℝ ∞ φ) (hinj : Injective N) (hd : ∀ w, deriv N w ≠ 0) (hmono : StrictMono φ)
    (hd' : ∀ u, 1 ≤ deriv φ u) (heq : ∀ u, 1 / 2 ≤ |u| → retimed N φ u = cap c k 2 u)
    (havoid : ∀ u, |u| < 1 / 2 → (retimed N φ u).re = c + k / 2 ∨
      (retimed N φ u).re = c - k / 2 → 3 / 2 < (retimed N φ u).im) :
    Injective (retimed N φ) ∧ ∀ u, deriv (retimed N φ) u ≠ 0 := by
  refine ⟨?_, fun u => ?_⟩
  · have key : ∀ u v, |u| < 1 / 2 → 1 / 2 ≤ |v| → retimed N φ u ≠ retimed N φ v := by
      intro u v hu hv e
      have hre : (retimed N φ u).re = c + k / 2 ∨ (retimed N φ u).re = c - k / 2 := by
        rw [e, heq v hv]
        rcases le_abs'.1 hv with h | h
        exacts [.inr (cap_re_of_le h), .inl (cap_re_of_ge h)]
      have h := havoid u hu hre
      rw [e, heq v hv, (cap_side hv).2] at h
      linarith [show plateau v ≤ 1 from Real.smoothTransition.le_one _]
    intro u v e
    rcases lt_or_ge |u| (1 / 2) with hu | hu <;> rcases lt_or_ge |v| (1 / 2) with hv | hv
    · rw [retimed_of_le (by linarith), retimed_of_le (by linarith)] at e
      exact hmono.injective (hinj e)
    · exact absurd e (key u v hu hv)
    · exact absurd e.symm (key v u hv hu)
    · rw [heq u hu, heq v hv] at e
      exact injective_cap hk (by norm_num) e
  · rcases lt_or_ge |u| 1 with hu | hu
    · have hev : retimed N φ =ᶠ[nhds u] fun x => N (φ x) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with x hx
        exact retimed_of_le (le_of_lt hx)
      have h := ((hN.differentiable (by simp) (φ u)).hasDerivAt.scomp u
        (hφ.differentiable (by simp) u).hasDerivAt).deriv
      rw [hev.deriv_eq]
      simp only [comp_def] at h
      rw [h]
      exact smul_ne_zero (by linarith [hd' u]) (hd _)
    · have hev : retimed N φ =ᶠ[nhds u] cap c k 2 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (show (1 / 2 : ℝ) < |u| by linarith)] with x hx
        exact heq x (le_of_lt hx)
      rw [hev.deriv_eq]
      exact deriv_cap_ne hk (by norm_num) u

end Canon.Skein.PlanePicture

end
