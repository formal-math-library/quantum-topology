import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianShadow
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.TopCurves

/-!
# The meridian loop beside cores in the thickened disc

Beside cores of radii close to that of the right puncture the meridian loop of the top level has a
regular shadow with no crossing on the arcs of the disc. It winds once round the left puncture and
meets the ray at most three times and the segment at most twice, so with the cores it lies in the
span of the monomials with these bounds.

## Main definitions

* `Canon.PretzelTwoThree.IsNearRadii`: radii of cores that cross the loop only where the absolute
  value of its sine is close to three quarters.
* `Canon.PretzelTwoThree.meridianLink`: the link of the cores and the loop.

## Main results

* `Canon.PretzelTwoThree.exists_isNearRadii`
* `Canon.PretzelTwoThree.mk_map_union_meridianLink_isFramingMultiple`
* `Canon.PretzelTwoThree.mk_meridianLink_mem_span`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff
open Canon.Skein Canon.Skein.TwicePuncturedDisc

namespace Canon.PretzelTwoThree

variable {m : ℕ} {c : Fin m → ℝ}

lemma meridianRadius_mem (t : ℝ) : meridianRadius t ∈ Ioo (0 : ℝ) 1 := shadowRadius_mem _

lemma meridianRadius_add_int (t : ℝ) (k : ℤ) : meridianRadius (t + k) = meridianRadius t := by
  rw [meridianRadius, meridianRadius, meridianWave_add_int]

theorem topDiscPoint_meridianLoop (t : ℝ) : topDiscPoint (meridianLoop t) =
    (annulusPoint (meridianTurn t) (meridianRadius t), shadowHeight (meridianWave t)) := by
  rw [topDiscPoint_eq]
  simp only [meridianLoop, add_sub_cancel_right, annulusPoint, annulusCoord, neg_mul,
    meridianRadius, shadowRadius, shadowHeight]

/-- The loop misses the right puncture. -/
lemma meridianTurn_avoids (t : ℝ) (h : meridianRadius t = 4 / 5) (k : ℤ) :
    meridianTurn t ≠ 1 / 2 + k := fun e => by
  have hf := topDiscPoint_mem (isLevelLoop_meridianLoop.free t)
  rw [topDiscPoint_meridianLoop] at hf
  refine (mem_twicePuncturedDisc.1 hf.1).2.1 ?_
  rw [h, e, annulusPoint, annulusCoord,
    show ((2 * π * (1 / 2 + k) : ℝ) : ℂ) * Complex.I =
      π * Complex.I + k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one, discCoordInv]
  norm_num

/-- The loop winds once. -/
theorem isAnnulusLoop_meridian : IsAnnulusLoop meridianTurn meridianRadius 1 where
  continuous := contDiff_meridianTurn.continuous
  continuous_radius := contDiff_meridianRadius.continuous
  add_one t := by simpa using meridianTurn_add_int t 1
  periodic t := by simpa using meridianRadius_add_int t 1
  radius_mem := meridianRadius_mem
  avoids := meridianTurn_avoids

/-! ### Radii near that of the right puncture -/

/-- Radii of cores that cross the loop only where the absolute value of its sine is within
`1 / 100` of three quarters, and differs from it. -/
def IsNearRadii (c : Fin m → ℝ) : Prop :=
  IsCoreRadii c ∧ ∀ i t, meridianRadius t = c i →
    |(|sin (2 * π * t)|) - 3 / 4| < 1 / 100 ∧ |sin (2 * π * t)| ≠ 3 / 4

lemma cos_two_pi_mul_wave_lt {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 3 / 2) :
    (cos (2 * π * (-1 / 2 + τ / 3)) < 0 ↔ τ < 3 / 4) ∧
      (0 < cos (2 * π * (-1 / 2 + τ / 3)) ↔ 3 / 4 < τ) := by
  rw [show 2 * π * (-1 / 2 + τ / 3) = 2 * π * τ / 3 - π by ring, cos_sub_pi, neg_lt_zero,
    neg_pos, ← cos_pi_div_two]
  have hmem : 2 * π * τ / 3 ∈ Icc 0 π := ⟨by positivity, by nlinarith [pi_pos]⟩
  have hhalf : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  rw [strictAntiOn_cos.lt_iff_gt hhalf hmem, strictAntiOn_cos.lt_iff_gt hmem hhalf]
  constructor <;> constructor <;> intro h <;> nlinarith [pi_pos]

/-- The radius is inside that of the right puncture where the sine exceeds three quarters. -/
lemma meridianRadius_sides (t : ℝ) :
    (meridianRadius t < 4 / 5 ↔ 3 / 4 < |sin (2 * π * t)|) ∧
      (4 / 5 < meridianRadius t ↔ |sin (2 * π * t)| < 3 / 4) := by
  have h := cos_two_pi_mul_wave_lt (abs_nonneg _) ((abs_sin_le_one (2 * π * t)).trans
    (by norm_num : (1 : ℝ) ≤ 3 / 2))
  have e : cos (2 * π * meridianWave t) = cos (2 * π * (-1 / 2 + |sin (2 * π * t)| / 3)) := by
    rcases abs_choice (sin (2 * π * t)) with e | e <;> rw [e, meridianWave]
    rw [show 2 * π * (-1 / 2 + -sin (2 * π * t) / 3) =
      -(2 * π * (-1 / 2 + sin (2 * π * t) / 3)) + (-1 : ℤ) * (2 * π) by
        push_cast; ring, cos_add_int_mul_two_pi, cos_neg]
  rw [meridianRadius, shadowRadius_lt_iff, lt_shadowRadius_iff, e]
  exact ⟨h.2, h.1⟩

/-- There are such radii, any numbers on either side of the right puncture. -/
theorem exists_isNearRadii (k l : ℕ) : ∃ c : Fin (k + l) → ℝ, IsNearRadii c ∧
    (Finset.univ.filter fun i => c i < 4 / 5).card = k ∧
    (Finset.univ.filter fun i => 4 / 5 < c i).card = l := by
  let ρ : ℝ → ℝ := fun τ => shadowRadius (-1 / 2 + τ / 3)
  have hρ : Continuous ρ := contDiff_shadowRadius.continuous.comp (by fun_prop)
  have h0 : ρ (3 / 4) = 4 / 5 := shadowRadius_eq_iff.2 (by
    rw [show 2 * π * (-1 / 2 + 3 / 4 / 3) = -(π / 2) by ring, cos_neg, cos_pi_div_two])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hρ.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (show ρ (3 / 4) ∈ Ioo (2 / 3 : ℝ) (8 / 9) by rw [h0]; norm_num)))
  set ε := min δ (1 / 100)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hε' : ε ≤ 1 / 100 := min_le_right _ _
  let τ : Fin (k + l) → ℝ := Fin.append (fun i => 3 / 4 + ε / ((i : ℕ) + 2))
    fun i => 3 / 4 - ε / ((i : ℕ) + 2)
  have hd : ∀ i : ℕ, 0 < ε / ((i : ℝ) + 2) ∧ ε / ((i : ℝ) + 2) < ε := fun i =>
    ⟨by positivity, by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  have hτ : ∀ i, |τ i - 3 / 4| < ε ∧ τ i ≠ 3 / 4 := fun i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [τ, Fin.append_left, add_sub_cancel_left, abs_of_pos (hd i).1]
      exact ⟨(hd i).2, by linarith [(hd i).1]⟩
    | right i =>
      simp only [τ, Fin.append_right, sub_sub_cancel_left, abs_neg, abs_of_pos (hd i).1]
      exact ⟨(hd i).2, by linarith [(hd i).1]⟩
  have hI : ∀ i, τ i ∈ Icc (0 : ℝ) (3 / 2) := fun i =>
    ⟨by linarith [(abs_lt.1 (hτ i).1).1], by linarith [(abs_lt.1 (hτ i).1).2]⟩
  have hlt : ∀ i, (ρ (τ i) < 4 / 5 ↔ 3 / 4 < τ i) ∧ (4 / 5 < ρ (τ i) ↔ τ i < 3 / 4) := fun i =>
    ⟨shadowRadius_lt_iff.trans (cos_two_pi_mul_wave_lt (hI i).1 (hI i).2).2,
      lt_shadowRadius_iff.trans (cos_two_pi_mul_wave_lt (hI i).1 (hI i).2).1⟩
  have hinj : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → ρ x = ρ y → x = y :=
    fun {x y} hx hy e => by
    obtain ⟨j, hj | hj⟩ := exists_int_of_shadowRadius_eq e
    · have h1 : j < 1 := by exact_mod_cast (show (j : ℝ) < 1 by linarith [hx.1, hy.2])
      have h2 : -1 < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith [hy.1, hx.2])
      obtain rfl : j = 0 := by omega
      simp at hj
      linarith
    · have h1 : j < 0 := by exact_mod_cast (show (j : ℝ) < 0 by linarith [hx.2, hy.2])
      have h2 : -2 < j := by exact_mod_cast (show (-2 : ℝ) < j by linarith [hx.1, hy.1])
      obtain rfl : j = -1 := by omega
      push_cast at hj
      linarith [hx.1, hy.1]
  have hI1 : ∀ i, τ i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨(hI i).1, by linarith [(abs_lt.1 (hτ i).1).2]⟩
  have hτinj : Injective τ := fun i j e => by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [τ, Fin.append_left, add_right_inj] at e
        rw [div_eq_div_iff (by positivity) (by positivity)] at e
        have : ((i : ℕ) : ℝ) = (j : ℕ) := by
          have := mul_left_cancel₀ hε.ne' e
          linarith
        rw [Fin.val_inj.1 (Nat.cast_injective this)]
      | right j =>
        simp only [τ, Fin.append_left, Fin.append_right] at e
        linarith [(hd i).1, (hd j).1]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [τ, Fin.append_left, Fin.append_right] at e
        linarith [(hd i).1, (hd j).1]
      | right j =>
        simp only [τ, Fin.append_right, sub_right_inj] at e
        rw [div_eq_div_iff (by positivity) (by positivity)] at e
        have : ((i : ℕ) : ℝ) = (j : ℕ) := by
          have := mul_left_cancel₀ hε.ne' e
          linarith
        rw [Fin.val_inj.1 (Nat.cast_injective this)]
  refine ⟨fun i => ρ (τ i), ⟨⟨fun i j e => hτinj (hinj (hI1 i) (hI1 j) e), fun i => hball ?_,
    fun i e => ?_⟩, fun i t e => ?_⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    exact (hτ i).1.trans_le (min_le_left _ _)
  · exact (hτ i).2 (hinj (hI1 i) ⟨by norm_num, by norm_num⟩ (e.trans h0.symm))
  · have h : |sin (2 * π * t)| = τ i := by
      refine hinj ⟨abs_nonneg _, abs_sin_le_one _⟩ (hI1 i) (.trans ?_ e)
      rcases abs_choice (sin (2 * π * t)) with h | h <;> simp only [ρ, meridianRadius, h]
      · rfl
      · rw [meridianWave, show -1 / 2 + -sin (2 * π * t) / 3 =
          -(-1 / 2 + sin (2 * π * t) / 3) - 1 by ring, shadowRadius_periodic.sub_eq,
          shadowRadius_neg]
    rw [h]
    exact ⟨(hτ i).1.trans_le hε', (hτ i).2⟩
  all_goals rw [Finset.card_filter, Fin.sum_univ_add]
  · have h1 : ∀ i, ρ (τ (Fin.castAdd l i)) < 4 / 5 := fun i => (hlt _).1.2 (by
      simp only [τ, Fin.append_left]; linarith [(hd i).1])
    have h2 : ∀ i, ¬ρ (τ (Fin.natAdd k i)) < 4 / 5 := fun i => (hlt _).1.not.2 (by
      simp only [τ, Fin.append_right]; linarith [(hd i).1])
    simp [h1, h2, -Finset.sum_boole]
  · have h1 : ∀ i, ¬4 / 5 < ρ (τ (Fin.castAdd l i)) := fun i => (hlt _).2.not.2 (by
      simp only [τ, Fin.append_left]; linarith [(hd i).1])
    have h2 : ∀ i, 4 / 5 < ρ (τ (Fin.natAdd k i)) := fun i => (hlt _).2.2 (by
      simp only [τ, Fin.append_right]; linarith [(hd i).1])
    simp [h1, h2, -Finset.sum_boole]

/-- Near three quarters the sine is no half turn away from the angles `0` and `5 / 12`. -/
lemma two_mul_add_sin_ne {t x : ℝ} (hx : x = 0 ∨ x = 5 / 12)
    (hb : |(|sin (2 * π * t)|) - 3 / 4| < 1 / 100) (i : ℤ) :
    2 * (t + sin (2 * π * t) - x) ≠ i := fun e => by
  obtain ⟨b₁, b₂⟩ := abs_lt.1 hb
  set σ := sin (2 * π * t) with hσ
  -- the angle differs from a quarter turn by a small one
  obtain ⟨y, hy, he⟩ : ∃ y, |y| ≤ 11 / 120 + 1 / 100 ∧ |σ| = |cos (2 * π * y)| := by
    have key : ∀ (j : ℤ) (y : ℝ), t = y + 1 / 4 + (j : ℝ) / 2 → |σ| = |cos (2 * π * y)| := by
      intro j y ht
      rw [hσ, ht, show 2 * π * (y + 1 / 4 + (j : ℝ) / 2) = 2 * π * y + π / 2 + j * π by ring,
        sin_add_int_mul_pi, sin_add_pi_div_two, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
        one_mul]
    rcases abs_choice σ with h | h <;> rw [h] at b₁ b₂ <;> rcases hx with rfl | rfl
    · exact ⟨-(σ - 3 / 4), by rw [abs_le]; constructor <;> linarith,
        key (i - 2) _ (by push_cast; linarith)⟩
    · exact ⟨-1 / 12 - (σ - 3 / 4), by rw [abs_le]; constructor <;> linarith,
        key (i - 1) _ (by push_cast; linarith)⟩
    · exact ⟨-(σ + 3 / 4), by rw [abs_le]; constructor <;> linarith,
        key (i + 1) _ (by push_cast; linarith)⟩
    · exact ⟨-1 / 12 - (σ + 3 / 4), by rw [abs_le]; constructor <;> linarith,
        key (i + 2) _ (by push_cast; linarith)⟩
  have hπ : |2 * π * y| ≤ 3 / 5 + 1 / 20 := by
    rw [abs_mul, abs_of_pos two_pi_pos]
    nlinarith [pi_lt_d2, abs_nonneg y, pi_pos]
  have hc := one_sub_sq_div_two_le_cos (x := 2 * π * y)
  have hc' : (2 * π * y) ^ 2 ≤ (3 / 5 + 1 / 20) ^ 2 := sq_le_sq' (abs_le.1 hπ).1 (abs_le.1 hπ).2
  rw [abs_of_pos (show 0 < cos (2 * π * y) by nlinarith)] at he
  nlinarith

/-- Where the sine is near three quarters the loop is off the radial lines of the arcs and has no
double point. -/
lemma meridian_near {t : ℝ} (hb : |(|sin (2 * π * t)|) - 3 / 4| < 1 / 100)
    (hne : |sin (2 * π * t)| ≠ 3 / 4) :
    (∀ i : ℤ, 2 * meridianTurn t ≠ i) ∧ ∀ s, meridianRadius s = meridianRadius t →
      (∃ j : ℤ, meridianTurn s = meridianTurn t + j) → ∃ k : ℤ, t = s + k := by
  refine ⟨fun i e => two_mul_add_sin_ne (.inr rfl) hb i (by rw [meridianTurn] at e; linarith),
    fun s hs ⟨j, hj⟩ => ?_⟩
  simp only [meridianTurn] at hj
  rcases meridianRadius_eq_iff_sin.1 hs with e | e
  · exact ⟨-j, by push_cast; rw [e] at hj; linarith⟩
  exfalso
  have e' : sin (2 * π * s) = sin (-(2 * π * t)) := by rw [sin_neg]; exact e
  obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 e'
  · -- the reflected time
    have hst : s = -t + ((-k : ℤ) : ℝ) := by push_cast; field_simp at hk ⊢; nlinarith [pi_pos, hk]
    refine two_mul_add_sin_ne (.inl rfl) hb (-k - j) ?_
    rw [hst] at e hj
    rw [e] at hj
    push_cast at hj ⊢
    linarith
  · have hst : s = t + 1 / 2 + (k : ℝ) := by field_simp at hk ⊢; nlinarith [pi_pos, hk]
    rw [hst] at e hj
    rw [e] at hj
    have h4 : 4 * sin (2 * π * t) = ((2 * (k - j) + 1 : ℤ) : ℝ) := by push_cast; linarith
    obtain ⟨b₁, b₂⟩ := abs_lt.1 hb
    rcases abs_choice (sin (2 * π * t)) with h | h <;> rw [h] at b₁ b₂ hne
    · have h1 : 2 * (k - j) + 1 < 4 := by
        exact_mod_cast (show ((2 * (k - j) + 1 : ℤ) : ℝ) < (4 : ℤ) by push_cast at h4 ⊢; linarith)
      have h2 : 2 < 2 * (k - j) + 1 := by
        exact_mod_cast (show ((2 : ℤ) : ℝ) < ((2 * (k - j) + 1 : ℤ) : ℝ) by
          push_cast at h4 ⊢; linarith)
      obtain rfl : k = j + 1 := by omega
      push_cast at h4
      exact hne (by linarith)
    · have h1 : -4 < 2 * (k - j) + 1 := by
        exact_mod_cast (show ((-4 : ℤ) : ℝ) < ((2 * (k - j) + 1 : ℤ) : ℝ) by
          push_cast at h4 ⊢; linarith)
      have h2 : 2 * (k - j) + 1 < -2 := by
        exact_mod_cast (show ((2 * (k - j) + 1 : ℤ) : ℝ) < (-2 : ℤ) by
          push_cast at h4 ⊢; linarith)
      obtain rfl : k = j - 2 := by omega
      push_cast at h4
      exact hne (by linarith)

/-! ### The link -/

/-- The coordinates of the cores and of the loop, the loop last. -/
def meridianCoord (c : Fin m → ℝ) : Fin (m + 1) → ℝ → ℝ × ℝ :=
  Fin.snoc (coreCoord c) fun t => annulusPoint (meridianTurn t) (meridianRadius t)

/-- The heights of the cores and of the loop. -/
def meridianLevels (m : ℕ) : Fin (m + 1) → ℝ → ℝ :=
  Fin.snoc (fun _ _ => 1 / 2) fun t => shadowHeight (meridianWave t)

@[simp] lemma meridianCoord_castSucc (i : Fin m) :
    meridianCoord c i.castSucc = coreCoord c i :=
  Fin.snoc_castSucc _ _ i

@[simp] lemma meridianCoord_last : meridianCoord c (Fin.last m) =
    fun t => annulusPoint (meridianTurn t) (meridianRadius t) :=
  Fin.snoc_last _ _

@[simp] lemma meridianLevels_castSucc (i : Fin m) :
    meridianLevels m i.castSucc = fun _ => 1 / 2 :=
  Fin.snoc_castSucc (α := fun _ => ℝ → ℝ) _ _ i

@[simp] lemma meridianLevels_last :
    meridianLevels m (Fin.last m) = fun t => shadowHeight (meridianWave t) :=
  Fin.snoc_last (α := fun _ => ℝ → ℝ) _ _

/-- Two points of the loop over one point are one point or a crossing. -/
lemma meridian_eq_or_crossing {s t : ℝ}
    (e : annulusPoint (meridianTurn s) (meridianRadius s) =
      annulusPoint (meridianTurn t) (meridianRadius t)) :
    (∃ k : ℤ, t = s + k) ∨ sin (2 * π * s) = -sin (2 * π * t) ∧
      (deriv meridianTurn s * deriv meridianRadius t -
          deriv meridianTurn t * deriv meridianRadius s ≠ 0 ∧
        ∀ i : ℤ, 2 * meridianTurn s ≠ i) := by
  obtain ⟨hρ, j, hj⟩ := (annulusPoint_eq_iff (meridianRadius_mem s) (meridianRadius_mem t)).1 e
  rcases meridian_double hρ (j := -j) (by push_cast; linarith) with h | h
  · exact .inl h
  rcases meridianRadius_eq_iff_sin.1 hρ with h' | h'
  · exact .inl ⟨j, by simp only [meridianTurn, h'] at hj; linarith⟩
  · exact .inr ⟨h', h⟩

variable (hc : IsNearRadii c)
include hc

lemma radius_eq_of_core_meridian {i : Fin m} {s t : ℝ}
    (e : coreCoord c i s = annulusPoint (meridianTurn t) (meridianRadius t)) :
    meridianRadius t = c i :=
  ((annulusPoint_eq_iff (hc.1.mem_unit i) (meridianRadius_mem t)).1 e).1.symm

/-- Where a core crosses the loop the sine is not zero. -/
lemma sin_ne_zero_of_core {i : Fin m} {t : ℝ} (e : meridianRadius t = c i) :
    sin (2 * π * t) ≠ 0 ∧ cos (2 * π * t) ≠ 0 := by
  obtain ⟨h, -⟩ := hc.2 i t e
  obtain ⟨b₁, b₂⟩ := abs_lt.1 h
  constructor <;> intro h0
  · rw [h0, abs_zero] at b₁
    norm_num at b₁
  · have h1 := sin_sq_add_cos_sq (2 * π * t)
    rw [h0] at h1
    nlinarith [sq_abs (sin (2 * π * t)), abs_nonneg (sin (2 * π * t))]

theorem isDiscLink_meridianCoord : IsDiscLink (meridianCoord c) (meridianLevels m) := by
  have hcore := hc.1.isDiscLink
  have hkey : ∀ (i : Fin m) (s t : ℝ),
      coreCoord c i s = annulusPoint (meridianTurn t) (meridianRadius t) →
      1 / 2 ≠ shadowHeight (meridianWave t) := fun i s t e ez =>
    (sin_ne_zero_of_core hc (radius_eq_of_core_meridian hc e)).1
      (sin_meridianWave_eq_zero_iff.1 (shadowHeight_eq_half_iff.1 ez.symm))
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_,
    fun i j s t e ez => ?_, fun i t => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      simpa using (contDiff_annulusPoint contDiff_meridianTurn contDiff_meridianRadius
        meridianRadius_mem)
    | cast i => simpa using hcore.smooth i
  · cases i using Fin.lastCases with
    | last =>
      rw [meridianLevels_last]
      exact contDiff_shadowHeight.comp contDiff_meridianWave
    | cast i => simpa using hcore.smooth_height i
  · cases i using Fin.lastCases with
    | last => simpa using annulusPoint_mem (meridianRadius_mem t) (meridianTurn_avoids t)
    | cast i => simpa using hcore.mem i t
  · cases i using Fin.lastCases with
    | last => simpa using shadowHeight_mem (meridianWave t)
    | cast i => simpa using hcore.height_mem i t
  · cases i using Fin.lastCases with
    | last =>
      simp only [meridianCoord_last]
      exact (annulusPoint_eq_iff (meridianRadius_mem _) (meridianRadius_mem t)).2
        ⟨isAnnulusLoop_meridian.periodic t, -1, by
          rw [isAnnulusLoop_meridian.add_one]; simp⟩
    | cast i => simpa using hcore.periodic i t
  · cases i using Fin.lastCases with
    | last => simp [isCrossGraph_meridianWave.periodic t]
    | cast i => simp
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [meridianCoord_last, meridianLevels_last] at e ez
        refine ⟨rfl, (meridian_eq_or_crossing e).elim id fun ⟨hσ, _⟩ => ?_⟩
        have hs := shadowHeight_eq_iff.1 ez
        rw [sin_meridianWave_eq, sin_meridianWave_eq, neg_inj, hσ, mul_neg, neg_div, sin_neg] at hs
        have h0 : sin (2 * π * t) = 0 := sin_meridianWave_eq_zero_iff.1 (by
          rw [sin_meridianWave_eq]; linarith)
        rw [h0, neg_zero] at hσ
        obtain ⟨-, l, hl⟩ :=
          (annulusPoint_eq_iff (meridianRadius_mem s) (meridianRadius_mem t)).1 e
        exact ⟨l, by simp only [meridianTurn, hσ, h0] at hl; linarith⟩
      | cast j =>
        simp only [meridianCoord_last, meridianCoord_castSucc, meridianLevels_last,
          meridianLevels_castSucc] at e ez
        exact absurd ez.symm (hkey j t s e.symm)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [meridianCoord_last, meridianCoord_castSucc, meridianLevels_last,
          meridianLevels_castSucc] at e ez
        exact absurd ez (hkey i s t e)
      | cast j =>
        simp only [meridianCoord_castSucc] at e
        obtain ⟨rfl, hk⟩ := hcore.injective i j s t e rfl
        exact ⟨rfl, hk⟩
  · cases i using Fin.lastCases with
    | last =>
      simp only [meridianCoord_last]
      refine deriv_annulusPoint_ne_zero (hasDerivAt_meridianTurn t)
        ((contDiff_meridianRadius.differentiable (by simp)) t).hasDerivAt (meridianRadius_mem t) ?_
      by_cases hU : 1 + 2 * π * cos (2 * π * t) = 0
      · refine .inr (deriv_meridianRadius_ne_zero (fun h0 => ?_) fun h0 => ?_)
        · have h1 := sin_sq_add_cos_sq (2 * π * t)
          rw [h0] at h1
          rcases sq_eq_one_iff.1 (show cos (2 * π * t) ^ 2 = 1 by linarith) with a | a <;>
            rw [a] at hU <;> linarith [two_le_pi]
        · rw [h0] at hU
          linarith
      · exact .inl hU
    | cast i => simpa using hcore.immersion i t

/-- The cores with the loop, framed vertically. -/
def meridianLink : FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  discLink 1 one_ne_zero (isDiscLink_meridianCoord hc)

lemma curve_meridianLink_castSucc (i : Fin m) (t : ℝ) :
    (meridianLink hc).curve (Fin.castSucc i) t = (coreLink hc.1).curve i t := by
  show (toDisc _, Skein.Torus.toHeight _) = (toDisc _, Skein.Torus.toHeight _)
  simp

lemma curve_meridianLink_last (t : ℝ) :
    (meridianLink hc).curve (Fin.last m) t = spaceToDisc (topDiscPoint (meridianLoop t)) := by
  show (toDisc _, Skein.Torus.toHeight _) = _
  rw [topDiscPoint_meridianLoop]
  simp [spaceToDisc]

/-- The link goes to the union of the image of the cores and the straight band on the loop, up to a
power of `-A³`. -/
theorem mk_map_union_meridianLink_isFramingMultiple {n : ℤ}
    {ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hν : IsStraightBand n ν (levelCurve (18 / 100) meridianLoop))
    (hd : Disjoint ((coreLink hc.1).map (contMDiff_handlebodyEmbedding n)
      (injective_handlebodyEmbedding n)
      (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).image ν.image)
    {R : Type*} [CommRing R] (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A
        (((coreLink hc.1).map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
          (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).union ν hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A
        ((meridianLink hc).map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
          (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv)) :=
  mk_map_union_isFramingMultiple isLevelLoop_meridianLoop.free (D := meridianLink hc)
    (D₀ := coreLink hc.1) finSumFinEquiv (curve_meridianLink_castSucc hc)
    (curve_meridianLink_last hc) hν hd A

theorem isRegularShadow_meridianLink :
    (meridianLink hc).IsRegularShadow 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc) := by
  have hr := fun t => ((contDiff_meridianRadius.differentiable (by simp)) t).hasDerivAt
  have hcs : ∀ (i : Fin m) (s t : ℝ),
      coreCoord c i s = annulusPoint (meridianTurn t) (meridianRadius t) →
      LinearIndependent ℝ ![deriv (coreCoord c i) s,
        deriv (fun t => annulusPoint (meridianTurn t) (meridianRadius t)) t] := fun i s t e => by
    obtain ⟨h1, h2⟩ := sin_ne_zero_of_core hc (radius_eq_of_core_meridian hc e)
    refine linearIndependent_deriv_annulusPoint (hasDerivAt_id s) (hasDerivAt_const s (c i))
      (hc.1.mem_unit i) (hasDerivAt_meridianTurn t) (hr t) e (meridianRadius_mem t) ?_
    rw [one_mul, mul_zero, sub_zero]
    exact deriv_meridianRadius_ne_zero h1 h2
  have hlev : ∀ {x y : ℝ}, (∃ l : ℤ, y = x + l) →
      shadowHeight (meridianWave x) = shadowHeight (meridianWave y) :=
    fun {x y} ⟨l, hl⟩ => by rw [hl, meridianWave_add_int]
  have hcore : ∀ {i : Fin m} {x y z : ℝ},
      coreCoord c i x = annulusPoint (meridianTurn y) (meridianRadius y) →
      annulusPoint (meridianTurn y) (meridianRadius y) =
        annulusPoint (meridianTurn z) (meridianRadius z) →
      shadowHeight (meridianWave y) = shadowHeight (meridianWave z) := fun {i x y z} e₁ e₂ => by
    obtain ⟨hb, hne⟩ := hc.2 i y (radius_eq_of_core_meridian hc e₁)
    obtain ⟨hρ, j, hj⟩ :=
      (annulusPoint_eq_iff (meridianRadius_mem y) (meridianRadius_mem z)).1 e₂
    exact (hlev ((meridian_near hb hne).2 z hρ.symm ⟨j, hj⟩)).symm
  refine isRegularShadow_discLink one_ne_zero _ (fun i j s t e hne => ?_)
    fun i j k r s t e e' => ?_
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [meridianCoord_last, meridianLevels_last] at e hne ⊢
        rcases meridian_eq_or_crossing e with h | ⟨-, hd, -⟩
        · exact absurd (hlev h) hne
        · refine linearIndependent_deriv_annulusPoint
            (hasDerivAt_meridianTurn s).differentiableAt.hasDerivAt (hr s) (meridianRadius_mem s)
            (hasDerivAt_meridianTurn t).differentiableAt.hasDerivAt (hr t) e
            (meridianRadius_mem t) hd
      | cast j =>
        simp only [meridianCoord_last, meridianCoord_castSucc] at e ⊢
        exact LinearIndependent.pair_symm_iff.1 (hcs j t s e.symm)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [meridianCoord_last, meridianCoord_castSucc] at e ⊢
        exact hcs i s t e
      | cast j =>
        simp only [meridianLevels_castSucc, ne_eq, not_true_eq_false] at hne
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        cases k using Fin.lastCases with
        | last =>
          simp only [meridianCoord_last, meridianLevels_last] at e e' ⊢
          rcases meridian_eq_or_crossing e with h | ⟨h₁, -⟩
          · exact .inl (hlev h)
          rcases meridian_eq_or_crossing e' with h | ⟨h₂, -⟩
          · exact .inr (.inl (hlev h))
          refine .inr (.inr ?_)
          rw [h₁, neg_inj] at h₂
          simp only [meridianWave, h₂]
        | cast k =>
          simp only [meridianCoord_last, meridianCoord_castSucc, meridianLevels_last] at e e' ⊢
          exact .inl (hcore e'.symm e)
      | cast j =>
        cases k using Fin.lastCases with
        | last =>
          simp only [meridianCoord_last, meridianCoord_castSucc, meridianLevels_last] at e e' ⊢
          exact .inr (.inl (hcore e.symm e'))
        | cast k => exact .inr (.inr (by simp))
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        cases k using Fin.lastCases with
        | last =>
          simp only [meridianCoord_last, meridianCoord_castSucc, meridianLevels_last] at e e' ⊢
          exact .inr (.inr (hcore e (e.symm.trans e')))
        | cast k => exact .inr (.inl (by simp))
      | cast j => exact .inl (by simp)

/-- No crossing lies on the ray or on the segment. -/
theorem disjoint_shadowCrossings_meridianLink :
    Disjoint ((meridianLink hc).shadowCrossings
      (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc))
      (leftRay ∪ middleSegment) := by
  have hD := isDiscLink_meridianCoord hc
  rw [disjoint_left]
  rintro _ ⟨y, hy, z, hz, hne, rfl, e⟩ hx
  obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hy
  obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hz
  have eV : meridianCoord c i s = meridianCoord c j t := by
    rw [← coe_toDisc (hD.mem i s), ← coe_toDisc (hD.mem j t)]
    exact congrArg Subtype.val e.symm
  have eZ : meridianLevels m i s ≠ meridianLevels m j t := fun eZ => hne (by
    show (toDisc _, Skein.Torus.toHeight _) = (toDisc _, Skein.Torus.toHeight _)
    rw [eV, eZ])
  have half : ∀ {u : ℝ}, toDisc (annulusPoint (meridianTurn u) (meridianRadius u)) ∈
      leftRay ∪ middleSegment → ∃ l : ℤ, 2 * meridianTurn u = l := fun {u} hu => by
    rcases hu with hu | hu
    · obtain ⟨l, hl⟩ := (toDisc_annulusPoint_mem_leftRay_iff (meridianRadius_mem u)
        (meridianTurn_avoids u)).1 hu
      exact ⟨2 * l, by rw [hl]; push_cast; ring⟩
    · obtain ⟨-, l, hl⟩ := (toDisc_annulusPoint_mem_middleSegment_iff (meridianRadius_mem u)
        (meridianTurn_avoids u)).1 hu
      exact ⟨2 * l + 1, by rw [hl]; push_cast; ring⟩
  have hap : ∀ (i : Fin m) (s t : ℝ),
      coreCoord c i s = annulusPoint (meridianTurn t) (meridianRadius t) →
      ∀ l : ℤ, 2 * meridianTurn t ≠ l := fun i s t e =>
    (meridian_near (hc.2 i t (radius_eq_of_core_meridian hc e)).1
      (hc.2 i t (radius_eq_of_core_meridian hc e)).2).1
  change toDisc (meridianCoord c i s) ∈ _ at hx
  cases i using Fin.lastCases with
  | last =>
    rw [meridianCoord_last] at eV hx
    obtain ⟨l, hl⟩ := half hx
    cases j using Fin.lastCases with
    | last =>
      simp only [meridianCoord_last, meridianLevels_last] at eV eZ
      rcases meridian_eq_or_crossing eV with ⟨k, rfl⟩ | ⟨-, -, hj⟩
      · exact eZ (by rw [meridianWave_add_int])
      · exact hj l hl
    | cast j =>
      rw [meridianCoord_castSucc] at eV
      exact hap j t s eV.symm l hl
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [eV, meridianCoord_last] at hx
      obtain ⟨l, hl⟩ := half hx
      simp only [meridianCoord_last, meridianCoord_castSucc] at eV
      exact hap i s t eV l hl
    | cast j => simp at eZ

omit hc

lemma encard_two_le {α : Type*} (y z : α) : ({y, z} : Set α).encard ≤ 2 :=
  (encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two])

lemma encard_triple_le {α : Type*} (x y z : α) : ({x, y, z} : Set α).encard ≤ 3 := by
  refine (encard_insert_le _ _).trans ?_
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  gcongr
  exact encard_two_le y z

/-- The loop meets the ray at most three times and the segment at most twice. -/
theorem encard_meridian_inter_le :
    (range (annulusLoop meridianTurn meridianRadius) ∩ leftRay).encard ≤ 3 ∧
      (range (annulusLoop meridianTurn meridianRadius) ∩ middleSegment).encard ≤ 2 := by
  obtain ⟨a, -, -, -, -, -, -, hray, hseg, -⟩ := exists_meridian_cuts
  have hfract : ∀ t, annulusLoop meridianTurn meridianRadius t =
      annulusLoop meridianTurn meridianRadius (Int.fract t) := fun t => by
    conv_lhs => rw [← Int.fract_add_floor t]
    simpa using (periodic_annulusLoop isAnnulusLoop_meridian).int_mul ⌊t⌋ (Int.fract t)
  constructor
  · refine (encard_le_encard
      (t := annulusLoop meridianTurn meridianRadius '' {a 0, a 3, a 6}) ?_).trans
        ((encard_image_le _ _).trans (encard_triple_le (a 0) (a 3) (a 6)))
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    rw [hfract] at ht ⊢
    exact mem_image_of_mem _ (hray _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      ((toDisc_annulusPoint_mem_leftRay_iff (meridianRadius_mem _) (meridianTurn_avoids _)).1 ht))
  · refine (encard_le_encard
      (t := annulusLoop meridianTurn meridianRadius '' {a 1, a 5}) ?_).trans
        ((encard_image_le _ _).trans (encard_two_le (a 1) (a 5)))
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    rw [hfract] at ht ⊢
    obtain ⟨hlt, k, hk⟩ := (toDisc_annulusPoint_mem_middleSegment_iff (meridianRadius_mem _)
      (meridianTurn_avoids _)).1 ht
    exact mem_image_of_mem _ (hseg _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      ⟨k, by rw [hk]; ring⟩ ((meridianRadius_sides _).1.1 hlt))

include hc

/-- The link lies in the span of the monomials that its crossings with the arcs allow. -/
theorem mk_meridianLink_mem_span (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra.mk orientation R A (meridianLink hc) ∈ Submodule.span R (loopMonomial R A ''
      {n | n 0 + n 2 ≤ m + 3 ∧ n 0 + n 2 ≡ m + 3 [MOD 2] ∧
        n 0 + n 1 ≤ (Finset.univ.filter fun i => c i < 4 / 5).card + 2}) := by
  obtain ⟨hray, hseg⟩ := encard_meridian_inter_le
  have hcore := fun i => encard_annulusLoop_inter_le (hc.1.isAnnulusLoop i) strictMono_id
    one_ne_zero (hc.1.passesHalves i)
  have hshadow : (meridianLink hc).shadow = (⋃ i, range (annulusLoop id fun _ => c i)) ∪
      range (annulusLoop meridianTurn meridianRadius) := by
    ext x
    simp only [FramedLink.mem_shadow, mem_union, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      cases i using Fin.lastCases with
      | last => exact .inr ⟨t, congrArg toDisc (congrFun meridianCoord_last t).symm⟩
      | cast i => exact .inl ⟨i, t, congrArg toDisc (congrFun (meridianCoord_castSucc i) t).symm⟩
    · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Fin.castSucc i, t, congrArg toDisc (congrFun (meridianCoord_castSucc i) t)⟩
      · exact ⟨Fin.last m, t, congrArg toDisc (congrFun meridianCoord_last t)⟩
  have count : ∀ (O : Set twicePuncturedDisc) (k : Fin m → ℕ) (k' : ℕ),
      (∀ i, (range (annulusLoop id fun _ => c i) ∩ O).encard ≤ k i) →
      (range (annulusLoop meridianTurn meridianRadius) ∩ O).encard ≤ k' →
      ((meridianLink hc).shadow ∩ O).encard ≤ ((∑ i, k i) + k' : ℕ) := fun O k k' hk hk' => by
    rw [hshadow, union_inter_distrib_right, iUnion_inter, Nat.cast_add, Nat.cast_sum]
    refine (encard_union_le _ _).trans (add_le_add (le_trans ?_
      (Finset.sum_le_sum fun i _ => hk i)) hk')
    simpa using Set.encard_iUnion_le_of_fintype
      (s := fun i => range (annulusLoop id fun _ => c i) ∩ O)
  refine mk_mem_span_loopMonomial R A _ (isRegularShadow_meridianLink hc)
    (disjoint_shadowCrossings_meridianLink hc) ?_ ?_ ?_
  · refine (count leftRay (fun _ => 1) 3 (fun i => (hcore i).1) hray).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · refine (count middleSegment (fun i => if c i < 4 / 5 then 1 else 0) 2
      (fun i => (hcore i).2) hseg).trans_eq ?_
    rw [Finset.card_filter]
  · show ∏ i : Fin (m + 1), _ = _
    rw [Fin.prod_univ_castSucc, pow_add]
    congr 1
    · rw [Finset.prod_congr rfl fun i _ => ?_, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← pow_one (-1 : ℤˣ), ← loopSign_left_annulusLoop (hc.1.isAnnulusLoop i)]
      congr 1
      funext t
      show punctureDirection _ (toDisc (meridianCoord c i.castSucc t)) = _
      rw [meridianCoord_castSucc]
      rfl
    · rw [show (-1 : ℤˣ) ^ 3 = (-1) ^ 1 by decide,
        ← loopSign_left_annulusLoop isAnnulusLoop_meridian]
      congr 1
      funext t
      show punctureDirection _ (toDisc (meridianCoord c (Fin.last m) t)) = _
      rw [meridianCoord_last]
      rfl

end Canon.PretzelTwoThree

end
