import Canon.VolumeConjecture.Proofs.Counterexample.Recurrence

/-!
# The saving near the middle

The recurrence in the colour carries the exponential saving to the colours near `N / 2` modulo
`N`: while the middle coefficient stays below `2` a quadratic form grows by a bounded factor, and
in the last stretch, which is short, by a fixed factor at each step.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.exists_abs_shortSum_le_all`: every value of a colour
  that is no multiple of `N` is exponentially smaller than the value for the colour `N`.
-/

open Finset Real Filter Topology

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- The quadratic form grows by at most `1 + 36 t / ρ` along an almost exact step of the
recurrence. -/
theorem energy_step {g h g' v v' P t ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hv : |v| ≤ 2 - ρ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hP : 0 ≤ P) (hv' : |v' - v| ≤ t)
    (he : |g' - (v * g - h)| ≤ t * (|g| + |h| + P)) :
    g' ^ 2 + g ^ 2 - v' * g' * g + P ^ 2 ≤
      (1 + 36 / ρ * t) * (g ^ 2 + h ^ 2 - v * g * h + P ^ 2) := by
  set S := g ^ 2 + h ^ 2 + P ^ 2
  set W := g ^ 2 + h ^ 2 - v * g * h + P ^ 2
  set X := |g| + |h| + P
  have hX0 : 0 ≤ X := by positivity
  have hX : X ^ 2 ≤ 3 * S := by
    simp only [X, S]
    nlinarith [sq_nonneg (|g| - |h|), sq_nonneg (|g| - P), sq_nonneg (|h| - P), sq_abs g,
      sq_abs h]
  have hW : S * ρ ≤ 2 * W := by
    have h1 : v * g * h ≤ (2 - ρ) * (|g| * |h|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
    simp only [S, W]
    nlinarith [sq_nonneg (|g| - |h|), sq_abs g, sq_abs h, sq_nonneg P]
  set e := g' - (v * g - h)
  have hg' : g' = v * g - h + e := by simp only [e]; ring
  have hvg : |v * g| ≤ 2 * |g| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg g)
  have hP' := abs_nonneg h
  have hg0 := abs_nonneg g
  have htX : t * X ≤ X := mul_le_of_le_one_left hX0 ht1
  have h2 : |v * g - 2 * h| ≤ 2 * X := by
    calc |v * g - 2 * h| ≤ |v * g| + |2 * h| := abs_sub _ _
      _ ≤ 2 * X := by rw [abs_mul 2 h, abs_two]; simp only [X]; linarith
  have h3 : |g'| ≤ 3 * X := by
    rw [hg']
    calc |v * g - h + e| ≤ |v * g - h| + |e| := abs_add_le _ _
      _ ≤ |v * g| + |h| + |e| := add_le_add_left (abs_sub _ _) _
      _ ≤ 3 * X := by simp only [X] at htX he ⊢; linarith
  have a1 : |e * (v * g - 2 * h)| ≤ t * X * (2 * X) := by
    rw [abs_mul]
    exact mul_le_mul he h2 (abs_nonneg _) (mul_nonneg ht0 hX0)
  have a2 : |e ^ 2| ≤ t * X * X := by
    rw [sq, abs_mul]
    exact mul_le_mul he (he.trans htX) (abs_nonneg _) (mul_nonneg ht0 hX0)
  have a3 : |(v' - v) * g' * g| ≤ t * (3 * X) * X := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hv' h3 (abs_nonneg _) ht0) (by simp only [X]; linarith) hg0
      (by positivity)
  have hid : g' ^ 2 + g ^ 2 - v' * g' * g + P ^ 2 =
      W + e * (v * g - 2 * h) + e ^ 2 - (v' - v) * g' * g := by
    simp only [W, hg']
    ring
  have hS : S ≤ 2 * W / ρ := (le_div_iff₀ hρ).2 hW
  calc g' ^ 2 + g ^ 2 - v' * g' * g + P ^ 2
      ≤ W + t * X * (2 * X) + t * X * X + t * (3 * X) * X := by
        rw [hid]
        linarith [abs_le.1 a1, abs_le.1 a2, abs_le.1 a3]
    _ = W + 6 * t * X ^ 2 := by ring
    _ ≤ W + 6 * t * (3 * (2 * W / ρ)) := by
        gcongr
        exact hX.trans (by linarith)
    _ = (1 + 36 / ρ * t) * W := by field_simp; ring

/-- The middle coefficient without its correction. -/
def midCoeff (N x : ℕ) : ℝ :=
  4 * cos (2 * (π / N) * x) ^ 2 - 2 * cos (2 * (π / N) * x) - 4

variable {N : ℕ}

/-- One step of the recurrence in `x`, with its error. -/
theorem exists_step (N x : ℕ) (hx : 0 < x) (hxN : x ≤ N) :
    ∃ r : ℝ, |r| ≤ 8 ∧
      sin (2 * (π / N) * x - π / N) * angleSum (π / N) N (2 * (π / N) * ((x + 1 : ℕ) : ℝ)) +
        sin (2 * (π / N) * x + π / N) * angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ)) =
      sin (2 * (π / N) * x) * (midCoeff N x + (4 - 4 * cos (π / N) ^ 2)) *
        angleSum (π / N) N (2 * (π / N) * x) + r := by
  obtain ⟨r, hr, he⟩ := angleSum_recurrence (π / N) (2 * (π / N) * x) (angleTerm_eq_zero N hxN)
  refine ⟨r, hr, ?_⟩
  rw [show 2 * (π / (N : ℝ)) * ((x + 1 : ℕ) : ℝ) = 2 * (π / N) * x + 2 * (π / N) by
      push_cast; ring,
    show 2 * (π / (N : ℝ)) * ((x - 1 : ℕ) : ℝ) = 2 * (π / N) * x - 2 * (π / N) by
      rw [Nat.cast_sub hx, Nat.cast_one]; ring, he, midCoeff]
  ring

/-- The quadratic form of the recurrence. -/
def energy (N x : ℕ) : ℝ :=
  angleSum (π / N) N (2 * (π / N) * x) ^ 2 +
      angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ)) ^ 2 -
    midCoeff N x * angleSum (π / N) N (2 * (π / N) * x) *
      angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ)) + (N : ℝ) ^ 2

/-- In the middle zone the middle coefficient stays away from `± 2`. -/
theorem abs_midCoeff_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 24) {x : ℕ} (hN : 0 < N)
    (h1 : 5 * (N : ℝ) / 12 ≤ x) (h2 : (x : ℝ) ≤ (1 / 2 - η) * N) :
    |midCoeff N x| ≤ 2 - min 1 (6 - 4 * cos (2 * π * η) ^ 2 - 2 * cos (2 * π * η)) := by
  have hπ := pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set A := 2 * (π / (N : ℝ)) * x
  have hA1 : 5 * π / 6 ≤ A := by
    rw [show 5 * π / 6 = 2 * (π / (N : ℝ)) * (5 * N / 12) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hA2 : A ≤ π - 2 * π * η := by
    rw [show π - 2 * π * η = 2 * (π / (N : ℝ)) * ((1 / 2 - η) * N) by field_simp]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hη' : 0 ≤ 2 * π * η := by positivity
  have hc1 : cos A ≤ -(3 / 4) := by
    refine (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hA1).trans ?_
    rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
    have : (3 : ℝ) / 2 ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have hc2 : -cos (2 * π * η) ≤ cos A := by
    rw [← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hA2
  have hcA := neg_one_le_cos A
  have hv1 : -1 ≤ midCoeff N x := by
    rw [midCoeff]
    nlinarith
  have hv2 : midCoeff N x ≤ 4 * cos (2 * π * η) ^ 2 + 2 * cos (2 * π * η) - 4 := by
    rw [midCoeff]
    nlinarith [cos_le_one (2 * π * η)]
  have hl := min_le_left 1 (6 - 4 * cos (2 * π * η) ^ 2 - 2 * cos (2 * π * η))
  have hr := min_le_right 1 (6 - 4 * cos (2 * π * η) ^ 2 - 2 * cos (2 * π * η))
  rw [abs_le]
  constructor <;> linarith

/-- The energy grows by a bounded factor at each step of the middle zone. -/
theorem energy_succ_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 24) {x : ℕ} (hN : 0 < N)
    (h1 : 5 * (N : ℝ) / 12 ≤ x) (h2 : (x : ℝ) ≤ (1 / 2 - η) * N)
    (ht : 80 / (sin (2 * π * η) * N) ≤ 1) :
    energy N (x + 1) ≤
      (1 + 36 / min 1 (6 - 4 * cos (2 * π * η) ^ 2 - 2 * cos (2 * π * η)) *
        (80 / (sin (2 * π * η) * N))) * energy N x := by
  have hπ := pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hη2 : 2 * π * η ≤ π / 12 := by nlinarith
  have hσ : 0 < sin (2 * π * η) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hρ : 0 < min 1 (6 - 4 * cos (2 * π * η) ^ 2 - 2 * cos (2 * π * η)) := by
    refine lt_min one_pos ?_
    have hc : cos (2 * π * η) < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by positivity)
    have hc0 : 0 ≤ cos (2 * π * η) :=
      cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [mul_pos hπ hη0]) (by linarith)
    nlinarith
  have hx0 : 0 < x := by
    have : (0 : ℝ) < x := by linarith
    exact_mod_cast this
  have hxN : x ≤ N := by
    have : (x : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hσ1 : sin (2 * π * η) ≤ 1 := sin_le_one _
  have hσN : sin (2 * π * η) * N ≤ N := mul_le_of_le_one_left hNr.le hσ1
  have hN80 : 80 ≤ sin (2 * π * η) * N := (div_le_one (mul_pos hσ hNr)).1 ht
  set b := π / (N : ℝ) with hb
  set A := 2 * b * (x : ℝ) with hA
  set t := 80 / (sin (2 * π * η) * N) with htdef
  have hb4 : b ≤ 4 / N := div_le_div_of_nonneg_right pi_le_four hNr.le
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := hb4.trans ((div_le_one hNr).2 (by linarith))
  have hA2 : A ≤ π - 2 * π * η := by
    rw [hA, show π - 2 * π * η = 2 * b * ((1 / 2 - η) * N) by rw [hb]; field_simp]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hA1 : π / 2 + b ≤ A := by
    have h5 : 5 * π / 6 ≤ A := by
      rw [hA, show 5 * π / 6 = 2 * b * (5 * N / 12) by rw [hb]; field_simp; ring]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [pi_gt_three]
  have hα : sin (2 * π * η) ≤ sin (A - b) := by
    rw [← sin_pi_sub (A - b)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_pos hπ hη0]) (by linarith)
      (by linarith)
  have hsA : |sin A - sin (A - b)| ≤ b := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [show A - (A - b) = b by ring, abs_of_nonneg hb0]
  have hsβ : |sin (A + b) - sin (A - b)| ≤ 2 * b := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [show A + b - (A - b) = 2 * b by ring, abs_of_nonneg (by positivity)]
  have hv := abs_midCoeff_le hη0 hη hN h1 h2
  obtain ⟨r, hr, heq⟩ := exists_step N x hx0 hxN
  rw [← hb, ← hA] at heq
  rw [energy, energy, Nat.add_sub_cancel, ← hb, ← hA]
  set g' := angleSum b N (2 * b * ((x + 1 : ℕ) : ℝ))
  set g := angleSum b N A
  set h := angleSum b N (2 * b * ((x - 1 : ℕ) : ℝ))
  refine energy_step hρ (min_le_left _ _) hv (by positivity) ht hNr.le ?_ ?_
  · -- the coefficient moves by at most `t`
    rw [midCoeff, midCoeff, ← hb, ← hA]
    set c' := cos (2 * b * ((x + 1 : ℕ) : ℝ))
    set c := cos A
    have hcc : |c' - c| ≤ 2 * b := by
      refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [hA, show 2 * b * ((x + 1 : ℕ) : ℝ) - 2 * b * x = 2 * b by push_cast; ring,
        abs_of_nonneg (by positivity)]
    have hfac : |4 * (c' + c) - 2| ≤ 10 := by
      have := abs_cos_le_one (2 * b * ((x + 1 : ℕ) : ℝ))
      have := abs_cos_le_one A
      rw [abs_le] at *
      constructor <;> linarith
    rw [show 4 * c' ^ 2 - 2 * c' - 4 - (4 * c ^ 2 - 2 * c - 4) =
      (c' - c) * (4 * (c' + c) - 2) by ring, abs_mul]
    calc |c' - c| * |4 * (c' + c) - 2| ≤ 2 * b * 10 :=
          mul_le_mul hcc hfac (abs_nonneg _) (by positivity)
      _ ≤ 80 / N := by rw [show (80 : ℝ) / N = 20 * (4 / N) by ring]; linarith
      _ ≤ t := div_le_div_of_nonneg_left (by norm_num) (mul_pos hσ hNr) hσN
  · set v := midCoeff N x
    have hαpos : 0 < sin (A - b) := hσ.trans_le hα
    have hcb : |4 - 4 * cos b ^ 2| ≤ 4 * b := by
      rw [show 4 - 4 * cos b ^ 2 = 4 * sin b ^ 2 by rw [sin_sq]; ring,
        abs_of_nonneg (by positivity)]
      have h1 := abs_sin_le_abs (x := b)
      rw [abs_of_nonneg hb0] at h1
      have h2 : sin b ^ 2 ≤ b * b := by
        rw [← sq_abs, sq]
        exact mul_le_mul h1 h1 (abs_nonneg _) hb0
      nlinarith
    have hcoef : |sin A * (v + (4 - 4 * cos b ^ 2)) - sin (A - b) * v| ≤ 6 * b := by
      rw [show sin A * (v + (4 - 4 * cos b ^ 2)) - sin (A - b) * v =
        (sin A - sin (A - b)) * v + sin A * (4 - 4 * cos b ^ 2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc |sin A - sin (A - b)| * |v| + |sin A| * |4 - 4 * cos b ^ 2|
          ≤ b * 2 + 1 * (4 * b) := add_le_add
            (mul_le_mul hsA (hv.trans (by linarith)) (abs_nonneg _) hb0)
            (mul_le_mul (abs_sin_le_one _) hcb (abs_nonneg _) zero_le_one)
        _ = 6 * b := by ring
    have hnum : |sin (A - b) * (g' - (v * g - h))| ≤ 80 / N * (|g| + |h| + N) := by
      rw [show sin (A - b) * (g' - (v * g - h)) =
        (sin A * (v + (4 - 4 * cos b ^ 2)) - sin (A - b) * v) * g -
          (sin (A + b) - sin (A - b)) * h + r by linear_combination heq]
      calc _ ≤ |(sin A * (v + (4 - 4 * cos b ^ 2)) - sin (A - b) * v) * g| +
            |(sin (A + b) - sin (A - b)) * h| + |r| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ 6 * b * |g| + 2 * b * |h| + 8 := by
          rw [abs_mul, abs_mul]
          gcongr
        _ ≤ 6 * (4 / N) * |g| + 2 * (4 / N) * |h| + 80 / N * N := by
          rw [div_mul_cancel₀ _ hNr.ne']
          gcongr
          norm_num
        _ ≤ 80 / N * (|g| + |h| + N) := by
          have hq : 0 ≤ (4 : ℝ) / N := by positivity
          rw [show (80 : ℝ) / N = 20 * (4 / N) by ring]
          nlinarith [mul_nonneg hq (abs_nonneg g), mul_nonneg hq (abs_nonneg h)]
    rw [abs_mul, abs_of_pos hαpos] at hnum
    calc |g' - (v * g - h)| ≤ 80 / N * (|g| + |h| + N) / sin (A - b) := by
          rw [le_div_iff₀ hαpos, mul_comm]
          exact hnum
      _ ≤ 80 / N * (|g| + |h| + N) / sin (2 * π * η) :=
          div_le_div_of_nonneg_left (by positivity) hσ hα
      _ = t * (|g| + |h| + N) := by rw [htdef]; field_simp

/-- The sum of the sizes of two neighbours and `N`. -/
def sizeSum (N x : ℕ) : ℝ :=
  |angleSum (π / N) N (2 * (π / N) * x)| +
    |angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ))| + N

/-- Near the middle the sizes grow by at most the factor `11` at each step. -/
theorem sizeSum_succ_le {x : ℕ} (h1 : (N : ℝ) / 3 ≤ x) (h2 : 2 * (x + 1) ≤ N) :
    sizeSum N (x + 1) ≤ 11 * sizeSum N x := by
  have hπ := pi_pos
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 < x := by
    have : (0 : ℝ) < x := by linarith
    exact_mod_cast this
  have hx2 : (2 * x + 2 : ℝ) ≤ N := by exact_mod_cast (show 2 * x + 2 ≤ N by omega)
  obtain ⟨r, hr, heq⟩ := exists_step N x hx0 (by omega)
  rw [sizeSum, sizeSum, Nat.add_sub_cancel]
  have hα' : 1 / (N : ℝ) ≤ sin (2 * (π / N) * x - π / N) := by
    have := four_div_le_sine (N := N) (m := N - (2 * x - 1)) (by omega) (by omega)
    rw [sine_sub (by omega), sine, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, show π * (2 * (x : ℝ) - 1) / N = 2 * (π / N) * x - π / N by ring] at this
    have h4 : 1 / (N : ℝ) ≤ 4 / N / 2 := by
      rw [div_div, div_le_div_iff₀ hNr (by positivity)]
      linarith
    linarith
  set b := π / (N : ℝ) with hb
  set A := 2 * b * (x : ℝ) with hA
  have hb0 : 0 ≤ b := by positivity
  have hA2 : A + b ≤ π := by
    rw [hA, show 2 * b * (x : ℝ) + b = b * (2 * x + 1) by ring]
    calc b * (2 * x + 1) ≤ b * N := mul_le_mul_of_nonneg_left (by linarith) hb0
      _ = π := by rw [hb]; field_simp
  have hA1 : π / 2 ≤ A - b := by
    have hN4 : (N : ℝ) / 2 ≤ 2 * x - 1 := by
      have : 4 ≤ N := by omega
      have : (1 : ℝ) ≤ x := by exact_mod_cast hx0
      rcases le_or_gt N 6 with h6 | h6
      · have : (N : ℝ) ≤ 6 := by exact_mod_cast h6
        rcases Nat.lt_or_ge x 2 with hx1 | hx1
        · obtain rfl : x = 1 := by omega
          have : (N : ℝ) ≤ 3 := by linarith
          have : (4 : ℝ) ≤ N := by exact_mod_cast ‹4 ≤ N›
          linarith
        · have : (2 : ℝ) ≤ x := by exact_mod_cast hx1
          linarith
      · have : (7 : ℝ) ≤ N := by exact_mod_cast h6
        linarith
    calc π / 2 = b * (N / 2) := by rw [hb]; field_simp
      _ ≤ b * (2 * x - 1) := mul_le_mul_of_nonneg_left hN4 hb0
      _ = A - b := by rw [hA]; ring
  set α := sin (A - b)
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hα'
  have hanti : ∀ y, A - b ≤ y → y ≤ π → sin y ≤ α := fun y hy hy' => by
    show sin y ≤ sin (A - b)
    rw [← sin_pi_sub y, ← sin_pi_sub (A - b)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsA0 : 0 ≤ sin A := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsβ0 : 0 ≤ sin (A + b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) hA2
  have hV : |midCoeff N x + (4 - 4 * cos b ^ 2)| ≤ 10 := by
    rw [midCoeff, ← hb, ← hA]
    have h1 := neg_one_le_cos A
    have h2 := cos_le_one A
    have h3 := cos_sq_le_one A
    have h4 := cos_sq_le_one b
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (cos A), sq_nonneg (cos b)]
  set g' := angleSum b N (2 * b * ((x + 1 : ℕ) : ℝ))
  set g := angleSum b N A
  set h := angleSum b N (2 * b * ((x - 1 : ℕ) : ℝ))
  have hα8 : |r| ≤ 8 * N * α := by
    refine hr.trans ?_
    rw [div_le_iff₀ hNr] at hα'
    linarith
  have hg : α * |g'| ≤ α * (10 * |g| + |h| + 8 * N) := by
    rw [← abs_of_pos hαpos, ← abs_mul, abs_of_pos hαpos,
      show α * g' = sin A * (midCoeff N x + (4 - 4 * cos b ^ 2)) * g + r - sin (A + b) * h by
        linear_combination heq]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hsA0, abs_of_nonneg hsβ0]
    calc sin A * |midCoeff N x + (4 - 4 * cos b ^ 2)| * |g| + |r| + sin (A + b) * |h|
        ≤ α * 10 * |g| + 8 * N * α + α * |h| := by
          gcongr
          · exact hanti _ (by linarith) (by linarith)
          · exact hanti _ (by linarith) hA2
      _ = _ := by ring
  have := le_of_mul_le_mul_left hg hαpos
  linarith [abs_nonneg g, abs_nonneg h]

/-- A natural number iteration of a multiplicative bound. -/
theorem le_pow_mul_of_step {f : ℕ → ℝ} {c : ℝ} {a : ℕ} (hc : 0 ≤ c) :
    ∀ k, (∀ i < k, f (a + i + 1) ≤ c * f (a + i)) → f (a + k) ≤ c ^ k * f a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    calc f (a + (k + 1)) ≤ c * f (a + k) := h k (Nat.lt_succ_self k)
      _ ≤ c * (c ^ k * f a) :=
        mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) hc
      _ = c ^ (k + 1) * f a := by ring

/-- The sums at an integer `x ≤ N` are at most twice the values. -/
theorem abs_angleSum_le {N x : ℕ} (hx : x ≤ N) :
    |angleSum (π / N) N (2 * (π / N) * x)| ≤ 2 * |shortSum N x| := by
  rw [angleSum_eq_shortSum N (by omega), abs_mul, sine, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two (abs_sin_le_one _))
    (abs_nonneg _)

/-- Away from `± 2` the quadratic form bounds the sizes. -/
theorem mul_sizeSum_sq_le {ρ : ℝ} {N x : ℕ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2)
    (hv : |midCoeff N x| ≤ 2 - ρ) :
    ρ * sizeSum N x ^ 2 ≤ 6 * energy N x := by
  rw [sizeSum, energy]
  set g := angleSum (π / N) N (2 * (π / N) * x)
  set h := angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ))
  have h1 : midCoeff N x * g * h ≤ (2 - ρ) * (|g| * |h|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  have h2 : (|g| + |h| + N) ^ 2 ≤ 3 * (g ^ 2 + h ^ 2 + (N : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (|g| - |h|), sq_nonneg (|g| - N), sq_nonneg (|h| - N), sq_abs g, sq_abs h]
  have h3 : ρ * (g ^ 2 + h ^ 2) + ρ * (N : ℝ) ^ 2 ≤
      2 * (g ^ 2 + h ^ 2 - midCoeff N x * g * h + (N : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (|g| - |h|), sq_abs g, sq_abs h, sq_nonneg (N : ℝ)]
  linarith [mul_le_mul_of_nonneg_left h2 hρ0]

/-- The quadratic form is at most `49 Z²` where the two sums are at most `2 Z` and `N ≤ Z`. -/
theorem energy_le {N x : ℕ} {Z : ℝ} (hv : |midCoeff N x| ≤ 2)
    (hg : |angleSum (π / N) N (2 * (π / N) * x)| ≤ 2 * Z)
    (hh : |angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ))| ≤ 2 * Z) (hN : (N : ℝ) ≤ Z) :
    energy N x ≤ 49 * Z ^ 2 := by
  rw [energy]
  set g := angleSum (π / N) N (2 * (π / N) * x)
  set h := angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ))
  have hZ : 0 ≤ Z := (Nat.cast_nonneg N).trans hN
  have h1 : |midCoeff N x * g * h| ≤ 2 * (2 * Z) * (2 * Z) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hv hg (abs_nonneg _) zero_le_two) hh (abs_nonneg _)
      (by positivity)
  nlinarith [neg_le_abs (midCoeff N x * g * h), pow_le_pow_left₀ (abs_nonneg g) hg 2,
    pow_le_pow_left₀ (abs_nonneg h) hh 2, sq_abs g, sq_abs h,
    pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2]

/-- A power with at most `N` factors `1 + L / N` is at most `exp L`. -/
theorem pow_one_add_div_le_exp {L : ℝ} (hL : 0 ≤ L) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (1 + L / N) ^ k ≤ exp L := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ 1 + L / N := le_add_of_nonneg_right (by positivity)
  refine (pow_le_pow_right₀ h1 hk).trans ?_
  calc (1 + L / N) ^ N ≤ exp (L / N) ^ N :=
        pow_le_pow_left₀ (zero_le_one.trans h1) (by linarith [add_one_le_exp (L / N)]) N
    _ = exp L := by rw [← Real.exp_nat_mul]; field_simp

/-- The lower bound for the distance of the middle coefficient to `2` is positive. -/
theorem midGap_pos {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 24) :
    0 < min 1 (6 - 4 * cos (2 * π * η) ^ 2 - 2 * cos (2 * π * η)) := by
  have hπ := pi_pos
  have hη2 : 2 * π * η ≤ π / 12 := by nlinarith
  refine lt_min one_pos ?_
  have hc : cos (2 * π * η) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by positivity)
  have hc0 : 0 ≤ cos (2 * π * η) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [mul_pos hπ hη0]) (by linarith)
  nlinarith

/-- **Through the middle zone.** For a fixed `η` the sums stay exponentially small up to
`(1/2 - η) N`. -/
theorem exists_sizeSum_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 24) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℝ, (N : ℝ) ≤ Z →
      (∀ x : ℕ, (x : ℝ) ≤ (1 / 2 - 1 / 24) * N → |shortSum N x| ≤ Z) →
      ∀ x : ℕ, 5 * (N : ℝ) / 12 + 1 ≤ x → (x : ℝ) ≤ (1 / 2 - η) * N →
        sizeSum N x ≤ C * Z := by
  have hπ := pi_pos
  have hη2 : 2 * π * η ≤ π / 12 := by nlinarith
  have hσ : 0 < sin (2 * π * η) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  set ρ := min 1 (6 - 4 * cos (2 * π * η) ^ 2 - 2 * cos (2 * π * η))
  have hρ : 0 < ρ := midGap_pos hη0 hη
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  set L := 36 / ρ * (80 / sin (2 * π * η))
  set K := 1 + 6 / ρ * (exp L * 49)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, hK, max 100 (80 / sin (2 * π * η)), fun N hN Z hZN hfar x hx1 hx2 => ?_⟩
  obtain ⟨hN100, hN80⟩ := max_le_iff.1 hN
  have hNr : (0 : ℝ) < N := by linarith
  have hN0 : 0 < N := by exact_mod_cast hNr
  have hZ0 : 0 ≤ Z := hNr.le.trans hZN
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌊5 * (N : ℝ) / 12⌋₊ + 1 := ⟨_, rfl⟩
  have ha1 : (a : ℝ) ≤ 5 * N / 12 + 1 := by
    rw [ha, Nat.cast_succ]
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 5 * N / 12 by positivity)]
  have ha2 : 5 * (N : ℝ) / 12 ≤ a := by
    rw [ha, Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨k, rfl⟩ : ∃ k, x = a + k := by
    refine ⟨x - a, ?_⟩
    have : (a : ℝ) ≤ x := by linarith
    have : a ≤ x := by exact_mod_cast this
    omega
  have haN : a + k ≤ N := by
    have : ((a + k : ℕ) : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hwt : ∀ y : ℕ, 5 * (N : ℝ) / 12 ≤ y → (y : ℝ) ≤ (1 / 2 - η) * N →
      |midCoeff N y| ≤ 2 - ρ := fun y h1 h2 => abs_midCoeff_le hη0 hη hN0 h1 h2
  have hak : (a : ℝ) ≤ ((a + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a k
  have hva := hwt a ha2 (by linarith)
  have hg : |angleSum (π / N) N (2 * (π / N) * a)| ≤ 2 * Z :=
    (abs_angleSum_le (by omega)).trans (by linarith [hfar a (by linarith)])
  have hh : |angleSum (π / N) N (2 * (π / N) * ((a - 1 : ℕ) : ℝ))| ≤ 2 * Z := by
    refine (abs_angleSum_le (by omega)).trans ?_
    have h1 : ((a - 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.sub_le a 1
    linarith [hfar (a - 1) (by linarith)]
  have hW0 := energy_le (hva.trans (by linarith)) hg hh hZN
  have hW0' : 0 ≤ energy N a := by
    have := mul_sizeSum_sq_le hρ.le (by linarith) hva
    linarith [mul_nonneg hρ.le (sq_nonneg (sizeSum N a))]
  have ht : 80 / (sin (2 * π * η) * N) ≤ 1 := by
    rw [← div_div, div_le_one hNr]
    exact hN80
  have hiter := le_pow_mul_of_step (f := energy N) (a := a) (c := 1 + L / N)
    (by positivity) k fun i hi => by
      have hi1 : ((a + i : ℕ) : ℝ) ≤ ((a + k : ℕ) : ℝ) := by
        exact_mod_cast (show a + i ≤ a + k by omega)
      have hi2 : (a : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a i
      refine (energy_succ_le hη0 hη hN0 (by linarith) (by linarith) ht).trans_eq ?_
      simp only [L, ρ]
      ring
  have hWx : energy N (a + k) ≤ exp L * (49 * Z ^ 2) :=
    hiter.trans (mul_le_mul (pow_one_add_div_le_exp (by positivity) hN0 (by omega)) hW0 hW0'
      (exp_pos L).le)
  have hsize := mul_sizeSum_sq_le hρ.le (by linarith) (hwt (a + k) (by linarith) hx2)
  have hsq : sizeSum N (a + k) ^ 2 ≤ (K * Z) ^ 2 := by
    have h1 : sizeSum N (a + k) ^ 2 ≤ 6 / ρ * (exp L * 49) * Z ^ 2 := by
      rw [show 6 / ρ * (exp L * 49) * Z ^ 2 = 6 * (exp L * (49 * Z ^ 2)) / ρ by ring,
        le_div_iff₀ hρ, mul_comm]
      linarith
    refine h1.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_self_pow₀ hK two_ne_zero)) (sq_nonneg Z)
    exact le_add_of_nonneg_left zero_le_one
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

/-- **The saving for every colour.** The value of a colour that is no multiple of `N` is
exponentially smaller than the value for the colour `N`. -/
theorem exists_abs_shortSum_le_all :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, 2 * x ≤ N →
      |shortSum N x| ≤ (N : ℝ) ^ 3 * (exp (-(ε * N)) * diagSum N) := by
  obtain ⟨κ, hκ0, hκev⟩ := exists_abs_shortSum_le (η := 1 / 24) (by norm_num) (by norm_num)
  set κ' := min κ (rate / 2)
  have hκ' : 0 < κ' := lt_min hκ0 (half_pos rate_pos)
  have hlog : 0 < Real.log 11 := log_pos (by norm_num)
  set η := min (1 / 24) (κ' / (2 * Real.log 11))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη : η ≤ 1 / 24 := min_le_left _ _
  obtain ⟨C, hC, N₀, hmid⟩ := exists_sizeSum_le hη0 hη
  refine ⟨κ' / 2, half_pos hκ', ?_⟩
  filter_upwards [hκev, eventually_exp_le_diagSum (half_lt_self rate_pos),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max N₀ (max 100 (11 * C))))] with N hfar hM hN x hx
  obtain ⟨hN0', hN1⟩ := max_le_iff.1 hN
  obtain ⟨hN100, hNC⟩ := max_le_iff.1 hN1
  have hNr : (0 : ℝ) < N := by linarith
  have hN0 : 0 < N := by exact_mod_cast hNr
  have hM0 : 0 < diagSum N := zero_lt_one.trans_le (one_le_diagSum hN0)
  set Z := (N : ℝ) * (exp (-(κ' * N)) * diagSum N)
  have hZN : (N : ℝ) ≤ Z := by
    refine le_mul_of_one_le_right hNr.le ?_
    rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _), one_mul]
    exact (exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) hNr.le)).trans hM
  have hfar' : ∀ y : ℕ, (y : ℝ) ≤ (1 / 2 - 1 / 24) * N → |shortSum N y| ≤ Z := fun y hy => by
    refine (hfar y hy).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hM0.le) hNr.le)
    have := mul_le_mul_of_nonneg_right (min_le_left κ (rate / 2)) hNr.le
    linarith
  set T := exp (-(κ' / 2 * N)) * diagSum N
  have hT : 0 ≤ T := by positivity
  have hZT : Z ≤ N * T := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hM0.le) hNr.le
    nlinarith
  have hN3 : (N : ℝ) * T ≤ (N : ℝ) ^ 3 * T := by
    refine mul_le_mul_of_nonneg_right (le_self_pow₀ ?_ three_ne_zero) hT
    linarith
  by_cases hxs : (x : ℝ) ≤ (1 / 2 - 1 / 24) * N
  · exact ((hfar' x hxs).trans hZT).trans hN3
  rw [not_le] at hxs
  have hηN : η * N ≤ N / 24 := by
    have := mul_le_mul_of_nonneg_right hη hNr.le
    linarith
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌊(1 / 2 - η) * (N : ℝ)⌋₊ := ⟨_, rfl⟩
  have hb1 : (b : ℝ) ≤ (1 / 2 - η) * N := hb ▸ Nat.floor_le (by nlinarith)
  have hb2 : (1 / 2 - η) * (N : ℝ) < b + 1 := hb ▸ Nat.lt_floor_add_one _
  -- the sum at `x` with the exponential loss of the last stretch
  have hsize : sizeSum N x ≤ 11 * exp (η * N * Real.log 11) * (C * Z) := by
    have hone : (1 : ℝ) ≤ 11 * exp (η * N * Real.log 11) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp (by positivity))
    have hCZ : 0 ≤ C * Z := by positivity
    rcases le_or_gt x b with hxb | hxb
    · refine (hmid N hN0' Z hZN hfar' x (by linarith) ?_).trans (le_mul_of_one_le_left hCZ hone)
      exact le_trans (by exact_mod_cast hxb) hb1
    obtain ⟨k, rfl⟩ : ∃ k, x = b + k := ⟨x - b, by omega⟩
    have hb3 : (N : ℝ) / 3 ≤ b := by linarith
    have hiter := le_pow_mul_of_step (f := sizeSum N) (a := b) (c := 11) (by norm_num) k
      fun i hi => by
        have hi2 : (b : ℝ) ≤ ((b + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right b i
        exact sizeSum_succ_le (by linarith) (by omega)
    refine hiter.trans (mul_le_mul ?_ (hmid N hN0' Z hZN hfar' b (by linarith) hb1) ?_
      (by positivity))
    · have hx' : ((b + k : ℕ) : ℝ) * 2 ≤ N := by exact_mod_cast (show (b + k) * 2 ≤ N by omega)
      push_cast at hx'
      have hk : (k : ℝ) ≤ η * N + 1 := by linarith
      calc (11 : ℝ) ^ k = exp (k * Real.log 11) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ exp (η * N * Real.log 11 + Real.log 11) :=
            exp_le_exp.2 (by nlinarith [hlog])
        _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    · rw [sizeSum]
      positivity
  have hloss : exp (η * N * Real.log 11) * Z ≤ N * T := by
    have h1 : η * Real.log 11 ≤ κ' / 2 := by
      have := mul_le_mul_of_nonneg_right
        (min_le_right (1 / 24) (κ' / (2 * Real.log 11))) hlog.le
      rwa [show κ' / (2 * Real.log 11) * Real.log 11 = κ' / 2 by field_simp] at this
    rw [show exp (η * N * Real.log 11) * Z =
      N * (exp (η * N * Real.log 11) * exp (-(κ' * N)) * diagSum N) by simp only [Z]; ring,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hM0.le) hNr.le
    have := mul_le_mul_of_nonneg_right h1 hNr.le
    linarith
  have hx0 : 0 < x := by
    have : (0 : ℝ) < x := by linarith
    exact_mod_cast this
  have hs : 4 / N * |shortSum N x| ≤ sizeSum N x := by
    rw [sizeSum, angleSum_eq_shortSum N (show x ≤ N + 1 by omega), abs_mul]
    have h1 := mul_le_mul_of_nonneg_right
      ((four_div_le_sine (N := N) hx0 (by omega)).trans (le_abs_self (sine N x)))
      (abs_nonneg (shortSum N x))
    have h2 := abs_nonneg (angleSum (π / N) N (2 * (π / N) * ((x - 1 : ℕ) : ℝ)))
    linarith
  have hbound : sizeSum N x ≤ 11 * C * (N * T) := by
    refine hsize.trans ?_
    rw [show 11 * exp (η * N * Real.log 11) * (C * Z) =
      11 * C * (exp (η * N * Real.log 11) * Z) by ring]
    exact mul_le_mul_of_nonneg_left hloss (by linarith)
  have hNT : 11 * C * (N * T) ≤ N * (N * T) := mul_le_mul_of_nonneg_right hNC (by positivity)
  calc |shortSum N x| = N / 4 * (4 / N * |shortSum N x|) := by field_simp
    _ ≤ N / 4 * (N * (N * T)) :=
        mul_le_mul_of_nonneg_left ((hs.trans hbound).trans hNT) (by positivity)
    _ ≤ (N : ℝ) ^ 3 * T := by
        have : 0 ≤ (N : ℝ) ^ 3 * T := by positivity
        linarith [show (N : ℝ) / 4 * (N * (N * T)) = (N : ℝ) ^ 3 * T / 4 by ring]

end ConjectureProofs.VolumeConjecture.Cable
