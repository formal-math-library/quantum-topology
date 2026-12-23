import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The budget of a lattice sum, decided in rational numbers

The criterion for a lattice sum not to vanish asks that the terms off the cubes, the facets and the
rest of the plane, all exponentially small in the level `N`, stay below the integral near the
saddle.  For bounds `exp (slack + order / 2 * log N - rate * N)` of the three exponentials the
inequality holds from a level `N₀` on once it holds there, as soon as `order / 2 ≤ rate * N₀`, and
there it is a comparison of rational numbers.

## Main definitions

* `VolumeConjecture.ModularityAux.DecayBound`: a bound of one exponential.
* `VolumeConjecture.ModularityAux.LatticeBudget`: the data; `LatticeBudget.check`: the test.

## Main results

* `VolumeConjecture.ModularityAux.LatticeBudget.lt_of_check`: the inequality at every level.
-/

noncomputable section

open Real

namespace VolumeConjecture.ModularityAux

/-- A rational number above `exp (-x)` for `x ≥ 0`. -/
def expNegUpper (x : ℚ) : ℚ :=
  ((27182818283 / 10000000000 : ℚ) ^ ⌊x⌋.toNat *
    (1 + Int.fract x + Int.fract x ^ 2 / 2 + Int.fract x ^ 3 / 6))⁻¹

theorem exp_neg_le_expNegUpper {x : ℚ} (hx : 0 ≤ x) : exp (-(x : ℝ)) ≤ expNegUpper x := by
  have hk : ((⌊x⌋.toNat : ℕ) : ℝ) + ((Int.fract x : ℚ) : ℝ) = x := by
    have h : ((⌊x⌋.toNat : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 hx)
    rw [show ((⌊x⌋.toNat : ℕ) : ℝ) = ((⌊x⌋ : ℤ) : ℝ) by exact_mod_cast h, Int.fract]
    push_cast
    ring
  have hf : (0 : ℝ) ≤ ((Int.fract x : ℚ) : ℝ) := by exact_mod_cast Int.fract_nonneg x
  have h1 : ((27182818283 : ℝ) / 10000000000) ^ ⌊x⌋.toNat ≤ exp (⌊x⌋.toNat : ℕ) := by
    rw [← exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (le_of_lt (lt_of_le_of_lt (by norm_num) exp_one_gt_d9)) _
  have h2 : 1 + ((Int.fract x : ℚ) : ℝ) + ((Int.fract x : ℚ) : ℝ) ^ 2 / 2 +
      ((Int.fract x : ℚ) : ℝ) ^ 3 / 6 ≤ exp ((Int.fract x : ℚ) : ℝ) := by
    refine le_trans (le_of_eq ?_) (sum_le_exp_of_nonneg hf 4)
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [expNegUpper, exp_neg]
  simp only [Rat.cast_inv, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one]
  refine inv_anti₀ (by positivity) ?_
  rw [← hk, exp_add]
  exact mul_le_mul h1 h2 (by positivity) (exp_pos _).le

/-- A bound `exp (slack + order / 2 * log N - rate * N)` of an exponential of the level `N`. -/
structure DecayBound where
  /-- The constant in the exponent. -/
  slack : ℚ
  /-- Twice the power of `N`. -/
  order : ℕ
  /-- The rate of decay. -/
  rate : ℚ

namespace DecayBound

variable (t : DecayBound)

/-- The exponent of the bound. -/
def exponent (N : ℕ) : ℝ := t.slack + t.order / 2 * log N - t.rate * N

/-- The value at `N₀`, with `k` more half powers of `N`, from `N₀ ≤ root²`. -/
def valueAt (N₀ : ℕ) (root : ℚ) (k : ℕ) : ℚ :=
  root ^ (t.order + k) * expNegUpper (t.rate * N₀ - t.slack)

/-- The conditions under which `valueAt N₀` bounds all later levels. -/
def admissible (N₀ : ℕ) (k : ℕ) : Bool :=
  decide (((t.order + k : ℕ) : ℚ) ≤ 2 * t.rate * N₀) && decide (t.slack ≤ t.rate * N₀)

theorem sqrt_pow_mul_exp_exponent_le {N₀ N : ℕ} {root : ℚ} {k : ℕ} (h0 : 0 < N₀)
    (hroot : (N₀ : ℚ) ≤ root ^ 2) (hroot0 : 0 ≤ root) (h : t.admissible N₀ k = true)
    (hN : N₀ ≤ N) : √(N : ℝ) ^ k * exp (t.exponent N) ≤ t.valueAt N₀ root k := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hN₀' : (0 : ℝ) < N₀ := Nat.cast_pos.2 h0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (h0.trans_le hN)
  set m : ℝ := ((t.order + k : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h1' : m ≤ 2 * (t.rate : ℝ) * N₀ := by
    rw [hm]; exact_mod_cast h1
  have hlog : log N ≤ log N₀ + ((N : ℝ) / N₀ - 1) := by
    have := log_le_sub_one_of_pos (div_pos hN' hN₀')
    rw [log_div hN'.ne' hN₀'.ne'] at this
    linarith
  have hgap : m / 2 * ((N : ℝ) / N₀ - 1) ≤ (t.rate : ℝ) * (N - N₀) := by
    have e : m / 2 * ((N : ℝ) / N₀ - 1) = m / (2 * N₀) * (N - N₀) := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Nat.cast_le.2 hN))
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsqrt : ∀ (x : ℝ), 0 < x → ∀ j : ℕ, √x ^ j = exp ((j : ℝ) / 2 * log x) := fun x hx j => by
    rw [← exp_log (sqrt_pos.2 hx), log_sqrt hx.le, ← exp_nat_mul]
    ring_nf
  have hle : √(N : ℝ) ^ k * exp (t.exponent N) ≤
      √(N₀ : ℝ) ^ (t.order + k) * exp (-((t.rate * N₀ - t.slack : ℚ) : ℝ)) := by
    rw [hsqrt _ hN', hsqrt _ hN₀', ← exp_add, ← exp_add, exp_le_exp, exponent, ← hm]
    push_cast
    have hm' : m = (t.order : ℝ) + k := by rw [hm]; push_cast; rfl
    have := mul_le_mul_of_nonneg_left hlog (div_nonneg hm0 zero_le_two)
    rw [hm'] at this hgap ⊢
    nlinarith
  refine hle.trans ?_
  rw [valueAt]
  push_cast
  refine mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) ?_ _) ?_ (exp_pos _).le
    (pow_nonneg (by exact_mod_cast hroot0) _)
  · rw [sqrt_le_iff]
    exact ⟨by exact_mod_cast hroot0, by exact_mod_cast hroot⟩
  · simpa using exp_neg_le_expNegUpper (x := t.rate * N₀ - t.slack) (sub_nonneg.2 h2)

end DecayBound

/-- The data of the budget in `n` variables: the first level with the upper bound `root` of its
square root, a lower bound of the modulus of the determinant, upper bounds of the volume of the
region, of the height of the lines and of the flux, the integral near the saddle in units of the
Gaussian one, and the bounds of the three exponentials. -/
structure LatticeBudget where
  /-- The first level. -/
  level : ℕ
  /-- An upper bound of the square root of the first level. -/
  root : ℚ
  /-- A lower bound of the modulus of the determinant. -/
  det : ℚ
  /-- An upper bound of the volume of the region. -/
  volume : ℚ
  /-- An upper bound of the heights of the lines. -/
  height : ℚ
  /-- An upper bound of the flux through the facets. -/
  flux : ℚ
  /-- A lower bound of the integral near the saddle over `(2π / N) ^ (n / 2)`. -/
  core : ℚ
  /-- The terms off the cubes. -/
  outside : DecayBound
  /-- The lines and the facets. -/
  facets : DecayBound
  /-- The rest of the plane. -/
  plane : DecayBound

namespace LatticeBudget

variable (P : LatticeBudget)

/-- The test in `n` variables; `2506 / 1000` is below `√(2π)`, and the
lines count `4n` per cube against `N` on the facets. -/
def check (n : ℕ) : Bool :=
  decide (0 < P.level) && decide ((P.level : ℚ) ≤ P.root ^ 2) && decide (0 ≤ P.root) &&
    decide (0 < P.det) && decide (0 ≤ P.volume) && decide (0 ≤ P.height) && decide (0 ≤ P.flux) &&
    decide (0 ≤ P.core) &&
    P.outside.admissible P.level n && P.facets.admissible P.level (n + 2) &&
    P.plane.admissible P.level n &&
    decide (P.outside.valueAt P.level P.root n / P.det +
        P.volume * (4 * n / P.level + 4 * n * P.height + 2 * n * P.flux) / P.det *
          P.facets.valueAt P.level P.root (n + 2) +
        P.volume * P.plane.valueAt P.level P.root n <
      P.core * (2506 / 1000) ^ n)

variable {P}

/-- **A passed test gives the inequality at every later level.** -/
theorem lt_of_check {n : ℕ} (h : P.check n = true) {N : ℕ} (hN : P.level ≤ N)
    {T S Ym L det I b₀ b b₁ r : ℝ}
    (hT : T ≤ (N : ℝ) ^ n) (hS0 : 0 ≤ S) (hS : S ≤ (N : ℝ) ^ n * P.volume)
    (hYm : Ym ≤ P.height) (hL : L ≤ P.flux) (hdet : (P.det : ℝ) ≤ det)
    (hI : (P.core : ℝ) * √(2 * π / N) ^ n ≤ I)
    (hb₀ : b₀ - r ≤ P.outside.exponent N) (hb : b - r ≤ P.facets.exponent N)
    (hb₁ : b₁ - r ≤ P.plane.exponent N) :
    T * exp (b₀ - r) + S * (4 * n + N * (4 * n * Ym + 2 * n * L)) * exp (b - r) +
        det * S * exp (b₁ - r) < (N : ℝ) ^ n * det * I := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hroot⟩, hroot0⟩, hd⟩, hV⟩, hY0⟩, hL0⟩, hJ⟩, ho⟩, hf⟩, hp⟩, hlt⟩ := h
  have hd' : (0 : ℝ) < P.det := Rat.cast_pos.2 hd
  have hV' : (0 : ℝ) ≤ P.volume := Rat.cast_nonneg.2 hV
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (h0.trans_le hN)
  set w := √(N : ℝ) with hw
  have hw0 : 0 < w := sqrt_pos.2 hN'
  set C : ℝ := 4 * n / P.level + 4 * n * P.height + 2 * n * P.flux with hCdef
  have hC0 : 0 ≤ C := by
    have : (0 : ℝ) ≤ P.height := Rat.cast_nonneg.2 hY0
    have : (0 : ℝ) ≤ P.flux := Rat.cast_nonneg.2 hL0
    positivity
  have eo := P.outside.sqrt_pow_mul_exp_exponent_le h0 hroot hroot0 ho hN
  have ef := P.facets.sqrt_pow_mul_exp_exponent_le h0 hroot hroot0 hf hN
  have ep := P.plane.sqrt_pow_mul_exp_exponent_le h0 hroot hroot0 hp hN
  -- the inequality divided by the determinant and by `N ^ n`, times the root
  have key : exp (b₀ - r) * w ^ n / P.det + P.volume * C / P.det * (exp (b - r) * w ^ (n + 2)) +
      P.volume * (exp (b₁ - r) * w ^ n) < I * w ^ n := by
    have hlt' : (P.outside.valueAt P.level P.root n : ℝ) / P.det +
        P.volume * C / P.det * P.facets.valueAt P.level P.root (n + 2) +
        P.volume * P.plane.valueAt P.level P.root n < P.core * (2506 / 1000) ^ n := by
      rw [hCdef]
      have h := (Rat.cast_lt (K := ℝ)).2 hlt
      push_cast at h
      exact h
    refine lt_of_le_of_lt ?_ (hlt'.trans_le ?_)
    · refine add_le_add (add_le_add ?_ ?_) ?_
      · refine div_le_div_of_nonneg_right (le_trans ?_ eo) hd'.le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hb₀) (pow_nonneg hw0.le _)
      · refine mul_le_mul_of_nonneg_left (le_trans ?_ ef) (by positivity)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hb) (pow_nonneg hw0.le _)
      · refine mul_le_mul_of_nonneg_left (le_trans ?_ ep) hV'
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hb₁) (pow_nonneg hw0.le _)
    · have hπ : (2506 / 1000 : ℝ) ≤ √(2 * π) := by
        rw [le_sqrt (by norm_num) (by positivity)]
        linarith [pi_gt_d6]
      calc (P.core : ℝ) * (2506 / 1000) ^ n ≤ P.core * √(2 * π) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hπ n) (Rat.cast_nonneg.2 hJ)
        _ = P.core * √(2 * π / N) ^ n * w ^ n := by
            rw [mul_assoc, ← mul_pow, hw, ← sqrt_mul (by positivity),
              div_mul_cancel₀ _ hN'.ne']
        _ ≤ I * w ^ n := mul_le_mul_of_nonneg_right hI (pow_nonneg hw0.le _)
  have hdet0 : 0 < det := hd'.trans_le hdet
  have hCle : 4 * (n : ℝ) + N * (4 * n * Ym + 2 * n * L) ≤ N * C := by
    have h1 : (1 : ℝ) ≤ N / P.level := (one_le_div (Nat.cast_pos.2 h0)).2 (Nat.cast_le.2 hN)
    have h2 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 4 * n) h1
    rw [hCdef]
    calc 4 * (n : ℝ) + N * (4 * n * Ym + 2 * n * L)
        ≤ 4 * n * (N / P.level) + N * (4 * n * P.height + 2 * n * P.flux) := by gcongr
      _ = N * (4 * n / P.level + 4 * n * P.height + 2 * n * P.flux) := by ring
  have hw2 : w ^ 2 = N := sq_sqrt hN'.le
  have key' : exp (b₀ - r) / P.det + P.volume * C / P.det * (exp (b - r) * N) +
      P.volume * exp (b₁ - r) < I := by
    refine lt_of_mul_lt_mul_right (lt_of_eq_of_lt ?_ key) (pow_nonneg hw0.le n)
    rw [← hw2]
    ring
  calc T * exp (b₀ - r) + S * (4 * n + N * (4 * n * Ym + 2 * n * L)) * exp (b - r) +
        det * S * exp (b₁ - r)
      ≤ (N : ℝ) ^ n * exp (b₀ - r) + (N : ℝ) ^ n * P.volume * N * C * exp (b - r) +
          det * ((N : ℝ) ^ n * P.volume) * exp (b₁ - r) := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right hT (exp_pos _).le) ?_) ?_
        · refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          calc S * (4 * n + N * (4 * n * Ym + 2 * n * L)) ≤ S * (N * C) :=
                mul_le_mul_of_nonneg_left hCle hS0
            _ ≤ (N : ℝ) ^ n * P.volume * (N * C) :=
                mul_le_mul_of_nonneg_right hS (mul_nonneg hN'.le hC0)
            _ = _ := by ring
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hdet0.le) (exp_pos _).le
    _ = (N : ℝ) ^ n * (exp (b₀ - r) + P.volume * C * (exp (b - r) * N) +
          det * (P.volume * exp (b₁ - r))) := by ring
    _ ≤ (N : ℝ) ^ n * (det * (exp (b₀ - r) / P.det + P.volume * C / P.det * (exp (b - r) * N) +
          P.volume * exp (b₁ - r))) := by
        have hscale : ∀ a : ℝ, 0 ≤ a → a ≤ det * (a / P.det) := fun a ha => by
          rw [mul_div_assoc', le_div_iff₀ hd', mul_comm]
          exact mul_le_mul_of_nonneg_right hdet ha
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hN'.le n)
        rw [show det * (exp (b₀ - r) / P.det + P.volume * C / P.det * (exp (b - r) * N) +
            P.volume * exp (b₁ - r)) = det * (exp (b₀ - r) / P.det) +
              det * (P.volume * C * (exp (b - r) * N) / P.det) +
              det * (P.volume * exp (b₁ - r)) by ring]
        exact add_le_add (add_le_add (hscale _ (exp_pos _).le)
          (hscale _ (mul_nonneg (mul_nonneg hV' hC0) (mul_nonneg (exp_pos _).le hN'.le)))) le_rfl
    _ < (N : ℝ) ^ n * det * I := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left key' hdet0) (pow_pos hN' n)

end LatticeBudget

end VolumeConjecture.ModularityAux

end
