/-
The sum over the corners of a crossing at a root of unity.
-/
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwoBridge.CrossingMatrix
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The corners of a crossing

At a crossing of a diagram with one colour `Y` for each of the four regions, the vertex sum has a
symbol for each dart and one for the crossing, and the corner sum has a symbol for each corner.  At
a root of unity the first is the Fourier transform of the second: with `u = t ^ (4 Y)` the sum of
the products of `u ^ l` times the factor of `l`, over the numbers `l` at the four corners with the
sum `N`, is the weight of the crossing in the vertex sum.  This is the `q`-binomial theorem, applied
twice.

## Main definitions

* `KashaevVolumeConjecture.CornerSum.phaseRoot`: the root of unity `t`.
* `KashaevVolumeConjecture.CornerSum.cornerFactor`: the factor of a corner.
* `KashaevVolumeConjecture.CornerSum.crossingSum`: the sum over the four corners.

## Main results

* `KashaevVolumeConjecture.CornerSum.crossingSum_eq`: the value at the colours of a state.
* `KashaevVolumeConjecture.CornerSum.le_of_crossingSum_ne_zero`: it vanishes at other colours.
-/

noncomputable section

open Complex Finset
open scoped Real

namespace KashaevVolumeConjecture.CornerSum

open TwistKnots TwoBridge

/-- The product over four places in cyclic order, from a given one on. -/
theorem prod_zmod_four {M : Type*} [CommMonoid M] (f : ZMod 4 → M) (i : ZMod 4) :
    ∏ j, f j = f i * f (i + 1) * (f (i + 2) * f (i + 3)) := by
  rw [← Equiv.prod_comp (Equiv.addLeft i) f, ← mul_assoc]
  exact (Fin.prod_univ_four fun j : ZMod 4 => f (i + j)).trans
    (congrArg (fun z => f z * f (i + 1) * f (i + 2) * f (i + 3)) (add_zero i))

/-- The sum over four places in cyclic order, from a given one on. -/
theorem sum_zmod_four {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) (i : ZMod 4) :
    ∑ j, f j = f i + f (i + 1) + (f (i + 2) + f (i + 3)) :=
  prod_zmod_four (M := Multiplicative M) f i

variable {R : Type*} [CommSemiring R]

/-- A sum of products over the functions with a given sum is a coefficient. -/
theorem sum_piAntidiag_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ → R) (n : ℕ) :
    ∑ l ∈ piAntidiag univ n, ∏ i, g i (l i) = PowerSeries.coeff n (∏ i, PowerSeries.mk (g i)) := by
  rw [PowerSeries.coeff_prod]
  refine sum_nbij' (fun l => Finsupp.equivFunOnFinite.symm l) (fun l => l) ?_ ?_ ?_ ?_ ?_ <;>
    simp [mem_finsuppAntidiag]

/-- The sum over the functions on four places with a given sum, in two pairs. -/
theorem sum_piAntidiag_zmod_four (g : ZMod 4 → ℕ → R) (n : ℕ) (i : ZMod 4) :
    ∑ l ∈ piAntidiag univ n, ∏ i, g i (l i) = ∑ p ∈ antidiagonal n,
      (∑ a ∈ antidiagonal p.1, g i a.1 * g (i + 1) a.2) *
        ∑ b ∈ antidiagonal p.2, g (i + 2) b.1 * g (i + 3) b.2 := by
  rw [sum_piAntidiag_prod, prod_zmod_four _ i]
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]

/-- The number `exp (-π i / (4 n))`. -/
def phaseRoot (n : ℕ) : ℂ := exp (-(π * I / (4 * n)))

variable {n : ℕ}

/-- The root is not zero. -/
theorem phaseRoot_ne_zero (n : ℕ) : phaseRoot n ≠ 0 := exp_ne_zero _

/-- The powers of the root. -/
theorem phaseRoot_zpow (n : ℕ) (k : ℤ) : phaseRoot n ^ k = exp (-(k * (π * I / (4 * n)))) := by
  rw [phaseRoot, ← exp_int_mul, mul_neg]

/-- The inverse of the fourth power of the root. -/
theorem halfRoot_zpow_eq (n : ℕ) (k : ℤ) : halfRoot n ^ k = phaseRoot n ^ (-4 * k) := by
  rw [phaseRoot_zpow, halfRoot, ← exp_int_mul]
  congr 1
  push_cast
  field_simp

/-- The `q`-binomial theorem in its symmetric form. -/
theorem sum_antidiagonal_eq_prod {j : ℕ} (hj : j < n) {x y : ℂ} (hy : y ≠ 0) :
    ∑ p ∈ antidiagonal j, x ^ p.1 * y ^ p.2 / (sineProduct n p.1 * sineProduct n p.2) =
      (∏ r ∈ range j, (y + x * phaseRoot n ^ (4 * (j - 1 - 2 * r) : ℤ))) / sineProduct n j := by
  have h := sum_neg_pow_mul hj (-(x / y) * halfRoot n ^ (-(j + 1) : ℤ))
  have hω := halfRoot_ne_zero n
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    fun a b => x ^ a * y ^ b / (sineProduct n a * sineProduct n b)]
  have h1 : ∏ r ∈ range j, (y + x * phaseRoot n ^ (4 * (j - 1 - 2 * r) : ℤ)) =
      y ^ j * ∏ r ∈ range j,
        (1 - -(x / y) * halfRoot n ^ (-(j + 1) : ℤ) * unitRoot n ^ (r + 1)) := by
    rw [← card_range j, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    rw [← halfRoot_sq, ← pow_mul, ← zpow_natCast (halfRoot n), mul_assoc, ← zpow_add₀ hω,
      halfRoot_zpow_eq]
    push_cast
    rw [show -4 * (-((j : ℤ) + 1) + 2 * (r + 1)) = 4 * (j - 1 - 2 * r) by ring]
    field_simp
    ring
  rw [h1, mul_div_assoc, ← h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
  rw [Nat.add_sub_cancel_left, neg_mul, neg_neg, mul_pow, ← zpow_natCast (halfRoot n ^ _),
    ← zpow_mul, ← zpow_natCast (halfRoot n), mul_assoc (_ ^ k), ← zpow_add₀ hω, pow_add, div_pow]
  push_cast
  rw [show -((k : ℤ) + d + 1) * k + k * (k + d + 1) = 0 by ring, zpow_zero]
  field_simp

/-- A product of sines without its last factors. -/
theorem sineProduct_eq_mul_prod {j m : ℕ} (h : j ≤ m) : sineProduct n m =
    sineProduct n (m - j) * ∏ r ∈ range j, 2 * Real.sin (π * ((m - r : ℕ) : ℝ) / n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, sineProduct, sineProduct, prod_range_add, ← prod_range_reflect _ j]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  have := mem_range.1 hr
  rw [show d + j - r = d + (j - 1 - r) + 1 by omega]
  push_cast
  rfl

/-- A difference of two powers as a sine. -/
theorem phaseRoot_zpow_sub {k : ℕ} {e : ℤ} (hn : n ≠ 0) :
    phaseRoot n ^ (e + 4 * k) - phaseRoot n ^ (e - 4 * k) =
      phaseRoot n ^ (e + 2 * n) * (2 * Real.sin (π * k / n) : ℝ) := by
  have h0 := phaseRoot_ne_zero n
  have h1 := two_mul_sin_eq n k
  have h2 : phaseRoot n ^ (2 * n : ℤ) = -I := by
    rw [phaseRoot_zpow, ← exp_neg_pi_div_two_mul_I]
    congr 1
    have := Nat.cast_ne_zero (R := ℂ).2 hn
    push_cast
    field_simp
    norm_num
  have h3 : halfRoot n ^ k = (phaseRoot n ^ (4 * k : ℤ))⁻¹ := by
    rw [← zpow_natCast, halfRoot_zpow_eq, neg_mul, zpow_neg]
  rw [h1, inv_pow, h3, inv_inv, zpow_add₀ h0, zpow_sub₀ h0, zpow_add₀ h0, h2]
  linear_combination -phaseRoot n ^ e *
    ((phaseRoot n ^ (4 * k : ℤ))⁻¹ - phaseRoot n ^ (4 * k : ℤ)) * I_sq

/-- A product of powers whose exponents form an arithmetic progression. -/
theorem prod_phaseRoot_zpow (n j : ℕ) (e : ℤ) :
    ∏ r ∈ range j, phaseRoot n ^ (e - 4 * r) = (phaseRoot n ^ (e - 2 * (j - 1))) ^ j := by
  have h0 := phaseRoot_ne_zero n
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, ← zpow_natCast (phaseRoot n ^ _), ← zpow_natCast (phaseRoot n ^ _),
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ h0]
    congr 1
    push_cast
    ring

/-- **The sum over two corners** whose numbers are in a suitable proportion. -/
theorem sum_antidiagonal_of_eq {j m : ℕ} (hj : j < n) (hm : m < n) {x y : ℂ} (hx : x ≠ 0)
    (h : y = -(x * phaseRoot n ^ (4 * (j - 1 - 2 * m) : ℤ))) :
    ∑ p ∈ antidiagonal j, x ^ p.1 * y ^ p.2 / (sineProduct n p.1 * sineProduct n p.2) =
      if j ≤ m then (x * phaseRoot n ^ (2 * (j - 1) - 4 * m + 2 * n : ℤ)) ^ j *
        (sineProduct n m / (sineProduct n j * sineProduct n (m - j))) else 0 := by
  have h0 := phaseRoot_ne_zero n
  have hy : y ≠ 0 := by
    rw [h]
    exact neg_ne_zero.2 (mul_ne_zero hx (zpow_ne_zero _ h0))
  rw [sum_antidiagonal_eq_prod hj hy]
  split_ifs with hjm
  · have h1 : ∀ r ∈ range j, y + x * phaseRoot n ^ (4 * (j - 1 - 2 * r) : ℤ) =
        x * phaseRoot n ^ (4 * (j - 1 - r - m) + 2 * n : ℤ) *
          (2 * Real.sin (π * ((m - r : ℕ) : ℝ) / n) : ℝ) := fun r hr => by
      have hr := mem_range.1 hr
      have := phaseRoot_zpow_sub (k := m - r) (e := 4 * (j - 1 - r - m)) (n := n) (by omega)
      rw [mul_assoc, ← this, h, Nat.cast_sub (by omega)]
      ring_nf
    have h2 : ∏ r ∈ range j, phaseRoot n ^ (4 * (j - 1 - r - m) + 2 * n : ℤ) =
        (phaseRoot n ^ (2 * (j - 1) - 4 * m + 2 * n : ℤ)) ^ j := by
      rw [show (2 * (j - 1) - 4 * m + 2 * n : ℤ) = 4 * (j - 1 - m) + 2 * n - 2 * (j - 1) by ring,
        ← prod_phaseRoot_zpow]
      exact prod_congr rfl fun r _ => by ring_nf
    have h3 : (sineProduct n (m - j) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (sineProduct_pos_of_lt (by omega)).ne'
    rw [prod_congr rfl h1, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, h2,
      sineProduct_eq_mul_prod hjm, mul_pow]
    push_cast
    field_simp
  · rw [prod_eq_zero (i := m) (mem_range.2 (by omega)), zero_div]
    rw [h]
    ring

/-- The factor of a corner with the number `l`, by the type of its dart. -/
def cornerFactor (n : ℕ) (o : Bool) (l : ℕ) : ℂ :=
  phaseRoot n ^ (bif o then 2 * l ^ 2 else -2 * l ^ 2 : ℤ) / sineProduct n l

/-- The sum over the four corners at a crossing, with a number for each of the four regions. -/
def crossingSum (N : ℕ) (o : ZMod 4 → Bool) (u : ZMod 4 → ℂ) : ℂ :=
  ∑ l ∈ piAntidiag univ N, ∏ i, u i ^ l i * cornerFactor (N + 1) (o i) (l i)

/-- The sum over the two corners beside an under dart. -/
theorem sum_cornerFactor {N j m : ℕ} (hj : j ≤ N) (hm : m ≤ N) {x y : ℂ} (hx : x ≠ 0)
    (h : x = -(y * phaseRoot (N + 1) ^ (4 + 8 * m : ℤ))) :
    ∑ a ∈ antidiagonal j, x ^ a.1 * cornerFactor (N + 1) false a.1 *
        (y ^ a.2 * cornerFactor (N + 1) true a.2) =
      if j ≤ m then (x * phaseRoot (N + 1) ^ (2 * N - 4 * m : ℤ)) ^ j *
        (sineProduct (N + 1) m / (sineProduct (N + 1) j * sineProduct (N + 1) (m - j))) else 0 := by
  have h0 := phaseRoot_ne_zero (N + 1)
  have h1 := sum_antidiagonal_of_eq (n := N + 1) (j := j) (m := m) (by omega) (by omega) hx
    (y := y * phaseRoot (N + 1) ^ (4 * j : ℤ)) (by
      rw [h, neg_mul, neg_neg, mul_assoc, ← zpow_add₀ h0]
      ring_nf)
  have h2 : ∀ a ∈ antidiagonal j, x ^ a.1 * cornerFactor (N + 1) false a.1 *
      (y ^ a.2 * cornerFactor (N + 1) true a.2) = phaseRoot (N + 1) ^ (-2 * j ^ 2 : ℤ) *
        (x ^ a.1 * (y * phaseRoot (N + 1) ^ (4 * j : ℤ)) ^ a.2 /
          (sineProduct (N + 1) a.1 * sineProduct (N + 1) a.2)) := by
    rintro ⟨a, b⟩ hab
    obtain rfl : a + b = j := mem_antidiagonal.1 hab
    have h3 : phaseRoot (N + 1) ^ (-2 * a ^ 2 : ℤ) * phaseRoot (N + 1) ^ (2 * b ^ 2 : ℤ) =
        phaseRoot (N + 1) ^ (-2 * (a + b : ℕ) ^ 2 : ℤ) *
          (phaseRoot (N + 1) ^ (4 * (a + b : ℕ) : ℤ)) ^ b := by
      rw [← zpow_natCast (phaseRoot (N + 1) ^ _), ← zpow_mul, ← zpow_add₀ h0, ← zpow_add₀ h0]
      congr 1
      push_cast
      ring
    simp only [cornerFactor, cond_false, cond_true, mul_pow]
    linear_combination x ^ a * y ^ b / (sineProduct (N + 1) a * sineProduct (N + 1) b) * h3
  rw [sum_congr rfl h2, ← mul_sum, h1, mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [← mul_assoc, mul_pow, mul_pow, mul_left_comm, ← zpow_natCast (phaseRoot (N + 1) ^ _),
    ← zpow_natCast (phaseRoot (N + 1) ^ _), ← zpow_mul, ← zpow_mul, ← zpow_add₀ h0]
  congr 3
  push_cast
  ring

/-- The order of the root. -/
theorem phaseRoot_zpow_four_mul {n : ℕ} (hn : n ≠ 0) : phaseRoot n ^ (4 * n : ℤ) = -1 := by
  have h := halfRoot_zpow_eq n (-n)
  rw [zpow_neg, zpow_natCast, halfRoot_pow hn] at h
  rw [show (4 * n : ℤ) = -4 * -n by ring, ← h]
  norm_num

section Crossing

variable {N : ℕ} {o : ZMod 4 → Bool} {u : ZMod 4 → ℂ} {i : ZMod 4}

/-- The sum over the corners of a crossing, in pairs beside the two under darts. -/
theorem crossingSum_eq_sum {m₀ m₂ : ℕ} (h₀ : m₀ ≤ N) (h₂ : m₂ ≤ N) (hi : o i = false)
    (ho : ∀ j, o (j + 1) = !o j) (hu : ∀ j, u j ≠ 0)
    (e₀ : u i = -(u (i + 1) * phaseRoot (N + 1) ^ (4 + 8 * m₀ : ℤ)))
    (e₂ : u (i + 2) = -(u (i + 3) * phaseRoot (N + 1) ^ (4 + 8 * m₂ : ℤ))) :
    crossingSum N o u = ∑ p ∈ antidiagonal N with p.1 ≤ m₀ ∧ p.2 ≤ m₂,
      sineProduct (N + 1) m₀ * sineProduct (N + 1) m₂ / (N + 1 : ℕ) *
        ((u i * phaseRoot (N + 1) ^ (2 * N - 4 * m₀ : ℤ)) ^ p.1 *
          (u (i + 2) * phaseRoot (N + 1) ^ (2 * N - 4 * m₂ : ℤ)) ^ p.2 /
            (sineProduct (N + 1) (m₀ - p.1) * sineProduct (N + 1) (m₂ - p.2))) := by
  have o1 : o (i + 1) = true := by rw [ho, hi]; rfl
  have o2 : o (i + 2) = false := by rw [show i + 2 = i + 1 + 1 by ring, ho, o1]; rfl
  have o3 : o (i + 3) = true := by rw [show i + 3 = i + 2 + 1 by ring, ho, o2]; rfl
  rw [crossingSum,
    sum_piAntidiag_zmod_four (fun i l => u i ^ l * cornerFactor (N + 1) (o i) l) N i, sum_filter]
  simp only [hi, o1, o2, o3]
  refine sum_congr rfl ?_
  rintro ⟨a, b⟩ hab
  have hab : a + b = N := mem_antidiagonal.1 hab
  rw [sum_cornerFactor (by omega) h₀ (hu i) e₀, sum_cornerFactor (by omega) h₂ (hu _) e₂]
  by_cases ha : a ≤ m₀
  · by_cases hb : b ≤ m₂
    · have h2 := sineProduct_mul_sineProduct (N := N + 1) (m := a) (n := b) (by omega)
      rw [if_pos ha, if_pos hb, if_pos ⟨ha, hb⟩, ← ofReal_natCast, ← h2]
      push_cast
      ring
    · rw [if_neg hb, mul_zero, if_neg fun h => hb h.2]
  · rw [if_neg ha, zero_mul, if_neg fun h => ha h.1]

/-- The sum over the corners of a crossing, by the numbers of three of its darts. -/
theorem crossingSum_eq_of_add {k m₀ m₁ m₂ : ℕ} (hk : m₀ + m₂ = N + k) (h₀ : m₀ ≤ N) (h₁ : m₁ ≤ N)
    (h₂ : m₂ ≤ N) (hi : o i = false) (ho : ∀ j, o (j + 1) = !o j) (hu : ∀ j, u j ≠ 0)
    (e₀ : u i = -(u (i + 1) * phaseRoot (N + 1) ^ (4 + 8 * m₀ : ℤ)))
    (e₁ : u (i + 1) = -(u (i + 2) * phaseRoot (N + 1) ^ (4 + 8 * m₁ : ℤ)))
    (e₂ : u (i + 2) = -(u (i + 3) * phaseRoot (N + 1) ^ (4 + 8 * m₂ : ℤ))) :
    crossingSum N o u = if k + m₁ ≤ N then
      (u i * phaseRoot (N + 1) ^ (2 * N - 4 * m₀ : ℤ)) ^ (N - m₂) *
        (u (i + 2) * phaseRoot (N + 1) ^ (2 * N - 4 * m₂ : ℤ)) ^ m₂ *
          phaseRoot (N + 1) ^ (2 * k * (k - N + 2 * m₁) : ℤ) *
          (sineProduct (N + 1) m₀ * sineProduct (N + 1) m₂ /
            (sineProduct (N + 1) m₁ * sineProduct (N + 1) (N - k - m₁) * sineProduct (N + 1) k))
    else 0 := by
  have ht := phaseRoot_ne_zero (N + 1)
  rw [crossingSum_eq_sum h₀ h₂ hi ho hu e₀ e₂]
  set X := u i * phaseRoot (N + 1) ^ (2 * N - 4 * m₀ : ℤ) with hX
  set X' := u (i + 2) * phaseRoot (N + 1) ^ (2 * N - 4 * m₂ : ℤ) with hX'
  have hX0 : X ≠ 0 := mul_ne_zero (hu _) (zpow_ne_zero _ ht)
  have hX0' : X' ≠ 0 := mul_ne_zero (hu _) (zpow_ne_zero _ ht)
  have h2 : ∑ p ∈ antidiagonal N with p.1 ≤ m₀ ∧ p.2 ≤ m₂,
      sineProduct (N + 1) m₀ * sineProduct (N + 1) m₂ / (N + 1 : ℕ) *
        (X ^ p.1 * X' ^ p.2 / (sineProduct (N + 1) (m₀ - p.1) * sineProduct (N + 1) (m₂ - p.2))) =
      ∑ p ∈ antidiagonal k, sineProduct (N + 1) m₀ * sineProduct (N + 1) m₂ / (N + 1 : ℕ) *
        (X ^ m₀ * X' ^ m₂) * (X⁻¹ ^ p.1 * X'⁻¹ ^ p.2 /
          (sineProduct (N + 1) p.1 * sineProduct (N + 1) p.2)) := by
    refine sum_nbij' (fun p => (m₀ - p.1, m₂ - p.2)) (fun p => (m₀ - p.1, m₂ - p.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [mem_filter, mem_antidiagonal] at hab ⊢
      omega
    · rintro ⟨a, b⟩ hab
      simp only [mem_filter, mem_antidiagonal] at hab ⊢
      omega
    · rintro ⟨a, b⟩ hab
      simp only [mem_filter, mem_antidiagonal, Prod.mk.injEq] at hab ⊢
      omega
    · rintro ⟨a, b⟩ hab
      simp only [mem_antidiagonal, Prod.mk.injEq] at hab ⊢
      omega
    · rintro ⟨a, b⟩ hab
      simp only [mem_filter, mem_antidiagonal] at hab ⊢
      obtain ⟨a', ha⟩ := Nat.exists_eq_add_of_le hab.2.1
      obtain ⟨b', hb⟩ := Nat.exists_eq_add_of_le hab.2.2
      rw [show m₀ - a = a' by omega, show m₂ - b = b' by omega, ha, hb, pow_add, pow_add, inv_pow,
        inv_pow]
      field_simp
  have h3 : X'⁻¹ = -(X⁻¹ * phaseRoot (N + 1) ^ (4 * (k - 1 - 2 * (N - m₁ : ℕ)) : ℤ)) := by
    have h4 : X = X' * phaseRoot (N + 1) ^ (4 * (k - 1 - 2 * (N - m₁ : ℕ)) + 12 * (N + 1) : ℤ) := by
      rw [hX, hX', e₀, e₁]
      simp only [neg_mul, neg_neg, mul_assoc, ← zpow_add₀ ht]
      congr 2
      have : (m₀ : ℤ) + m₂ = N + k := by exact_mod_cast hk
      rw [Nat.cast_sub h₁]
      linear_combination 4 * this
    have h5 : phaseRoot (N + 1) ^ (12 * (N + 1) : ℤ) = -1 := by
      have := phaseRoot_zpow_four_mul N.succ_ne_zero
      rw [show (12 * (N + 1) : ℤ) = 4 * (N.succ : ℕ) * 3 by push_cast; ring, zpow_mul, this]
      norm_num
    rw [zpow_add₀ ht, h5] at h4
    rw [h4]
    have := zpow_ne_zero (4 * (k - 1 - 2 * (N - m₁ : ℕ)) : ℤ) ht
    field_simp
  rw [h2, ← mul_sum, sum_antidiagonal_of_eq (by omega) (by omega) (inv_ne_zero hX0) h3, mul_ite,
    mul_zero]
  refine if_congr (by omega) ?_ rfl
  have h6 : (sineProduct (N + 1) (N - m₁) * sineProduct (N + 1) m₁ : ℂ) = (N + 1 : ℕ) := by
    exact_mod_cast sineProduct_mul_sineProduct (N := N + 1) (m := N - m₁) (n := m₁) (by omega)
  have h7 : phaseRoot (N + 1) ^ (2 * k * (k - N + 2 * m₁) : ℤ) =
      (phaseRoot (N + 1) ^ (2 * (k - 1) - 4 * (N - m₁ : ℕ) + 2 * (N + 1 : ℕ) : ℤ)) ^ k := by
    rw [← zpow_natCast (phaseRoot (N + 1) ^ _), ← zpow_mul, Nat.cast_sub h₁]
    congr 1
    push_cast
    ring
  have h8 : (sineProduct (N + 1) m₁ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sineProduct_pos_of_lt (by omega)).ne'
  have h9 : (sineProduct (N + 1) (N - m₁) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sineProduct_pos_of_lt (by omega)).ne'
  rw [h7, ← h6, mul_pow X⁻¹, show N - k - m₁ = N - m₁ - k by omega,
    show X ^ m₀ = X ^ (N - m₂) * X ^ k by rw [← pow_add]; congr 1; omega, inv_pow]
  field_simp

/-- If the sum over the corners of a crossing does not vanish, the numbers of its darts are those of
a state of the vertex sum. -/
theorem le_of_crossingSum_ne_zero {m : ZMod 4 → ℕ} (hm : ∀ j, m j ≤ N)
    (hsum : ((∑ j, m j : ℕ) : ZMod (N + 1)) = ((2 * N : ℕ) : ZMod (N + 1))) (hi : o i = false)
    (ho : ∀ j, o (j + 1) = !o j) (hu : ∀ j, u j ≠ 0)
    (h : ∀ j, u j = -(u (j + 1) * phaseRoot (N + 1) ^ (4 + 8 * m j : ℤ)))
    (hne : crossingSum N o u ≠ 0) : N ≤ m i + m (i + 2) ∧ ∑ j, m j = 2 * N := by
  have e₁ := h (i + 1)
  have e₂ := h (i + 2)
  rw [add_assoc, one_add_one_eq_two] at e₁
  rw [add_assoc, two_add_one_eq_three] at e₂
  have h1 : N ≤ m i + m (i + 2) := by
    by_contra hlt
    rw [crossingSum_eq_sum (hm i) (hm _) hi ho hu (h i) e₂] at hne
    refine hne (sum_eq_zero fun p hp => ?_)
    have := mem_antidiagonal.1 (mem_filter.1 hp).1
    have := (mem_filter.1 hp).2
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  rw [crossingSum_eq_of_add hk (hm i) (hm _) (hm _) hi ho hu (h i) e₁ e₂] at hne
  have h2 : k + m (i + 1) ≤ N := by
    by_contra h2
    exact hne (if_neg h2)
  refine ⟨h1, ?_⟩
  rw [sum_zmod_four _ i] at hsum ⊢
  have h3 := Int.eq_zero_of_abs_lt_dvd
    (Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 hsum)) (by
      have := hm (i + 3)
      rw [abs_lt]
      push_cast
      omega)
  omega

/-- **The sum over the corners of a crossing** at the colours of the regions that belong to a state
of the vertex sum. -/
theorem crossingSum_eq {m : ZMod 4 → ℕ} {Y : ZMod 4 → ℤ} (hm : ∀ j, m j ≤ N)
    (hi : o i = false) (ho : ∀ j, o (j + 1) = !o j)
    (hY : ∀ j, Y j = 2 * m j - N + Y (j + 1)) (hk : N ≤ m i + m (i + 2)) :
    crossingSum N o (fun j => phaseRoot (N + 1) ^ (4 * Y j)) =
      phaseRoot (N + 1) ^ (-2 * N ^ 2 + 4 * ((N - m i) * m (i + 3) + (N - m (i + 2)) * m (i + 1)) +
        4 * N * (m i + m (i + 2) - N) - 2 * (m i + m (i + 2) - N) ^ 2 + N * ∑ j, Y j : ℤ) *
      (sineProduct (N + 1) (m i) * sineProduct (N + 1) (m (i + 2)) /
        (sineProduct (N + 1) (m (i + 1)) * sineProduct (N + 1) (m (i + 3)) *
          sineProduct (N + 1) (m i + m (i + 2) - N))) := by
  have ht := phaseRoot_ne_zero (N + 1)
  have h1 : ∀ j, phaseRoot (N + 1) ^ (4 * Y j) =
      -(phaseRoot (N + 1) ^ (4 * Y (j + 1)) * phaseRoot (N + 1) ^ (4 + 8 * m j : ℤ)) := fun j => by
    have h2 : phaseRoot (N + 1) ^ (-(4 * (N + 1 : ℕ)) : ℤ) = -1 := by
      rw [zpow_neg, phaseRoot_zpow_four_mul N.succ_ne_zero]
      norm_num
    rw [← zpow_add₀ ht, hY j, neg_eq_neg_one_mul, ← h2, ← zpow_add₀ ht]
    push_cast
    ring_nf
  have e₁ := h1 (i + 1)
  have e₂ := h1 (i + 2)
  rw [add_assoc, one_add_one_eq_two] at e₁
  rw [add_assoc, two_add_one_eq_three] at e₂
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hk
  have y₀ := hY i
  have y₁ := hY (i + 1)
  have y₂ := hY (i + 2)
  have y₃ := hY (i + 3)
  rw [add_assoc, one_add_one_eq_two] at y₁
  rw [add_assoc, two_add_one_eq_three] at y₂
  rw [add_assoc, three_add_one_eq_four, show (4 : ZMod 4) = 0 from rfl, add_zero] at y₃
  have hk' : (k : ℤ) = m i + m (i + 2) - N := by omega
  have h3 : (m (i + 3) : ℤ) = 2 * N - m i - m (i + 1) - m (i + 2) := by omega
  rw [crossingSum_eq_of_add hk (hm i) (hm _) (hm _) hi ho (fun j => zpow_ne_zero _ ht) (h1 i) e₁
    e₂, if_pos (by omega), sum_zmod_four _ i, show N - k - m (i + 1) = m (i + 3) by omega, hk,
    Nat.add_sub_cancel_left, ← zpow_add₀ ht, ← zpow_add₀ ht, ← zpow_natCast (phaseRoot (N + 1) ^ _),
    ← zpow_natCast (phaseRoot (N + 1) ^ _), ← zpow_mul, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
    h3, hk', Nat.cast_sub (hm _), y₀, y₁, y₂]
  congr 2
  ring

end Crossing

end KashaevVolumeConjecture.CornerSum
