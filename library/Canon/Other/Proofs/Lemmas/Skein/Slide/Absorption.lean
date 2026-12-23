import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Int

/-!
# The slide over a Chebyshev combination

Let `X`, `Y`, `Z` be elements of an algebra with `X Y = q Y X + (1 - q⁻²) Z` and
`X Z = q⁻¹ Z X + (1 - q²) Y`, as a core `X`, a curve `Y` and their band sum satisfy in the skein
algebra of a punctured torus. Moving `S n (X)` to the right of `Y` then leaves the sum over `j < n`
of `[j + 1] S j (X)` times `Y` or `Z` according to the parity of `n - j`. So a functional which
kills the multiples of `Y` and `Z` by `S n (X)` does not tell the Kirby colour beside `Y` from the
Kirby colour beside `Z`: this is the handle slide, in a form that keeps track of parities.
-/

noncomputable section

open Polynomial

namespace Canon.Skein.Slide

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The quantum integer `[n + 1]` at `q`, as a value of a Chebyshev polynomial. -/
def weight (n : ℕ) : R := (Chebyshev.S R (n : ℤ)).eval ((q : R) + ↑q⁻¹)

/-- The first quantum integer is one. -/
theorem weight_zero : weight q 0 = 1 := by simp [weight]

/-- Quantum integers are symmetric in `q` and its inverse. -/
theorem weight_inv (n : ℕ) : weight q⁻¹ n = weight q n := by simp [weight, add_comm]

/-- The recursion of the quantum integers. -/
theorem weight_add_two (n : ℕ) :
    weight q (n + 2) = ((q : R) + ↑q⁻¹) * weight q (n + 1) - weight q n := by
  simp [weight, Chebyshev.S_add_two]

/-- A quantum integer from its predecessor. -/
theorem weight_succ (n : ℕ) :
    weight q (n + 1) = (↑q⁻¹ : R) * weight q n + (q : R) ^ (n + 1) := by
  induction n with
  | zero => simp [weight, add_comm]
  | succ n ih =>
    have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
    rw [weight_add_two, ih]
    linear_combination weight q n * hq

/-- A quantum integer with its denominator cleared. -/
theorem one_sub_sq_mul_weight (n : ℕ) :
    (1 - (q : R) ^ 2) * weight q n = (↑q⁻¹ : R) ^ n - (q : R) ^ (n + 2) := by
  induction n with
  | zero => simp [weight_zero]
  | succ n ih =>
    have hq : (↑q⁻¹ : R) * q = 1 := q.inv_mul
    rw [weight_succ]
    linear_combination (↑q⁻¹ : R) * ih - (q : R) ^ (n + 1) * hq

variable {B : Type*} [Ring B] [Algebra R B]

/-- The value at `X` of the Chebyshev polynomial `S n`. -/
def colour (R : Type*) [CommRing R] [Algebra R B] (X : B) (n : ℤ) : B :=
  aeval X (Chebyshev.S R n)

/-- The zeroth colour is the empty one. -/
theorem colour_zero (X : B) : colour R X 0 = 1 := by simp [colour]

/-- The first colour is the core itself. -/
theorem colour_one (X : B) : colour R X 1 = X := by simp [colour]

/-- The core times a colour is the sum of its two neighbours. -/
theorem mul_colour (X : B) (n : ℤ) :
    X * colour R X (n + 1) = colour R X (n + 2) + colour R X n := by
  simp [colour, Chebyshev.S_add_two]

/-- The sum left over when `S n (X)` is moved past `Y`: over `j < n`, `[j + 1] S j (X)` times `Y`
when `n - j` is even and times `Z` when it is odd. -/
def leftover (X : B) : B → B → ℕ → B
  | _, _, 0 => 0
  | Y, Z, n + 1 => leftover X Z Y n + weight q n • (Z * colour R X n)

/-- Inverting `q` does not change the leftover. -/
theorem leftover_inv (X : B) : ∀ (n : ℕ) (Y Z : B),
    leftover q⁻¹ X Y Z n = leftover q X Y Z n
  | 0, _, _ => rfl
  | n + 1, Y, Z => by rw [leftover, leftover, leftover_inv X n, weight_inv]

/-- The hypotheses of the slide: the two skein relations between a core and two curves. -/
structure Relations (X Y Z : B) : Prop where
  mul_first : X * Y = (q : R) • (Y * X) + (1 - (↑q⁻¹ : R) ^ 2) • Z
  mul_second : X * Z = (↑q⁻¹ : R) • (Z * X) + (1 - (q : R) ^ 2) • Y

/-- The relations are symmetric in the two curves with `q` inverted. -/
theorem Relations.swap {X Y Z : B} (h : Relations q X Y Z) : Relations q⁻¹ X Z Y :=
  ⟨by simpa using h.mul_second, by simpa using h.mul_first⟩

/-- Multiplying the leftover by the core gives its neighbours. -/
theorem mul_leftover (X : B) : ∀ (n : ℕ) (q : Rˣ) (Y Z : B), Relations q X Y Z →
    X * leftover q X Y Z (n + 1) =
      leftover q X Y Z (n + 2) + leftover q X Y Z n -
        (q : R) ^ (n + 1) • (Z * colour R X (n + 1)) -
        (q : R) ^ (n + 2) • (Y * colour R X n)
  | 0, q, Y, Z, h => by
    have hw : weight q 1 = (↑q⁻¹ : R) + q := by simp [weight, add_comm]
    simp only [leftover, weight_zero, hw, Nat.cast_zero, Nat.cast_one, zero_add, colour_zero,
      colour_one, mul_one, one_smul, h.mul_second]
    module
  | n + 1, q, Y, Z, h => by
    have ih := mul_leftover X n q⁻¹ Z Y h.swap
    simp only [leftover_inv] at ih
    have hX : X * (Z * colour R X (n + 1)) =
        (↑q⁻¹ : R) • (Z * colour R X (n + 2)) + (↑q⁻¹ : R) • (Z * colour R X n) +
          (1 - (q : R) ^ 2) • (Y * colour R X (n + 1)) := by
      rw [← mul_assoc, h.mul_second, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc,
        mul_colour, mul_add, smul_add]
    have e1 : leftover q X Y Z (n + 2) =
        leftover q X Z Y (n + 1) + weight q (n + 1) • (Z * colour R X (n + 1)) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, leftover]; norm_cast
    have e2 : leftover q X Y Z (n + 3) =
        leftover q X Z Y (n + 2) + weight q (n + 2) • (Z * colour R X (n + 2)) := by
      rw [show n + 3 = (n + 2) + 1 from rfl, leftover]; norm_cast
    have e3 : leftover q X Y Z (n + 1) =
        leftover q X Z Y n + weight q n • (Z * colour R X n) := rfl
    have w0 := weight_succ q (n + 1)
    have w1 : (↑q⁻¹ : R) * weight q (n + 1) = weight q n + (↑q⁻¹ : R) ^ (n + 2) := by
      have := weight_succ q⁻¹ n
      simp only [weight_inv, inv_inv] at this
      have hq : (↑q⁻¹ : R) * q = 1 := q.inv_mul
      linear_combination (↑q⁻¹ : R) * this + weight q n * hq
    have w2 := one_sub_sq_mul_weight q (n + 1)
    push_cast at *
    rw [show ((n : ℤ) + 1 + 1) = (n : ℤ) + 2 by ring,
      show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl, e1, e2, e3, mul_add,
      mul_smul_comm, hX, ih]
    match_scalars <;> first
      | ring1
      | linear_combination w0
      | linear_combination w1
      | linear_combination w2
      | linear_combination -w0

/-- Moving a colour of the core past a curve costs a power of `q` and the leftover. -/
theorem colour_mul (X : B) : ∀ (n : ℕ) (Y Z : B), Relations q X Y Z →
    colour R X n * Y =
      (q : R) ^ n • (Y * colour R X n) + (1 - (↑q⁻¹ : R) ^ 2) • leftover q X Y Z n
  | 0, Y, Z, _ => by simp [leftover, colour_zero]
  | 1, Y, Z, h => by
    simp [leftover, colour_zero, colour_one, weight_zero, h.mul_first]
  | n + 2, Y, Z, h => by
    have h1 := colour_mul X (n + 1) Y Z h
    have h0 := colour_mul X n Y Z h
    have hc : colour R X ((n + 2 : ℕ) : ℤ) = X * colour R X (n + 1 : ℕ) - colour R X (n : ℕ) := by
      push_cast
      rw [mul_colour]; abel
    have hm : X * colour R X ((n + 1 : ℕ) : ℤ) =
        colour R X ((n + 2 : ℕ) : ℤ) + colour R X (n : ℕ) := by rw [hc]; abel
    have hk : colour R X ((n + 2 : ℕ) : ℤ) * Y =
        X * (colour R X ((n + 1 : ℕ) : ℤ) * Y) - colour R X (n : ℕ) * Y := by
      rw [hc, sub_mul, mul_assoc]
    rw [hk, h1, h0, mul_add, mul_smul_comm, mul_smul_comm,
      mul_leftover X n q Y Z h, ← mul_assoc, h.mul_first, add_mul, smul_mul_assoc, smul_mul_assoc,
      mul_assoc Y X, hm, mul_add]
    have hq : (↑q⁻¹ : R) * q = 1 := q.inv_mul
    push_cast
    match_scalars <;> first
      | ring1
      | linear_combination ((q : R) ^ n * (↑q⁻¹ * q + 1)) * hq

/-- The leftover as a sum over the colours below `n`. -/
theorem leftover_eq_sum (X : B) : ∀ (n : ℕ) (Y Z : B),
    leftover q X Y Z n = ∑ j ∈ Finset.range n,
      weight q j • ((if Even (n + j) then Y else Z) * colour R X j)
  | 0, _, _ => rfl
  | n + 1, Y, Z => by
    rw [leftover, leftover_eq_sum X n, Finset.sum_range_succ]
    have hodd : ¬ Even (n + 1 + n) := by rintro ⟨k, hk⟩; omega
    rw [if_neg hodd]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n + 1 + j = n + j + 1 by ring]
    by_cases he : Even (n + j) <;> simp [he, Nat.even_add_one]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A functional killing the multiples of two curves by `S n (X)` kills both leftovers. -/
theorem map_leftover_eq_zero (f : B →ₗ[R] M) {X Y Z : B} (h : Relations q X Y Z) {n : ℕ}
    (hc : ∀ m : M, (1 - (↑q⁻¹ : R) ^ 2) • m = 0 → m = 0)
    (hl : f (colour R X n * Y) = 0) (hr : f (Y * colour R X n) = 0) :
    f (leftover q X Y Z n) = 0 := by
  refine hc _ ?_
  rw [colour_mul q X n Y Z h, map_add, map_smul, map_smul, hr, smul_zero, zero_add] at hl
  exact hl

/-- Where a functional kills a leftover, the weighted colours of one parity beside the first curve
have the value of those of the other parity beside the second. -/
theorem sum_parity_eq (f : B →ₗ[R] M) {X Y Z : B} {n : ℕ}
    (h : f (leftover q X Y Z n) = 0) :
    (∑ j ∈ (Finset.range n).filter (fun j => Even (n + j)),
        ((-1 : R) ^ j * weight q j) • f (Y * colour R X j)) =
      ∑ j ∈ (Finset.range n).filter (fun j => ¬ Even (n + j)),
        ((-1 : R) ^ j * weight q j) • f (Z * colour R X j) := by
  rw [leftover_eq_sum] at h
  simp only [map_sum, map_smul] at h
  rw [← Finset.sum_filter_add_sum_filter_not _ fun j => Even (n + j)] at h
  have hsign : ∀ j, (-1 : R) ^ j = if Even (n + j) then (-1) ^ n else -(-1) ^ n := by
    intro j
    by_cases he : Even (n + j)
    · rw [if_pos he]
      have : (-1 : R) ^ (n + j) = 1 := he.neg_one_pow
      have h2 : (-1 : R) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      rw [pow_add] at this
      linear_combination (-1 : R) ^ n * this - (-1 : R) ^ j * h2
    · rw [if_neg he]
      have : (-1 : R) ^ (n + j) = -1 := (Nat.not_even_iff_odd.1 he).neg_one_pow
      have h2 : (-1 : R) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      rw [pow_add] at this
      linear_combination (-1 : R) ^ n * this - (-1 : R) ^ j * h2
  have hY : ∀ j ∈ (Finset.range n).filter (fun j => Even (n + j)),
      ((-1 : R) ^ j * weight q j) • f (Y * colour R X j) =
        (-1 : R) ^ n • weight q j • f ((if Even (n + j) then Y else Z) * colour R X j) := by
    intro j hj
    have he := (Finset.mem_filter.1 hj).2
    rw [hsign, if_pos he, if_pos he, smul_smul]
  have hZ : ∀ j ∈ (Finset.range n).filter (fun j => ¬ Even (n + j)),
      ((-1 : R) ^ j * weight q j) • f (Z * colour R X j) =
        (-(-1 : R) ^ n) • weight q j • f ((if Even (n + j) then Y else Z) * colour R X j) := by
    intro j hj
    have he := (Finset.mem_filter.1 hj).2
    rw [hsign, if_neg he, if_neg he, smul_smul]
  rw [Finset.sum_congr rfl hY, Finset.sum_congr rfl hZ, ← Finset.smul_sum, ← Finset.smul_sum,
    neg_smul, eq_neg_iff_add_eq_zero, ← smul_add, h, smul_zero]

/-- The handle slide for the coloured combinations. Where a functional kills both leftovers, the
colours below `n`, weighted by the values of the unknot and a sign `s ^ j`, take beside the first
curve `s` times their value beside the second. -/
theorem sum_signed_eq (f : B →ₗ[R] M) {X Y Z : B} {n : ℕ} {s : R} (hs : s * s = 1)
    (h₁ : f (leftover q X Y Z n) = 0) (h₂ : f (leftover q X Z Y n) = 0) :
    (∑ j ∈ Finset.range n, (s ^ j * ((-1) ^ j * weight q j)) • f (Y * colour R X j)) =
      s • ∑ j ∈ Finset.range n, (s ^ j * ((-1) ^ j * weight q j)) • f (Z * colour R X j) := by
  have hp : ∀ k : ℕ, Even k → s ^ k = 1 := by
    rintro k ⟨l, rfl⟩
    rw [← two_mul, pow_mul, sq, hs, one_pow]
  have hodd : ∀ k : ℕ, ¬ Even k → s ^ k = s := by
    intro k hk
    obtain ⟨l, rfl⟩ := Nat.not_even_iff_odd.1 hk
    rw [pow_succ, hp _ (even_two_mul l), one_mul]
  have he : ∀ j, Even (n + j) → s ^ j = s ^ n := by
    intro j hj
    have := hp _ hj
    rw [pow_add] at this
    linear_combination s ^ n * this - s ^ j * hp _ (even_two_mul n) + s ^ j * (by
      rw [two_mul, pow_add] : s ^ (2 * n) = s ^ n * s ^ n)
  have ho : ∀ j, ¬ Even (n + j) → s ^ j = s * s ^ n := by
    intro j hj
    have := hodd _ hj
    rw [pow_add] at this
    linear_combination s ^ n * this - s ^ j * hp _ (even_two_mul n) + s ^ j * (by
      rw [two_mul, pow_add] : s ^ (2 * n) = s ^ n * s ^ n)
  rw [← Finset.sum_filter_add_sum_filter_not _ fun j => Even (n + j),
    ← Finset.sum_filter_add_sum_filter_not (Finset.range n) fun j => Even (n + j)]
  have e : ∀ (P : ℕ → Prop) [DecidablePred P] (t : R) (W : B),
      (∀ j, P j → s ^ j = t) → ∑ j ∈ (Finset.range n).filter P,
        (s ^ j * ((-1) ^ j * weight q j)) • f (W * colour R X j) =
      t • ∑ j ∈ (Finset.range n).filter P,
        ((-1) ^ j * weight q j) • f (W * colour R X j) := by
    intro P _ t W ht
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [smul_smul, ht j (Finset.mem_filter.1 hj).2]
  rw [e _ _ Y he, e _ _ Y ho, e _ _ Z he, e _ _ Z ho, sum_parity_eq q f h₁,
    ← sum_parity_eq q f h₂, smul_add, smul_smul, smul_smul, ← mul_assoc, hs, one_mul, add_comm]

end Canon.Skein.Slide
