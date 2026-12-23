import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two sums at a root of unity

The inner sum of a double twist knot is `∑ Pᵢ(x) Pᵢ(y) / S(i)⁴`, with the products `Pᵢ` of a band
and `S(i)` the product of `2 sin (π m / N)` over `1 ≤ m ≤ i`.  Its terms change their signs.  Up to
a constant factor it is the sum of the positive weights `(S(s) / (S(s-x) S(s-y) S(x+y-s)))²`.  This
holds over every commutative ring, with colours that are integers up to elements of square zero, so
for the derivatives of the two sums too.

Both sums satisfy the same linear relation between the four corners of a cell of the square of the
colours, and they are proportional on two sides of the square.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.bracket`: the difference of a unit and its inverse.
* `KashaevVolumeConjecture.DoubleTwist.productSum`: the sum of the products.
* `KashaevVolumeConjecture.DoubleTwist.weightSum`: the sum of the weights.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.cellCoeff_mul_productSum`, `cellCoeff_mul_weightSum`: the
  relation of a cell.
* `KashaevVolumeConjecture.DoubleTwist.productSum_mul_weightSum`: the two sums are proportional.
-/

open Finset

namespace KashaevVolumeConjecture.DoubleTwist

noncomputable section

variable {R : Type*} [CommRing R]

/-- The difference of a unit and its inverse. -/
def bracket (u : Rˣ) : R := u - (u⁻¹ : Rˣ)

/-- The sum of a unit and its inverse. -/
def cobracket (u : Rˣ) : R := u + (u⁻¹ : Rˣ)

variable (u v w : Rˣ)

/-- The product of two sines as a difference of cosines. -/
theorem bracket_mul_bracket : bracket u * bracket v = cobracket (u * v) - cobracket (u * v⁻¹) := by
  simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
  ring

/-- The product of two cosines as a sum of cosines. -/
theorem cobracket_mul_cobracket :
    cobracket u * cobracket v = cobracket (u * v) + cobracket (u * v⁻¹) := by
  simp only [cobracket, mul_inv, inv_inv, Units.val_mul]
  ring

/-- The product of a cosine and a sine as a difference of sines. -/
theorem cobracket_mul_bracket : cobracket u * bracket v = bracket (u * v) - bracket (u * v⁻¹) := by
  simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
  ring

/-- The cosine is even. -/
theorem cobracket_inv : cobracket u⁻¹ = cobracket u := by
  rw [cobracket, cobracket, inv_inv, add_comm]

/-- The sine is odd. -/
theorem bracket_inv : bracket u⁻¹ = -bracket u := by
  rw [bracket, bracket, inv_inv, neg_sub]

/-- The bracket changes its sign with its argument. -/
theorem bracket_neg : bracket (-u) = -bracket u := by
  rw [bracket, bracket, inv_neg, Units.val_neg, Units.val_neg]
  ring

/-- The cobracket at `1`. -/
theorem cobracket_one : cobracket (1 : Rˣ) = 2 := by
  rw [cobracket, inv_one, Units.val_one, one_add_one_eq_two]

/-- The square of the bracket by the doubled argument. -/
theorem bracket_sq : bracket u ^ 2 = cobracket (u * u) - 2 := by
  rw [pow_two, bracket_mul_bracket, mul_inv_cancel, cobracket_one]

/-- The square of the cobracket by the doubled argument. -/
theorem cobracket_sq : cobracket u ^ 2 = cobracket (u * u) + 2 := by
  rw [pow_two, cobracket_mul_cobracket, mul_inv_cancel, cobracket_one]

/-- The coefficient in the relation of a cell. -/
def cellCoeff (u v : Rˣ) : R := 8 - cobracket (u * v⁻¹) * (cobracket u * cobracket v)

/-- The coefficient of a cell by cobrackets. -/
theorem cellCoeff_eq : cellCoeff u v =
    8 - cobracket (u * v⁻¹) * (cobracket (u * v) + cobracket (u * v⁻¹)) := by
  rw [cellCoeff, cobracket_mul_cobracket]

/-- The coefficient of a cell with one argument inverted, by cobrackets. -/
theorem cellCoeff_inv_eq : cellCoeff u v⁻¹ =
    8 - cobracket (u * v) * (cobracket (u * v) + cobracket (u * v⁻¹)) := by
  rw [cellCoeff_eq, inv_inv, add_comm]

/-- The identity behind the relation for the weights. -/
theorem cellCoeff_identity' : cellCoeff u v * (bracket w ^ 2 + bracket (u * v * w⁻¹) ^ 2) -
      cellCoeff u v⁻¹ * (bracket (w * v⁻¹) ^ 2 + bracket (w * u⁻¹) ^ 2) =
    -4 * ((bracket w * bracket (u * v * w⁻¹)) ^ 2 -
      (bracket (w * u⁻¹) * bracket (w * v⁻¹)) ^ 2) := by
  have h1 : bracket w ^ 2 + bracket (u * v * w⁻¹) ^ 2 =
      cobracket (w * w * (u * v)⁻¹) * cobracket (u * v) - 4 := by
    simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (-(w + (w⁻¹ : Rˣ)) ^ 2 : R) * (u * (u⁻¹ : Rˣ) * v.mul_inv + u.mul_inv) -
      4 * w.mul_inv
  have h2 : bracket (w * v⁻¹) ^ 2 + bracket (w * u⁻¹) ^ 2 =
      cobracket (w * w * (u * v)⁻¹) * cobracket (u * v⁻¹) - 4 := by
    simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination
      (-(w ^ 2 * (v⁻¹ : Rˣ) ^ 2 + (w⁻¹ : Rˣ) ^ 2 * v ^ 2 + 2 * w * (w⁻¹ : Rˣ)) : R) * u.mul_inv -
        (w ^ 2 * (u⁻¹ : Rˣ) ^ 2 + (w⁻¹ : Rˣ) ^ 2 * u ^ 2 + 2 * w * (w⁻¹ : Rˣ) : R) *
        v.mul_inv - 4 * w.mul_inv
  have h3 : bracket w * bracket (u * v * w⁻¹) =
      cobracket (u * v) - cobracket (w * w * (u * v)⁻¹) := by
    simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (u * v + (u⁻¹ : Rˣ) * (v⁻¹ : Rˣ) : R) * w.mul_inv
  have h4 : bracket (w * u⁻¹) * bracket (w * v⁻¹) =
      cobracket (w * w * (u * v)⁻¹) - cobracket (u * v⁻¹) := by
    simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (-(u * (v⁻¹ : Rˣ) + (u⁻¹ : Rˣ) * v) : R) * w.mul_inv
  rw [h1, h2, h3, h4, cellCoeff_eq, cellCoeff_inv_eq]
  ring

/-- The identity behind the relation for the products. -/
theorem cellCoeff_identity : cellCoeff u v * (bracket (u * w) * bracket (v * w) +
      bracket (u * w⁻¹) * bracket (v * w⁻¹)) - cellCoeff u v⁻¹ *
      (bracket (u * w⁻¹) * bracket (v * w) + bracket (u * w) * bracket (v * w⁻¹)) =
    2 * (cobracket u * cobracket v) * (bracket (u * w) * bracket (u * w⁻¹) *
      (bracket (v * w) * bracket (v * w⁻¹)) - bracket w ^ 4) := by
  have h1 : bracket (u * w) * bracket (v * w) + bracket (u * w⁻¹) * bracket (v * w⁻¹) =
      cobracket (u * v) * cobracket (w * w) - 2 * cobracket (u * v⁻¹) := by
    simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (-2 * (u * (v⁻¹ : Rˣ) + (u⁻¹ : Rˣ) * v) : R) * w.mul_inv
  have h2 : bracket (u * w⁻¹) * bracket (v * w) + bracket (u * w) * bracket (v * w⁻¹) =
      2 * cobracket (u * v) - cobracket (u * v⁻¹) * cobracket (w * w) := by
    simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (2 * (u * v + (u⁻¹ : Rˣ) * (v⁻¹ : Rˣ)) : R) * w.mul_inv
  have h3 : ∀ u : Rˣ, bracket (u * w) * bracket (u * w⁻¹) =
      cobracket (u * u) - cobracket (w * w) := fun u => by
    simp only [bracket, cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (u * u + (u⁻¹ : Rˣ) * (u⁻¹ : Rˣ) : R) * w.mul_inv -
      (w * w + (w⁻¹ : Rˣ) * (w⁻¹ : Rˣ) : R) * u.mul_inv
  have h4 : cobracket (u * u) + cobracket (v * v) = cobracket (u * v) * cobracket (u * v⁻¹) := by
    simp only [cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (-(u * u + (u⁻¹ : Rˣ) * (u⁻¹ : Rˣ)) : R) * v.mul_inv -
      (v * v + (v⁻¹ : Rˣ) * (v⁻¹ : Rˣ) : R) * u.mul_inv
  have h5 : cobracket (u * u) * cobracket (v * v) =
      cobracket (u * v) ^ 2 + cobracket (u * v⁻¹) ^ 2 - 4 := by
    simp only [cobracket, mul_inv, inv_inv, Units.val_mul]
    linear_combination (-4 * u * (u⁻¹ : Rˣ) : R) * v.mul_inv - (4 : R) * u.mul_inv
  have h6 : bracket w ^ 4 = (cobracket (w * w) - 2) ^ 2 := by
    rw [← bracket_sq, ← pow_mul]
  rw [h1, h2, h3, h3, h6, cellCoeff_eq, cellCoeff_inv_eq, cobracket_mul_cobracket u v]
  linear_combination (2 * (cobracket (u * v) + cobracket (u * v⁻¹)) : R) *
    (cobracket (w * w) * h4 - h5)

variable {z : Rˣ} {n : ℕ} {S T : ℕ → R}

/-- The product of the brackets of `u * z ^ j` for `0 < |j| ≤ i`. -/
def sideProduct (z u : Rˣ) (i : ℕ) : R :=
  ∏ m ∈ range i, bracket (u * z ^ (m + 1)) * bracket (u * (z ^ (m + 1))⁻¹)

/-- The product of the brackets of `u * z ^ j` for `-i < j ≤ i`. -/
def bracketProduct (z u : Rˣ) (i : ℕ) : R :=
  ∏ m ∈ range i, bracket (u * z ^ (m + 1)) * bracket (u * (z ^ m)⁻¹)

/-- The recursion of the product over both sides. -/
theorem sideProduct_succ (z u : Rˣ) (i : ℕ) : sideProduct z u (i + 1) = sideProduct z u i *
    (bracket (u * z ^ (i + 1)) * bracket (u * (z ^ (i + 1))⁻¹)) := prod_range_succ _ _

/-- The last factor of the product of brackets. -/
theorem bracketProduct_succ (z u : Rˣ) (i : ℕ) :
    bracketProduct z u (i + 1) = bracket u * sideProduct z u i * bracket (u * z ^ (i + 1)) := by
  rw [bracketProduct, sideProduct, prod_mul_distrib, prod_mul_distrib, prod_range_succ,
    prod_range_succ' (fun m => bracket (u * (z ^ m)⁻¹)), pow_zero, inv_one, mul_one]
  ring

/-- The last factor of the shifted product of brackets. -/
theorem bracketProduct_div_succ (z u : Rˣ) (i : ℕ) : bracketProduct z (u * z⁻¹) (i + 1) =
    bracket u * sideProduct z u i * bracket (u * (z ^ (i + 1))⁻¹) := by
  have h1 : ∀ m, u * z⁻¹ * z ^ (m + 1) = u * z ^ m := fun m => by
    rw [mul_assoc, pow_succ', inv_mul_cancel_left]
  have h2 : ∀ m, u * z⁻¹ * (z ^ m)⁻¹ = u * (z ^ (m + 1))⁻¹ := fun m => by
    rw [mul_assoc, ← mul_inv, pow_succ']
  simp only [bracketProduct, h1, h2]
  rw [sideProduct, prod_mul_distrib, prod_mul_distrib, prod_range_succ (fun m =>
    bracket (u * (z ^ (m + 1))⁻¹)), prod_range_succ' (fun m => bracket (u * z ^ m)), pow_zero,
    mul_one]
  ring

/-- The sum of the products of two bands, with `T i` the inverse of the product of the brackets of
`z, …, z ^ i`. -/
def productSum (z : Rˣ) (n : ℕ) (T : ℕ → R) (u v : Rˣ) : R :=
  ∑ i ∈ range (n + 1), bracketProduct z u i * bracketProduct z v i * T i ^ 4

/-- **The relation of a cell** for the sum of the products. -/
theorem cellCoeff_mul_productSum (hT0 : T 0 = 1)
    (hT : ∀ i < n, T (i + 1) * bracket (z ^ (i + 1)) = T i)
    (hv : bracket v * sideProduct z v n = 0) :
    cellCoeff u v * (productSum z n T u v + productSum z n T (u * z⁻¹) (v * z⁻¹)) =
      cellCoeff u v⁻¹ * (productSum z n T (u * z⁻¹) v + productSum z n T u (v * z⁻¹)) := by
  set V : ℕ → R := fun i =>
    bracket u * sideProduct z u i * (bracket v * sideProduct z v i) * T i ^ 4 with hV
  have h : ∀ i ∈ range n, cellCoeff u v * (bracketProduct z u (i + 1) * bracketProduct z v (i + 1) *
      T (i + 1) ^ 4 + bracketProduct z (u * z⁻¹) (i + 1) * bracketProduct z (v * z⁻¹) (i + 1) *
      T (i + 1) ^ 4) - cellCoeff u v⁻¹ * (bracketProduct z (u * z⁻¹) (i + 1) *
      bracketProduct z v (i + 1) * T (i + 1) ^ 4 + bracketProduct z u (i + 1) *
      bracketProduct z (v * z⁻¹) (i + 1) * T (i + 1) ^ 4) =
      2 * (cobracket u * cobracket v) * (V (i + 1) - V i) := by
    intro i hi
    have h1 := cellCoeff_identity u v (z ^ (i + 1))
    have h2 := hT i (mem_range.1 hi)
    simp only [hV]
    rw [bracketProduct_div_succ z u, bracketProduct_div_succ z v, bracketProduct_succ,
      bracketProduct_succ, sideProduct_succ, sideProduct_succ, ← h2]
    linear_combination (bracket u * sideProduct z u i * (bracket v * sideProduct z v i) *
      T (i + 1) ^ 4) * h1
  have h0 : V 0 = cobracket (u * v) - cobracket (u * v⁻¹) := by
    simp [hV, sideProduct, hT0, bracket_mul_bracket]
  have hn : V n = 0 := by simp only [hV, hv, mul_zero, zero_mul]
  have hb : ∀ u : Rˣ, bracketProduct z u 0 = 1 := fun u => prod_range_zero _
  have key := sum_congr rfl h
  rw [← mul_sum, sum_range_sub, h0, hn] at key
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib] at key
  simp only [productSum, sum_range_succ' _ n, hb, hT0]
  have h3 := cellCoeff_eq u v
  have h4 := cellCoeff_inv_eq u v
  have h5 := cobracket_mul_cobracket u v
  linear_combination key + 2 * h3 - 2 * h4 -
    2 * (cobracket (u * v) - cobracket (u * v⁻¹)) * h5

/-- `σ m` is the inverse of the product of the brackets of `u * z, …, u * z ^ m`, up to a constant
factor.  For negative `m` it is a product of brackets. -/
def IsInverseProduct (z u : Rˣ) (n : ℕ) (σ : ℤ → R) : Prop :=
  ∀ m : ℤ, m ≤ n → σ (m - 1) = bracket (z ^ m * u) * σ m

variable {u v} {x y : Rˣ} {σ₁ σ₂ σ₃ : ℤ → R}

/-- Inverse products at negative places have square zero. -/
theorem IsInverseProduct.sq_eq_zero (h : IsInverseProduct z u n σ₁) (hu : bracket u ^ 2 = 0) {m : ℤ}
    (hm : m < 0) : σ₁ m ^ 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -1 - k := ⟨(-1 - m).toNat, by omega⟩
  induction k with
  | zero =>
    have h1 := h 0 (by omega)
    rw [zpow_zero, one_mul] at h1
    rw [Nat.cast_zero, sub_zero, ← zero_sub, h1, mul_pow, hu, zero_mul]
  | succ k ih =>
    rw [show (-1 - (k + 1 : ℕ) : ℤ) = -1 - k - 1 by push_cast; ring, h _ (by omega), mul_pow,
      ih (by omega), mul_zero]

/-- The sum of the positive weights: `S s` is a product of brackets, the other factors are inverses
of such products, see `IsInverseProduct`. -/
def weightSum (n : ℕ) (S : ℕ → R) (σ₁ σ₂ σ₃ : ℤ → R) (a b : ℤ) : R :=
  ∑ s ∈ range (n + 1), (S s * σ₁ (s - a) * σ₂ (s - b) * σ₃ (a + b - s)) ^ 2

/-- **The relation of a cell** for the sum of the weights. -/
theorem cellCoeff_mul_weightSum (hz : z ^ (n + 1) = -1) (hx : bracket x ^ 2 = 0)
    (hy : bracket y ^ 2 = 0) (hS : ∀ s, S (s + 1) = bracket (z ^ (s + 1)) * S s)
    (h₁ : IsInverseProduct z x⁻¹ n σ₁) (h₂ : IsInverseProduct z y⁻¹ n σ₂)
    (h₃ : IsInverseProduct z (x * y) n σ₃) {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hb' : b ≤ n) :
    cellCoeff (z ^ a * x) (z ^ b * y) *
        (weightSum n S σ₁ σ₂ σ₃ a b + weightSum n S σ₁ σ₂ σ₃ (a - 1) (b - 1)) =
      cellCoeff (z ^ a * x) (z ^ b * y)⁻¹ *
        (weightSum n S σ₁ σ₂ σ₃ (a - 1) b + weightSum n S σ₁ σ₂ σ₃ a (b - 1)) := by
  have hx' : bracket x⁻¹ ^ 2 = 0 := by rw [bracket_inv, neg_sq, hx]
  have hy' : bracket y⁻¹ ^ 2 = 0 := by rw [bracket_inv, neg_sq, hy]
  have hSn : S (n + 1) = 0 := by
    rw [hS, hz, bracket_neg, bracket, inv_one, sub_self, neg_zero, zero_mul]
  set t : ℕ → R := fun s => S s * σ₁ (s + 1 - a) * σ₂ (s + 1 - b) * σ₃ (a + b - 1 - s) with ht
  set F : ℕ → R := fun s => (S s * σ₁ (s - a) * σ₂ (s - b) * σ₃ (a + b - s)) ^ 2 with hF
  set G : ℕ → R := fun s => (S s * σ₁ (s - a) * σ₂ (s - b) * σ₃ (a + b - 1 - s)) ^ 2 with hG
  have e1 : ∀ s ≤ n, σ₁ (s - a) = bracket (z ^ (s + 1) * (z ^ a * x)⁻¹) * σ₁ (s + 1 - a) := by
    intro s hs
    have h := h₁ (s + 1 - a) (by omega)
    rw [show (s + 1 - a - 1 : ℤ) = s - a by ring] at h
    rw [h, zpow_sub, mul_inv, mul_assoc, ← Nat.cast_succ, zpow_natCast]
  have e2 : ∀ s ≤ n, σ₂ (s - b) = bracket (z ^ (s + 1) * (z ^ b * y)⁻¹) * σ₂ (s + 1 - b) := by
    intro s hs
    have h := h₂ (s + 1 - b) (by omega)
    rw [show (s + 1 - b - 1 : ℤ) = s - b by ring] at h
    rw [h, zpow_sub, mul_inv, mul_assoc, ← Nat.cast_succ, zpow_natCast]
  have e3 : ∀ s : ℕ, σ₁ (s + 1 - a) ^ 2 * σ₃ (a + b - 2 - s) ^ 2 = σ₁ (s + 1 - a) ^ 2 *
      (bracket (z ^ a * x * (z ^ b * y) * (z ^ (s + 1))⁻¹) * σ₃ (a + b - 1 - s)) ^ 2 := by
    intro s
    obtain hs | hs := le_or_gt (a + b - 1 - s) n
    · have h := h₃ (a + b - 1 - s) hs
      rw [show (a + b - 1 - s - 1 : ℤ) = a + b - 2 - s by ring] at h
      have h' : z ^ a * x * (z ^ b * y) * (z ^ (s + 1))⁻¹ = z ^ (a + b - 1 - s) * (x * y) := by
        rw [mul_mul_mul_comm, ← zpow_add, mul_right_comm, ← zpow_natCast, ← zpow_neg, ← zpow_add]
        congr 2
        push_cast
        ring
      rw [h, h']
    · rw [h₁.sq_eq_zero hx' (by omega), zero_mul, zero_mul]
  have hF1 : ∀ s, F (s + 1) = (bracket (z ^ (s + 1)) * t s) ^ 2 := fun s => by
    simp only [hF, ht, hS]
    rw [show (a + b - (s + 1 : ℕ) : ℤ) = a + b - 1 - s by push_cast; ring]
    push_cast
    ring
  have h₀ : ∀ c : R, (S 0 * σ₁ ((0 : ℕ) - a) * c) ^ 2 = 0 := fun c => by
    rw [mul_pow, mul_pow, h₁.sq_eq_zero hx' (by push_cast; omega), mul_zero, zero_mul]
  have h00 : weightSum n S σ₁ σ₂ σ₃ a b =
      ∑ s ∈ range (n + 1), (bracket (z ^ (s + 1)) * t s) ^ 2 := by
    have h := sum_range_succ' F (n + 1)
    have h1 : F (n + 1) = 0 := by simp only [hF, hSn, zero_mul, zero_pow two_ne_zero]
    have h2 : F 0 = 0 := by simp only [hF, mul_assoc]; rw [← mul_assoc, h₀]
    rw [sum_range_succ, h1, h2, add_zero, add_zero] at h
    exact h.trans (sum_congr rfl fun s _ => hF1 s)
  have h10 : weightSum n S σ₁ σ₂ σ₃ (a - 1) b =
      ∑ s ∈ range (n + 1), (bracket (z ^ (s + 1) * (z ^ b * y)⁻¹) * t s) ^ 2 := by
    refine sum_congr rfl fun s hs => ?_
    rw [e2 s (by rw [mem_range] at hs; omega), show (s - (a - 1) : ℤ) = s + 1 - a by ring,
      show (a - 1 + b - s : ℤ) = a + b - 1 - s by ring]
    ring
  have h01 : weightSum n S σ₁ σ₂ σ₃ a (b - 1) =
      ∑ s ∈ range (n + 1), (bracket (z ^ (s + 1) * (z ^ a * x)⁻¹) * t s) ^ 2 := by
    refine sum_congr rfl fun s hs => ?_
    rw [e1 s (by rw [mem_range] at hs; omega), show (s - (b - 1) : ℤ) = s + 1 - b by ring,
      show (a + (b - 1) - s : ℤ) = a + b - 1 - s by ring]
    ring
  have h11 : weightSum n S σ₁ σ₂ σ₃ (a - 1) (b - 1) = ∑ s ∈ range (n + 1),
      (bracket (z ^ a * x * (z ^ b * y) * (z ^ (s + 1))⁻¹) * t s) ^ 2 := by
    refine sum_congr rfl fun s _ => ?_
    rw [show (s - (a - 1) : ℤ) = s + 1 - a by ring, show (s - (b - 1) : ℤ) = s + 1 - b by ring,
      show (a - 1 + (b - 1) - s : ℤ) = a + b - 2 - s by ring]
    linear_combination (S s * σ₂ (s + 1 - b)) ^ 2 * e3 s
  have hG : ∑ s ∈ range (n + 1), ((bracket (z ^ (s + 1)) *
      bracket (z ^ a * x * (z ^ b * y) * (z ^ (s + 1))⁻¹) * t s) ^ 2 -
        (bracket (z ^ (s + 1) * (z ^ a * x)⁻¹) * bracket (z ^ (s + 1) * (z ^ b * y)⁻¹) * t s) ^ 2) =
          0 := by
    have h := sum_range_sub G (n + 1)
    have h1 : G (n + 1) = 0 := by simp only [hG, hSn, zero_mul, zero_pow two_ne_zero]
    have h2 : G 0 = 0 := by simp only [hG, mul_assoc]; rw [← mul_assoc, h₀]
    rw [h1, h2, sub_zero] at h
    refine (sum_congr rfl fun s hs => ?_).trans h
    have h3 := e1 s (by rw [mem_range] at hs; omega)
    have h4 := e2 s (by rw [mem_range] at hs; omega)
    simp only [hG, h3, h4, hS]
    rw [show (a + b - 1 - (s + 1 : ℕ) : ℤ) = a + b - 2 - s by push_cast; ring]
    push_cast
    linear_combination -(bracket (z ^ (s + 1)) * S s * σ₂ (s + 1 - b)) ^ 2 * e3 s
  rw [h00, h10, h01, h11, ← sub_eq_zero, ← mul_zero (-4 : R), ← hG]
  simp only [mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  linear_combination t s ^ 2 * cellCoeff_identity' (z ^ a * x) (z ^ b * y) (z ^ (s + 1))

/-- The product of brackets is even. -/
theorem bracketProduct_neg (z u : Rˣ) (i : ℕ) : bracketProduct z (-u) i = bracketProduct z u i :=
  prod_congr rfl fun m _ => by rw [neg_mul, neg_mul, bracket_neg, bracket_neg, neg_mul_neg]

/-- The sum of products is symmetric in its two arguments. -/
theorem productSum_comm (z : Rˣ) (n : ℕ) (T : ℕ → R) (u v : Rˣ) :
    productSum z n T u v = productSum z n T v u :=
  sum_congr rfl fun i _ => by rw [mul_comm (bracketProduct z u i)]

/-- The sum of weights is symmetric in its two colours. -/
theorem weightSum_comm (n : ℕ) (S : ℕ → R) (σ₁ σ₂ σ₃ : ℤ → R) (a b : ℤ) :
    weightSum n S σ₁ σ₂ σ₃ a b = weightSum n S σ₂ σ₁ σ₃ b a :=
  sum_congr rfl fun s _ => by rw [mul_right_comm (S s), add_comm a b]

/-- The sum of the products on one side of the square of the colours. -/
theorem bracket_sq_mul_productSum (h2 : IsUnit (2 : R)) (hx : bracket x ^ 2 = 0) (hT0 : T 0 = 1)
    (hT : ∀ i < n, T (i + 1) * bracket (z ^ (i + 1)) = T i)
    (hv : bracket v * sideProduct z v n = 0) :
    bracket (x * v) ^ 2 * productSum z n T (x * z⁻¹) v =
      bracket v ^ 2 * productSum z n T (x * z⁻¹) (v * z⁻¹) := by
  have key := cellCoeff_mul_productSum x v hT0 hT hv
  have hb : ∀ u : Rˣ, bracketProduct z u 0 = 1 := fun u => prod_range_zero _
  have h1 : ∀ v, productSum z n T x v + productSum z n T (x * z⁻¹) v = 2 := fun v => by
    rw [productSum, productSum, ← sum_add_distrib, sum_range_succ', sum_eq_zero, hb, hb, hb, hT0]
    · norm_num
    intro i _
    have h := cobracket_mul_bracket (z ^ (i + 1)) x
    rw [show z ^ (i + 1) * x⁻¹ = (x * (z ^ (i + 1))⁻¹)⁻¹ by rw [mul_inv, inv_inv, mul_comm],
      bracket_inv, mul_comm (z ^ (i + 1))] at h
    rw [bracketProduct_succ, bracketProduct_div_succ]
    linear_combination (sideProduct z x i * cobracket (z ^ (i + 1)) * bracketProduct z v (i + 1) *
      T (i + 1) ^ 4) * hx - bracket x * sideProduct z x i * bracketProduct z v (i + 1) *
        T (i + 1) ^ 4 * h
  have h3 : ∀ v, bracket x * productSum z n T (x * z⁻¹) v = bracket x := fun v => by
    rw [productSum, mul_sum, sum_range_succ', sum_eq_zero, hb, hb, hT0]
    · ring
    intro i _
    rw [bracketProduct_div_succ]
    linear_combination (sideProduct z x i * bracket (x * (z ^ (i + 1))⁻¹) *
      bracketProduct z v (i + 1) * T (i + 1) ^ 4) * hx
  have h4 : cobracket x ^ 2 = 4 := by
    rw [cobracket_sq, ← sub_add_cancel (cobracket (x * x)) 2, ← bracket_sq, hx]
    norm_num
  have h5 := cobracket_mul_cobracket x v
  have h6 := bracket_mul_bracket x v
  have h7 : cobracket v ^ 2 = bracket v ^ 2 + 4 := by
    rw [cobracket_sq, bracket_sq]
    ring
  have h8 : 2 * bracket (x * v) = bracket x * cobracket v + cobracket x * bracket v := by
    have h := cobracket_mul_bracket v x
    rw [show v * x⁻¹ = (x * v⁻¹)⁻¹ by rw [mul_inv, inv_inv, mul_comm], bracket_inv, mul_comm v] at h
    linear_combination -h - cobracket_mul_bracket x v
  have h9 : 2 * (cobracket x * cobracket v * (bracket x * bracket v)) + 4 * bracket v ^ 2 *
      (productSum z n T (x * z⁻¹) v - productSum z n T (x * z⁻¹) (v * z⁻¹)) = 0 := by
    rw [cellCoeff, cellCoeff, inv_inv, cobracket_inv] at key
    linear_combination key + 2 * cobracket x * cobracket v * h6 +
      (productSum z n T (x * z⁻¹) v - productSum z n T (x * z⁻¹) (v * z⁻¹)) *
        (cobracket x * cobracket v * h5 - 4 * h7 - cobracket v ^ 2 * h4) -
      (8 - cobracket (x * v⁻¹) * (cobracket x * cobracket v)) * h1 v +
      (8 - cobracket (x * v) * (cobracket x * cobracket v)) * h1 (v * z⁻¹)
  refine (h2.mul h2).mul_left_cancel ?_
  linear_combination (2 * bracket (x * v) + bracket x * cobracket v + cobracket x * bracket v) *
    productSum z n T (x * z⁻¹) v * h8 + cobracket v ^ 2 * productSum z n T (x * z⁻¹) v * hx +
    bracket v ^ 2 * productSum z n T (x * z⁻¹) v * h4 +
    2 * cobracket x * cobracket v * bracket v * h3 v + h9

/-- The sum of the weights on one side of the square of the colours. -/
theorem bracket_sq_mul_weightSum (hz : z ^ (n + 1) = -1) (hx : bracket x ^ 2 = 0)
    (h₁ : IsInverseProduct z x⁻¹ n σ₁) (h₂ : IsInverseProduct z y⁻¹ n σ₂)
    (h₃ : IsInverseProduct z (x * y) n σ₃) {b : ℤ} (hb : 1 ≤ b) (hb' : b ≤ n) :
    bracket (x * (z ^ b * y)) ^ 2 * weightSum n S σ₁ σ₂ σ₃ n b =
      bracket (z ^ b * y) ^ 2 * weightSum n S σ₁ σ₂ σ₃ n (b - 1) := by
  have h : ∀ b, weightSum n S σ₁ σ₂ σ₃ n b = (S n * σ₁ 0 * σ₂ (n - b) * σ₃ b) ^ 2 := by
    intro b
    rw [weightSum, sum_range_succ, sum_eq_zero, zero_add, sub_self, add_sub_cancel_left]
    intro s hs
    rw [mem_range] at hs
    rw [mul_assoc, mul_assoc, mul_pow, mul_pow, h₁.sq_eq_zero (by rw [bracket_inv, neg_sq, hx])
      (by omega), zero_mul, mul_zero]
  have h4 := h₂ (n + 1 - b) (by omega)
  have h5 := h₃ b hb'
  have h6 : z ^ (n + 1 - b : ℤ) * y⁻¹ = -(z ^ b * y)⁻¹ := by
    rw [zpow_sub, ← Nat.cast_succ, zpow_natCast, Nat.succ_eq_add_one, hz, mul_inv, mul_assoc,
      neg_one_mul]
  rw [h6, bracket_neg, bracket_inv, neg_neg, show (n + 1 - b - 1 : ℤ) = n - b by ring] at h4
  rw [h, h, h4, h5, show (n - (b - 1) : ℤ) = n + 1 - b by ring, mul_left_comm x]
  ring

/-- A product over both sides that passes the end of the lattice vanishes. -/
theorem sideProduct_eq_zero (hz : z ^ (n + 1) = -1) (hy : bracket y ^ 2 = 0) {b : ℤ} (hb : 1 ≤ b)
    (hb' : b ≤ n) : sideProduct z (z ^ b * y) n = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, b = c + 1 := ⟨(b - 1).toNat, by omega⟩
  have h1 : bracket y ∣ ∏ m ∈ range n, bracket (z ^ (c + 1 : ℤ) * y * z ^ (m + 1)) := by
    refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.2 (show n - (c + 1) < n by omega)))
    rw [mul_right_comm, ← Nat.cast_succ, zpow_natCast, ← pow_add,
      show c.succ + (n - (c + 1) + 1) = n + 1 by omega, hz, neg_one_mul, bracket_neg, dvd_neg]
  have h2 : bracket y ∣ ∏ m ∈ range n, bracket (z ^ (c + 1 : ℤ) * y * (z ^ (m + 1))⁻¹) := by
    refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.2 (show c < n by omega)))
    rw [mul_right_comm, ← Nat.cast_succ, zpow_natCast, mul_inv_cancel, one_mul]
  have h := mul_dvd_mul h1 h2
  rwa [← pow_two, hy, zero_dvd_iff, ← prod_mul_distrib] at h

/-- The two sums are proportional on one side of the square of the colours. -/
theorem productSum_mul_weightSum_last (h2 : IsUnit (2 : R)) (hz : z ^ (n + 1) = -1)
    (hx : bracket x ^ 2 = 0) (hy : bracket y ^ 2 = 0)
    (huy : ∀ b : ℤ, 1 ≤ b → b ≤ n → IsUnit (bracket (z ^ b * y)))
    (hT0 : T 0 = 1) (hT : ∀ i < n, T (i + 1) * bracket (z ^ (i + 1)) = T i)
    (h₁ : IsInverseProduct z x⁻¹ n σ₁) (h₂ : IsInverseProduct z y⁻¹ n σ₂)
    (h₃ : IsInverseProduct z (x * y) n σ₃) (j : ℕ) (hj : j ≤ n) :
    productSum z n T (z ^ (n : ℤ) * x) (z ^ (n - j : ℤ) * y) * weightSum n S σ₁ σ₂ σ₃ n n =
      weightSum n S σ₁ σ₂ σ₃ n (n - j) * productSum z n T (z ^ (n : ℤ) * x) (z ^ (n : ℤ) * y) := by
  have hn : ∀ v, productSum z n T (z ^ (n : ℤ) * x) v = productSum z n T (x * z⁻¹) v := fun v => by
    have h : z ^ (n : ℤ) * x = -(x * z⁻¹) := by
      rw [mul_comm, ← mul_neg]
      congr 1
      rw [← mul_right_inj z, zpow_natCast, ← pow_succ', hz, mul_neg, mul_inv_cancel]
    simp only [productSum, h, bracketProduct_neg]
  simp only [hn]
  induction j with
  | zero => simp only [Nat.cast_zero, sub_zero, mul_comm]
  | succ j ih =>
    have h1 := ih (by omega)
    have h4 := bracket_sq_mul_productSum h2 hx hT0 hT (v := z ^ (n - j : ℤ) * y)
      (by rw [sideProduct_eq_zero hz hy (by omega) (by omega), mul_zero])
    have h5 := bracket_sq_mul_weightSum (S := S) hz hx h₁ h₂ h₃ (b := n - j) (by omega) (by omega)
    have h6 : z ^ (n - j : ℤ) * y * z⁻¹ = z ^ (n - (j + 1 : ℕ) : ℤ) * y := by
      rw [mul_right_comm, ← zpow_sub_one]
      congr 2
      push_cast
      ring
    rw [h6] at h4
    rw [show (n - j - 1 : ℤ) = n - (j + 1 : ℕ) by push_cast; ring] at h5
    refine ((huy (n - j) (by omega) (by omega)).pow 2).mul_left_cancel ?_
    linear_combination bracket (x * (z ^ (n - j : ℤ) * y)) ^ 2 * h1 -
      weightSum n S σ₁ σ₂ σ₃ n n * h4 + productSum z n T (x * z⁻¹) (z ^ (n : ℤ) * y) * h5

/-- **The two sums are proportional**: the factor does not depend on the colours. -/
theorem productSum_mul_weightSum (h2 : IsUnit (2 : R)) (hz : z ^ (n + 1) = -1)
    (hx : bracket x ^ 2 = 0) (hy : bracket y ^ 2 = 0)
    (hux : ∀ a : ℤ, 1 ≤ a → a ≤ n → IsUnit (bracket (z ^ a * x)))
    (huy : ∀ b : ℤ, 1 ≤ b → b ≤ n → IsUnit (bracket (z ^ b * y)))
    (hu : ∀ a b : ℤ, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → IsUnit (cellCoeff (z ^ a * x) (z ^ b * y)))
    (hT0 : T 0 = 1) (hT : ∀ i < n, T (i + 1) * bracket (z ^ (i + 1)) = T i)
    (hS : ∀ s, S (s + 1) = bracket (z ^ (s + 1)) * S s)
    (h₁ : IsInverseProduct z x⁻¹ n σ₁) (h₂ : IsInverseProduct z y⁻¹ n σ₂)
    (h₃ : IsInverseProduct z (x * y) n σ₃) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    productSum z n T (z ^ (n - i : ℤ) * x) (z ^ (n - j : ℤ) * y) * weightSum n S σ₁ σ₂ σ₃ n n =
      weightSum n S σ₁ σ₂ σ₃ (n - i) (n - j) *
        productSum z n T (z ^ (n : ℤ) * x) (z ^ (n : ℤ) * y) := by
  induction i generalizing j with
  | zero =>
    have h := productSum_mul_weightSum_last (S := S) h2 hz hx hy huy hT0 hT h₁ h₂ h₃ j hj
    simpa using h
  | succ i ihi =>
    induction j with
    | zero =>
      have h := productSum_mul_weightSum_last (S := S) h2 hz hy hx hux hT0 hT h₂ h₁
        (mul_comm x y ▸ h₃) (i + 1) hi
      rw [productSum_comm, weightSum_comm n S σ₂, weightSum_comm n S σ₂,
        productSum_comm z n T (_ * y)] at h
      simpa using h
    | succ j ihj =>
      have h00 := ihi j (by omega) (by omega)
      have h01 := ihi (j + 1) (by omega) hj
      have h10 := ihj (by omega)
      have h4 := cellCoeff_mul_productSum (z ^ (n - i : ℤ) * x) (z ^ (n - j : ℤ) * y) hT0 hT
        (by rw [sideProduct_eq_zero hz hy (by omega) (by omega), mul_zero])
      have h5 := cellCoeff_mul_weightSum hz hx hy hS h₁ h₂ h₃ (a := n - i) (b := n - j) (by omega)
        (by omega) (by omega)
      have h6 : ∀ (i : ℕ) (y : Rˣ), z ^ (n - i : ℤ) * y * z⁻¹ = z ^ (n - (i + 1 : ℕ) : ℤ) * y := by
        intro i y
        rw [mul_right_comm, ← zpow_sub_one]
        congr 2
        push_cast
        ring
      rw [h6, h6] at h4
      rw [show (n - i - 1 : ℤ) = n - (i + 1 : ℕ) by push_cast; ring,
        show (n - j - 1 : ℤ) = n - (j + 1 : ℕ) by push_cast; ring] at h5
      refine (hu (n - i) (n - j) (by omega) (by omega) (by omega) (by omega)).mul_left_cancel ?_
      set c := cellCoeff (z ^ (n - i : ℤ) * x) (z ^ (n - j : ℤ) * y)
      set d := cellCoeff (z ^ (n - i : ℤ) * x) (z ^ (n - j : ℤ) * y)⁻¹
      set M := weightSum n S σ₁ σ₂ σ₃ n n
      set W := productSum z n T (z ^ (n : ℤ) * x) (z ^ (n : ℤ) * y)
      linear_combination M * h4 - W * h5 - c * h00 + d * h10 + d * h01

end

end KashaevVolumeConjecture.DoubleTwist
