import Canon.RepresentationTheory.Soergel.Diagrammatic.JonesWenzl
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the two-coloured quantum integers

The file tests `TemperleyLieb.twoColoredQuantumInt x y k`, the two-coloured quantum integer
`[k]_x` (and `[k]_y` with the two arguments exchanged).

* Values: `[2]_x = x`, `[2]_y = y`, `[3]_x = [3]_y = x y - 1`, `[4]_x = x (x y - 2)`,
  `[4]_y = y (x y - 2)`, `[5]_x = [5]_y = x² y² - 3 x y + 1`.
* The source's recursion `[2]_x [k]_y = [k + 1]_x + [k - 1]_x` for `k ≥ 1`, and the two
  sequences are the only ones with these initial values and this recursion.
* The two colours: `[k]_x = [k]_y` for odd `k`, `y [k]_x = x [k]_y` for even `k`, and
  `[2]_x ≠ [2]_y` at `x = 1`, `y = 2`.
* The source's ring: the values commute with ring homomorphisms, so they are the values at
  `(x, y)` of the two-coloured quantum integers of `ℤ[x, y]`.
* One colour: `[k + 1]` at `x = y = z` is the value at `z` of the Chebyshev polynomial `S_k` of
  Mathlib; `[k] = k` at `x = y = 2`; `(q - q⁻¹) [k] = q^k - q^(-k)` at `x = y = q + q⁻¹`.
-/

namespace TemperleyLieb.JonesWenzlSanity

section QuantumInt

variable {R : Type*} [CommRing R]

/-- `[2]_x = x` and `[2]_y = y`. -/
theorem twoColoredQuantumInt_two (x y : R) :
    twoColoredQuantumInt x y 2 = x ∧ twoColoredQuantumInt y x 2 = y := by
  simp

/-- `[3]_x = [3]_y = x y - 1`. -/
theorem twoColoredQuantumInt_three (x y : R) :
    twoColoredQuantumInt x y 3 = x * y - 1 ∧ twoColoredQuantumInt y x 3 = x * y - 1 := by
  constructor <;> simp [mul_comm]

/-- `[4]_x = x (x y - 2)` and `[4]_y = y (x y - 2)`. -/
theorem twoColoredQuantumInt_four (x y : R) :
    twoColoredQuantumInt x y 4 = x * (x * y - 2) ∧
      twoColoredQuantumInt y x 4 = y * (x * y - 2) := by
  constructor <;> simp <;> ring

/-- `[5]_x = [5]_y = x² y² - 3 x y + 1`. -/
theorem twoColoredQuantumInt_five (x y : R) :
    twoColoredQuantumInt x y 5 = x ^ 2 * y ^ 2 - 3 * (x * y) + 1 ∧
      twoColoredQuantumInt y x 5 = x ^ 2 * y ^ 2 - 3 * (x * y) + 1 := by
  constructor <;> simp <;> ring

/-- The source's recursion: `[2]_x [k]_y = [k + 1]_x + [k - 1]_x` for `k ≥ 1`. -/
theorem two_mul_twoColoredQuantumInt (x y : R) (k : ℕ) (hk : 1 ≤ k) :
    twoColoredQuantumInt x y 2 * twoColoredQuantumInt y x k =
      twoColoredQuantumInt x y (k + 1) + twoColoredQuantumInt x y (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

/-- For even `k` the two colours are related by `y [k]_x = x [k]_y`, and for odd `k` they
agree. -/
theorem twoColoredQuantumInt_symm (x y : R) (m : ℕ) :
    y * twoColoredQuantumInt x y (2 * m) = x * twoColoredQuantumInt y x (2 * m) ∧
      twoColoredQuantumInt x y (2 * m + 1) = twoColoredQuantumInt y x (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have e₁ : 2 * (m + 1) = 2 * m + 2 := by ring
    have e₂ : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    have h₃ : y * twoColoredQuantumInt x y (2 * m + 2) =
        x * twoColoredQuantumInt y x (2 * m + 2) := by
      rw [twoColoredQuantumInt_add_two, twoColoredQuantumInt_add_two, mul_sub, mul_sub, h₁, h₂]
      ring
    refine ⟨by rw [e₁]; exact h₃, ?_⟩
    rw [e₂]
    show x * twoColoredQuantumInt y x (2 * m + 2) - twoColoredQuantumInt x y (2 * m + 1) =
      y * twoColoredQuantumInt x y (2 * m + 2) - twoColoredQuantumInt y x (2 * m + 1)
    rw [h₃, h₂]

/-- For odd `k` the two colours agree: `[k]_x = [k]_y`. -/
theorem twoColoredQuantumInt_comm_of_odd (x y : R) {k : ℕ} (hk : Odd k) :
    twoColoredQuantumInt x y k = twoColoredQuantumInt y x k := by
  obtain ⟨m, rfl⟩ := hk
  exact (twoColoredQuantumInt_symm x y m).2

/-- For even `k` the two colours differ in general: over `ℤ`, `[2]_x ≠ [2]_y` at `x = 1`,
`y = 2`. -/
theorem twoColoredQuantumInt_two_ne :
    twoColoredQuantumInt (1 : ℤ) 2 2 ≠ twoColoredQuantumInt (2 : ℤ) 1 2 := by
  simp

/-- The recursion determines the two sequences: families `f`, `g` with `f 0 = g 0 = 0`,
`f 1 = g 1 = 1`, `x g(k) = f(k + 1) + f(k - 1)` and `y f(k) = g(k + 1) + g(k - 1)` for `k ≥ 1`
are the two-coloured quantum integers `[k]_x` and `[k]_y`. -/
theorem eq_twoColoredQuantumInt_of_recursion (x y : R) (f g : ℕ → R) (hf₀ : f 0 = 0)
    (hg₀ : g 0 = 0) (hf₁ : f 1 = 1) (hg₁ : g 1 = 1)
    (hf : ∀ k, x * g (k + 1) = f (k + 2) + f k) (hg : ∀ k, y * f (k + 1) = g (k + 2) + g k)
    (k : ℕ) : f k = twoColoredQuantumInt x y k ∧ g k = twoColoredQuantumInt y x k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact ⟨hf₀, hg₀⟩
    | 1 => exact ⟨hf₁, hg₁⟩
    | k + 2 =>
      have h₁ := ih (k + 1) (by omega)
      have h₀ := ih k (by omega)
      refine ⟨?_, ?_⟩
      · rw [twoColoredQuantumInt_add_two, ← h₁.2, ← h₀.1, hf k, add_sub_cancel_right]
      · rw [twoColoredQuantumInt_add_two, ← h₁.1, ← h₀.2, hg k, add_sub_cancel_right]

/-- The values commute with ring homomorphisms: `φ [k]_{x, y} = [k]_{φ x, φ y}`. -/
theorem map_twoColoredQuantumInt {S : Type*} [CommRing S] (φ : R →+* S) (x y : R) (k : ℕ) :
    φ (twoColoredQuantumInt x y k) = twoColoredQuantumInt (φ x) (φ y) k := by
  induction k using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [twoColoredQuantumInt_add_two, twoColoredQuantumInt_add_two, map_sub, map_mul,
        ih (k + 1) (by omega), ih k (by omega)]

/-- The source's setting: the two-coloured quantum integers of a commutative ring `R` at `x`,
`y` are the values at `(x, y)` of those of the polynomial ring `ℤ[x, y]` at its two
variables. -/
theorem eval_twoColoredQuantumInt (x y : R) (k : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x, y]
        (twoColoredQuantumInt (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) k) =
      twoColoredQuantumInt x y k := by
  have h := map_twoColoredQuantumInt (MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y])
    (MvPolynomial.X 0) (MvPolynomial.X 1) k
  simpa using h

/-- One colour: for `x = y = z` the quantum integer `[k + 1]` is the value at `z` of the
Chebyshev polynomial `S_k` of Mathlib, the polynomial with `S_k (q + q⁻¹) = q^k + q^(k-2) + ⋯ +
q^(-k)`. -/
theorem twoColoredQuantumInt_eq_chebyshev (z : R) (k : ℕ) :
    twoColoredQuantumInt z z (k + 1) = (Polynomial.Chebyshev.S R k).eval z := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have e : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [twoColoredQuantumInt_add_two, ih (k + 1) (by omega), ih k (by omega), e,
        Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X]
      push_cast
      ring_nf

/-- One colour at `x = y = 2`: the quantum integer `[k]` is the integer `k`. -/
theorem twoColoredQuantumInt_two_two (k : ℕ) : twoColoredQuantumInt (2 : ℤ) 2 k = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [twoColoredQuantumInt_add_two, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

/-- One colour at `x = y = q + q⁻¹`: `(q - q⁻¹) [k] = q^k - q^(-k)`, the quantum integer
`[k] = (q^k - q^(-k)) / (q - q⁻¹)`. -/
theorem twoColoredQuantumInt_add_inv {K : Type*} [Field K] (q : K) (hq : q ≠ 0) (k : ℕ) :
    (q - q⁻¹) * twoColoredQuantumInt (q + q⁻¹) (q + q⁻¹) k = q ^ k - q⁻¹ ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
      rw [twoColoredQuantumInt_add_two, mul_sub, mul_left_comm, ih (k + 1) (by omega),
        ih k (by omega)]
      linear_combination (q ^ k - q⁻¹ ^ k) * hp

end QuantumInt

end TemperleyLieb.JonesWenzlSanity
