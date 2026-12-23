/-
Tests for the quantum divided powers of the signed generators of a quantum group.
-/
import Canon.QuantumGroup.SignedDividedPower
import Canon.Lemmas.QuantumGroup.RankOneGenerators
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.GenericParameter

/-!
# Tests for `QuantumGroup.Uq.signedDividedPower`

* Values: `E_{εi}^(0) = 1`, `E_{+i}^(1) = E_i`, `E_{-i}^(1) = F_i`; the link with the divided
  power `QuantumGroup.dividedPowerB` of an element of an algebra, at the parameter `q_i`.
* The defining equation `[a]_i! E_{εi}^(a) = E_{εi}^a` whenever `[a]_i! ≠ 0`, and its case
  `(q_i + q_i⁻¹) E_{εi}^(2) = E_{εi}^2`; the value `0` where `[a]_i!` vanishes.
* The case of the source, over `ℚ(q)` with `q` the indeterminate: there `[a]_i!`, written as the
  product of the sums `[j]_i = q_i^(j-1) + q_i^(j-3) + ⋯ + q_i^(1-j)`, is not zero and
  `E_{εi}^(a)` is the honest quotient of `E_{εi}^a` by it.
* Properties: the product rule `E_{εi}^(a) E_{εi}^(b) = [a + b choose a]_i E_{εi}^(a+b)`; the
  weight of a divided power, `K_μ E_{εi}^(a) = q^(ε a ⟨μ, i_X⟩) E_{εi}^(a) K_μ`.
* Examples in rank one, for the root lattice datum and a parameter `q_i` that is not a root of
  unity: no divided power vanishes; `E_{+i}^(1) ≠ E_{-i}^(1)`; the second divided power is not
  the square.
-/

namespace QuantumGroup

namespace Uq

section Values

/-- The zeroth divided power is `1`. -/
theorem signedDividedPower_zero (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*}
    [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (ε : ℤˣ) (i : I) :
    signedDividedPower k q R ε i 0 = 1 := by
  rw [signedDividedPower, dividedPower_zero]

/-- The first divided power for the sign `+` is the generator `E_i`. -/
theorem signedDividedPower_pos_one (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*}
    [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I) :
    signedDividedPower k q R 1 i 1 = E k q R i := by
  rw [signedDividedPower, if_pos rfl, dividedPower_one]

/-- The first divided power for the sign `-` is the generator `F_i`. -/
theorem signedDividedPower_neg_one (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*}
    [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I) :
    signedDividedPower k q R (-1) i 1 = F k q R i := by
  rw [signedDividedPower, if_neg (by decide), dividedPower_one]

/-- For the sign `+` the divided power is the divided power of `E_i` at `q_i = q ^ d i`. -/
theorem signedDividedPower_pos_eq_dividedPowerB (k : Type*) [Field k] (q : kˣ) {I : Type*}
    {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I) (a : ℕ) :
    signedDividedPower k q R 1 i a = dividedPowerB (q ^ C.d i) (E k q R i) a := by
  rw [signedDividedPower, if_pos rfl]

/-- For the sign `-` the divided power is the divided power of `F_i` at `q_i = q ^ d i`. -/
theorem signedDividedPower_neg_eq_dividedPowerB (k : Type*) [Field k] (q : kˣ) {I : Type*}
    {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I) (a : ℕ) :
    signedDividedPower k q R (-1) i a = dividedPowerB (q ^ C.d i) (F k q R i) a := by
  rw [signedDividedPower, if_neg (by decide)]

/-- The defining equation `[a]_i! E_{εi}^(a) = E_{εi}^a`, where `E_{εi}` is the first divided
power: it holds as soon as the quantum factorial at `q_i = q ^ d i` does not vanish. -/
theorem qFactorial_smul_signedDividedPower (k : Type*) [Field k] (q : kˣ) {I : Type*}
    {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (ε : ℤˣ) (i : I)
    (a : ℕ) (h : qFactorial (q ^ C.d i) a ≠ 0) :
    qFactorial (q ^ C.d i) a • signedDividedPower k q R ε i a =
      signedDividedPower k q R ε i 1 ^ a := by
  rw [signedDividedPower, signedDividedPower, dividedPower_one,
    qFactorial_smul_dividedPower _ _ h]

/-- `[a]_i! E_i^(a) = E_i^a` for the sign `+`, when `[a]_i! ≠ 0`. -/
theorem qFactorial_smul_signedDividedPower_pos (k : Type*) [Field k] (q : kˣ) {I : Type*}
    {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I) (a : ℕ)
    (h : qFactorial (q ^ C.d i) a ≠ 0) :
    qFactorial (q ^ C.d i) a • signedDividedPower k q R 1 i a = E k q R i ^ a := by
  rw [qFactorial_smul_signedDividedPower k q R 1 i a h, signedDividedPower_pos_one]

/-- `[a]_i! F_i^(a) = F_i^a` for the sign `-`, when `[a]_i! ≠ 0`. -/
theorem qFactorial_smul_signedDividedPower_neg (k : Type*) [Field k] (q : kˣ) {I : Type*}
    {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I) (a : ℕ)
    (h : qFactorial (q ^ C.d i) a ≠ 0) :
    qFactorial (q ^ C.d i) a • signedDividedPower k q R (-1) i a = F k q R i ^ a := by
  rw [qFactorial_smul_signedDividedPower k q R (-1) i a h, signedDividedPower_neg_one]

/-- The second divided power: `(q_i + q_i⁻¹) E_i^(2) = E_i^2`, since `[2]_i! = q_i + q_i⁻¹`. -/
theorem signedDividedPower_two (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*}
    [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (i : I)
    (h : ((q ^ C.d i : kˣ) : k) + (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) :
    (((q ^ C.d i : kˣ) : k) + (((q ^ C.d i)⁻¹ : kˣ) : k)) • signedDividedPower k q R 1 i 2 =
      E k q R i ^ 2 := by
  rw [← qFactorial_two] at h ⊢
  exact qFactorial_smul_signedDividedPower_pos k q R i 2 h

/-- Where the quantum factorial `[a]_i!` vanishes in the ground field the divided power is `0`,
the stated default. -/
theorem signedDividedPower_eq_zero (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*}
    [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (ε : ℤˣ) (i : I) (a : ℕ)
    (h : qFactorial (q ^ C.d i) a = 0) : signedDividedPower k q R ε i a = 0 := by
  rw [signedDividedPower, dividedPower_of_qFactorial_eq_zero _ _ h]

end Values

section Generic

/-- The case of the source, over `ℚ(q)` with `q` the indeterminate: the quantum factorial
`[a]_i! = [1]_i [2]_i ⋯ [a]_i`, with `[j + 1]_i = q_i^j + q_i^(j-2) + ⋯ + q_i^(-j)` and
`q_i = q ^ d i`, is not zero, and `E_{εi}^(a)` is `E_{εi}^a` divided by it. -/
theorem ratFunc_signedDividedPower {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (R : LatticeDatum C Λ) (ε : ℤˣ) (i : I) (a : ℕ) :
    (∏ j ∈ Finset.range a, ∑ l ∈ Finset.range (j + 1),
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((j : ℤ) - 2 * (l : ℤ))) ≠ 0 ∧
      signedDividedPower (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R ε i a =
        (∏ j ∈ Finset.range a, ∑ l ∈ Finset.range (j + 1),
          ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((j : ℤ) - 2 * (l : ℤ)))⁻¹ •
          signedDividedPower (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) R ε i 1 ^ a := by
  have hv : ∀ m : ℤ, (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ m = 1 →
      m = 0 :=
    pow_zpow_eq_one _ ratFuncX_zpow_eq_one (C.d_pos i).ne'
  have hf : qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) a =
      ∏ j ∈ Finset.range a, ∑ l ∈ Finset.range (j + 1),
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ ((j : ℤ) - 2 * (l : ℤ)) := by
    rw [qFactorial]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := qInt_natCast (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (j + 1)
    rw [Nat.cast_add, Nat.cast_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0]
    congr 1
    ring
  have h0 := qFactorial_ne_zero _ hv a
  refine ⟨hf ▸ h0, ?_⟩
  rw [← hf, ← qFactorial_smul_signedDividedPower _ _ R ε i a h0, smul_smul,
    inv_mul_cancel₀ h0, one_smul]

end Generic

section Properties

/-- The product rule `E_{εi}^(a) E_{εi}^(b) = [a + b choose a]_i E_{εi}^(a+b)`, with the Gaussian
binomial coefficient at `q_i = q ^ d i`, valid when `[a + b]_i! ≠ 0`. -/
theorem signedDividedPower_mul (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*}
    [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (ε : ℤˣ) (i : I) (a b : ℕ)
    (h : qFactorial (q ^ C.d i) (a + b) ≠ 0) :
    signedDividedPower k q R ε i a * signedDividedPower k q R ε i b =
      qBinomial (q ^ C.d i) (a + b) a • signedDividedPower k q R ε i (a + b) := by
  rw [signedDividedPower, signedDividedPower, signedDividedPower,
    dividedPower_mul_dividedPower _ _ h]

/-- The weight of a divided power: `K_μ E_{εi}^(a) = q^(ε a ⟨μ, i_X⟩) E_{εi}^(a) K_μ`, where
`⟨μ, i_X⟩` is the pairing of the lattice data. -/
theorem K_mul_signedDividedPower (k : Type*) [Field k] (q : kˣ) {I : Type*} {Λ : Type*}
    [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ) (μ : Λ) (ε : ℤˣ) (i : I)
    (a : ℕ) :
    K k q R μ * signedDividedPower k q R ε i a =
      ((q ^ ((ε : ℤ) * a * R.pairing i μ) : kˣ) : k) •
        (signedDividedPower k q R ε i a * K k q R μ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [signedDividedPower, if_pos rfl,
      mul_dividedPower_of_mul_eq_smul _ _ (K_mul_E μ i) a, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_mul]
    congr 3
    push_cast
    ring
  · rw [signedDividedPower, if_neg (by decide),
      mul_dividedPower_of_mul_eq_smul _ _ (K_mul_F μ i) a, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_mul]
    congr 3
    push_cast
    ring

end Properties

section RankOne

/-- In rank one, for the root lattice datum and a parameter at which no quantum integer
vanishes, no divided power `E_{εi}^(a)` is zero. -/
theorem signedDividedPower_ne_zero (k : Type*) [Field k] (q : kˣ) {I : Type*} [Unique I]
    {C : CartanDatum I} (R : LatticeDatum C (I →₀ ℤ)) (hR : ∀ i, R.root i = Finsupp.single i 1)
    (hq : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0) (ε : ℤˣ) (a : ℕ)
    (ha : qFactorial (q ^ C.d default) a ≠ 0) : signedDividedPower k q R ε default a ≠ 0 := by
  intro h
  have h1 := qFactorial_smul_signedDividedPower k q R ε default a ha
  rw [h, smul_zero] at h1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [signedDividedPower_pos_one] at h1
    exact E_pow_ne_zero_of_root_eq_single k q R hR hq a ha h1.symm
  · rw [signedDividedPower_neg_one] at h1
    exact F_pow_ne_zero_of_root_eq_single k q R hR hq a ha h1.symm

/-- In rank one, for the root lattice datum, the two signs give different elements:
`E_{+i}^(1) ≠ E_{-i}^(1)`. -/
theorem signedDividedPower_pos_ne_neg (k : Type*) [Field k] (q : kˣ) {I : Type*} [Unique I]
    {C : CartanDatum I} (R : LatticeDatum C (I →₀ ℤ)) (hR : ∀ i, R.root i = Finsupp.single i 1)
    (hq : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0) :
    signedDividedPower k q R 1 default 1 ≠ signedDividedPower k q R (-1) default 1 := by
  rw [signedDividedPower_pos_one, signedDividedPower_neg_one]
  exact E_ne_F_of_root_eq_single k q R hR hq

/-- The divided power is not the power: in rank one, for the root lattice datum, the second
divided power of `E` differs from `E ^ 2` as soon as `[2]_i = q_i + q_i⁻¹` is neither `0` nor
`1`. -/
theorem signedDividedPower_two_ne_sq (k : Type*) [Field k] (q : kˣ) {I : Type*} [Unique I]
    {C : CartanDatum I} (R : LatticeDatum C (I →₀ ℤ)) (hR : ∀ i, R.root i = Finsupp.single i 1)
    (hq : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (h0 : ((q ^ C.d default : kˣ) : k) + (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (h1 : ((q ^ C.d default : kˣ) : k) + (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 1) :
    signedDividedPower k q R 1 default 2 ≠ E k q R default ^ 2 := by
  intro h
  have h2 := signedDividedPower_two k q R default h0
  rw [h] at h2
  have h3 : ((((q ^ C.d default : kˣ) : k) + (((q ^ C.d default)⁻¹ : kˣ) : k)) - 1) •
      E k q R default ^ 2 = 0 := by
    rw [sub_smul, h2, one_smul, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact h1 (sub_eq_zero.mp h4)
  · exact E_pow_ne_zero_of_root_eq_single k q R hR hq 2 (by rwa [qFactorial_two]) h4

end RankOne

end Uq

end QuantumGroup
