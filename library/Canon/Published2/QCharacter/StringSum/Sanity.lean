/-
Tests for the monomials below a string.
-/
import Canon.Lemmas.QuantumAffine.StringExpansion
import Canon.Published2.QCharacter.Monomials.Sanity
import Canon.Published2.QCharacter.StringSum

/-!
# Tests for the monomials below a string

The sum is the q-character of a Kirillov–Reshetikhin module for `𝔰𝔩₂`, has the nested form of the
sources and lies in the kernel of the screening operator of its node, for any Cartan datum.
-/

namespace Published2.QCharacter.StringSumSanity

open AddMonoidAlgebra QuantumGroup QuantumGroup.QuantumAffine

section

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- Value. Without points the sum is `1`. -/
theorem stringSum_zero (a : ℂˣ) : stringSum C q i 0 a = 1 := by
  simp [stringSum, stringMonomial, one_def]

/-- Value. With one point the monomials are `Y_{i,a}` and `Y_{i,a} A_{i,a q_i}⁻¹`. -/
theorem stringSum_one (a : ℂˣ) : stringSum C q i 1 a =
    single (Finsupp.single (i, a) 1) 1 +
      single (Finsupp.single (i, a) 1 - aExponent C q i (a * qPow C q i)) 1 := by
  simp [stringSum, stringMonomial, Finset.sum_range_succ, aMonomial]

/-- The sum with the highest monomial divided out. -/
private theorem normalised (k : ℕ) (a : ℂˣ) :
    single (-stringMonomial (qPow C q i) i k a) 1 * stringSum C q i k a =
      ∑ s ∈ Finset.range (k + 1), single (-aMonomial C q
        (stringMonomial (qPow C q i) i s (a * qPow C q i ^ (2 * (k - s) + 1)))) (1 : ℤ) := by
  rw [stringSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [single_mul_single, one_mul, neg_add_eq_sub, sub_sub_cancel_left]

/-- Property. The nested form `m (1 + A⁻¹ (1 + A⁻¹ (1 + ⋯)))` of the sum: the normalised sums, with
the highest monomial `m` divided out, satisfy `χ_{k+1} = 1 + A_{i,a q_i ^ (2 k + 1)}⁻¹ χ_k`. -/
theorem stringSum_succ (k : ℕ) (a : ℂˣ) :
    single (-stringMonomial (qPow C q i) i (k + 1) a) 1 * stringSum C q i (k + 1) a =
      1 + single (-aExponent C q i (a * qPow C q i ^ (2 * k + 1))) 1 *
        (single (-stringMonomial (qPow C q i) i k a) 1 * stringSum C q i k a) := by
  rw [normalised, normalised, Finset.sum_range_succ', add_comm, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by simp [stringMonomial, one_def])
    (Finset.sum_congr rfl fun s hs => ?_)
  have h : a * qPow C q i ^ (2 * (k - s) + 1) * qPow C q i ^ (2 * s) =
      a * qPow C q i ^ (2 * k + 1) := by
    rw [mul_assoc, ← pow_add]
    congr 2
    have := Finset.mem_range_succ_iff.1 hs
    omega
  rw [Nat.add_sub_add_right, MonomialsSanity.stringMonomial_add, map_add, h,
    MonomialsSanity.stringMonomial_one, MonomialsSanity.aMonomial_single, one_smul,
    single_mul_single, one_mul, neg_add_rev]

/-- Link. The sum is the one with which the library computes q-characters. -/
private theorem eq_chainSum (k : ℕ) (a : ℂˣ) : stringSum C q i k a = chainSum C q i k a := by
  have hr (t : ℕ) : rootString C q i a t =
      aMonomial C q (stringMonomial (qPow C q i) i t (a * qPow C q i)) := by
    simp only [rootString, stringMonomial, map_sum, MonomialsSanity.aMonomial_single, one_smul,
      mul_right_comm]
  rw [stringSum, chainSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => congrArg (single · 1) ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hm)
  rw [chainExponent, hr, hr, MonomialsSanity.stringMonomial_add (qPow C q i) i m t (a * _), map_add,
    show m + t + 1 - 1 - m = t by omega, show m + t - t = m by omega, mul_assoc a, ← pow_succ',
    sub_add, add_sub_cancel_left]
  rfl

/-- Property. The sum lies in the kernel of the screening operator of its node. -/
theorem screeningOperator_stringSum (k : ℕ) (a : ℂˣ) :
    screeningOperator C q i (stringSum C q i k a) = 0 := by
  rw [eq_chainSum, screeningOperator_chainSum]

end

section SlTwo

variable {q : ℂˣ}

/-- Example. For `𝔰𝔩₂` the sum is the q-character of the Kirillov–Reshetikhin module. -/
theorem qCharacter_eq_stringSum (hq : ¬ IsOfFinOrder q) {k : ℕ} {a : ℂˣ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine CartanDatum.slTwo q) V]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) V]
    (hV : IsKirillovReshetikhin CartanDatum.slTwo q V 0 k a) :
    qCharacter CartanDatum.slTwo q V = stringSum CartanDatum.slTwo q 0 k a := by
  rw [eq_chainSum, qCharacter_slTwo_string hq hV]

/-- Value. The three monomials `Y_a Y_{a q ^ 2}`, `Y_a Y_{a q ^ 4}⁻¹` and
`Y_{a q ^ 2}⁻¹ Y_{a q ^ 4}⁻¹` for `𝔰𝔩₂` and two points. -/
theorem stringSum_slTwo_two (a : ℂˣ) : stringSum CartanDatum.slTwo q 0 2 a =
    single (Finsupp.single (0, a) 1 + Finsupp.single (0, a * q ^ 2) 1) 1 +
      single (Finsupp.single (0, a) 1 - Finsupp.single (0, a * q ^ 4) 1) 1 +
        single (-Finsupp.single (0, a * q ^ 2) 1 - Finsupp.single (0, a * q ^ 4) 1) 1 := by
  have hA (c : ℂˣ) : aExponent CartanDatum.slTwo q 0 (c * q) =
      Finsupp.single (0, c) 1 + Finsupp.single (0, c * q ^ 2) 1 := by
    rw [pow_two, ← mul_assoc]
    simp [aExponent, _root_.QuantumAffine.rootExponent, CartanDatum.slTwo, CartanDatum.typeA,
      CartanDatum.ofSymm]
  have h2 : stringMonomial q (0 : Fin 1) 2 a =
      Finsupp.single (0, a) 1 + Finsupp.single (0, a * q ^ 2) 1 := by
    simp [stringMonomial, Finset.sum_range_succ]
  have h1 : aMonomial CartanDatum.slTwo q (stringMonomial q 0 1 (a * q ^ 3)) =
      Finsupp.single (0, a * q ^ 2) 1 + Finsupp.single (0, a * q ^ 4) 1 := by
    rw [MonomialsSanity.stringMonomial_one, MonomialsSanity.aMonomial_single, one_smul,
      show a * q ^ 3 = a * q ^ 2 * q by rw [mul_assoc, ← pow_succ], hA, mul_assoc, ← pow_add]
  rw [stringSum, show qPow CartanDatum.slTwo q 0 = q from pow_one q]
  have h0 : aMonomial CartanDatum.slTwo q (stringMonomial q 0 2 (a * q ^ 1)) =
      Finsupp.single (0, a) 1 + Finsupp.single (0, a * q ^ 2) 1 +
        (Finsupp.single (0, a * q ^ 2) 1 + Finsupp.single (0, a * q ^ 4) 1) := by
    rw [MonomialsSanity.stringMonomial_add q 0 1 1, map_add, mul_assoc a, ← pow_add, h1,
      MonomialsSanity.stringMonomial_one, MonomialsSanity.aMonomial_single, one_smul, pow_one, hA]
  have h3 (c : ℂˣ) : aMonomial CartanDatum.slTwo q (stringMonomial q 0 0 c) = 0 := by
    simp [stringMonomial]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h3, h2,
    show 2 * (2 - 1) + 1 = 3 from rfl, show 2 * (2 - 2) + 1 = 1 from rfl, h1, h0, sub_zero,
    sub_add_cancel_left, neg_add', sub_add_eq_sub_sub, add_sub_cancel_right]

end SlTwo

end Published2.QCharacter.StringSumSanity
