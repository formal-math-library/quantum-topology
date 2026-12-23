import Canon.Complexity.ClassNP.Sanity
import Canon.Lemmas.TM2.Multiplier
import Canon.Published3.Complexity.CompositeLanguage
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the language of composite numbers
-/

namespace Published3.CompositeLanguageSanity

/-- The numeral of `n` is in the language exactly when `n` is a product of two numbers greater
than one: different numbers have different numerals. -/
theorem bits_mem_compositeLanguage (n : ℕ) :
    Nat.bits n ∈ compositeLanguage ↔ ∃ a b, 1 < a ∧ 1 < b ∧ a * b = n := by
  constructor
  · rintro ⟨m, hm, e⟩
    obtain rfl : m = n := by
      rw [← Complexity.TM2.bitsVal_bits m, ← Complexity.TM2.bitsVal_bits n, e]
    exact hm
  · exact fun hn => ⟨n, hn, rfl⟩

/-- The numeral of `n` is in the language exactly when `n` is greater than one and not prime. -/
theorem bits_mem_compositeLanguage_iff (n : ℕ) :
    Nat.bits n ∈ compositeLanguage ↔ 1 < n ∧ ¬ n.Prime := by
  rw [bits_mem_compositeLanguage]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega)⟩
  · rintro ⟨hn, hp⟩
    obtain ⟨a, ⟨b, rfl⟩, ha, hab⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).1 hp
    refine ⟨a, b, by omega, ?_, rfl⟩
    by_contra hb
    have : a * b ≤ a * 1 := Nat.mul_le_mul_left a (by omega)
    omega

/-- Example: the numeral `001` of four, lowest digit first, is in the language. -/
theorem four_mem_compositeLanguage : [false, false, true] ∈ compositeLanguage :=
  (bits_mem_compositeLanguage_iff 4).2 (by norm_num)

/-- Non-example: the numeral `101` of the prime number five is not in the language. -/
theorem five_notMem_compositeLanguage : [true, false, true] ∉ compositeLanguage := fun h =>
  ((bits_mem_compositeLanguage_iff 5).1 h).2 (by norm_num)

/-- Non-examples: zero and one are not composite. -/
theorem zero_one_notMem_compositeLanguage :
    [] ∉ compositeLanguage ∧ [true] ∉ compositeLanguage :=
  ⟨fun h => absurd ((bits_mem_compositeLanguage_iff 0).1 h).1 (by norm_num),
    fun h => absurd ((bits_mem_compositeLanguage_iff 1).1 h).1 (by norm_num)⟩

/-- Non-example: with a superfluous zero, `0010` is not the numeral of four and not in the
language. -/
theorem padded_notMem_compositeLanguage : [false, false, true, false] ∉ compositeLanguage := by
  rintro ⟨n, -, e⟩
  have h : n = 4 := by
    rw [← Complexity.TM2.bitsVal_bits n, e]
    rfl
  subst h
  exact absurd (congrArg List.length e) (by decide)

/-- The source's reason to look at this language: for numbers written in binary and measured by
their number of digits, the problem whether the numeral is in the language is in NP. -/
theorem compositeLanguage_mem_classNP :
    {n : ℕ | Nat.bits n ∈ compositeLanguage} ∈
      Complexity.classNP Nat.bits fun n => (Nat.bits n).length := by
  have h : {n : ℕ | Nat.bits n ∈ compositeLanguage} =
      {n : ℕ | ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b} := by
    ext n
    exact (bits_mem_compositeLanguage n).trans
      (exists₂_congr fun a b => and_congr Iff.rfl (and_congr Iff.rfl eq_comm))
  rw [h]
  exact Complexity.ClassNP.composite_mem_classNP

end Published3.CompositeLanguageSanity
