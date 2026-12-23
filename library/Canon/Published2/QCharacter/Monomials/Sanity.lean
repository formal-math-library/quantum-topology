/-
Tests for monomials in q-characters.
-/
import Canon.Lemmas.Checks.QuantumAffine.LWeight
import Canon.Published2.QCharacter.Monomials
import Canon.QuantumGroup.QuantumAffineMonomialOrder

/-!
# Tests for monomials in q-characters

The highest monomials of Kirillov–Reshetikhin modules, and products of the `A_{i,a}` for `𝔰𝔩₂`.
-/

namespace Published2.QCharacter.MonomialsSanity

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

/-! ### Strings -/

/-- Value. A string of one point is a variable. -/
theorem stringMonomial_one {I G : Type*} [Monoid G] (r : G) (i : I) (a : G) :
    stringMonomial r i 1 a = Finsupp.single (i, a) 1 := by
  simp [stringMonomial]

/-- Value. The string of three points with `r = 2` that begins at `1`: the points are `1`, `4` and
`16`. -/
theorem stringMonomial_three : stringMonomial (2 : ℕ) () 3 1 =
    Finsupp.single ((), 1) 1 + Finsupp.single ((), 4) 1 + Finsupp.single ((), 16) 1 := by
  simp [stringMonomial, Finset.sum_range_succ]

/-- Property. A string of `k + l` points consists of two strings, the second beginning `k` steps
later. -/
theorem stringMonomial_add {I G : Type*} [Monoid G] (r : G) (i : I) (k l : ℕ) (a : G) :
    stringMonomial r i (k + l) a =
      stringMonomial r i k a + stringMonomial r i l (a * r ^ (2 * k)) := by
  simp only [stringMonomial, Finset.sum_range_add, mul_add, pow_add, mul_assoc]

/-- Property. The exponents of a string count its points. -/
theorem stringMonomial_apply {I : Type*} [DecidableEq I] (r : ℂˣ) (i j : I) (k : ℕ) (a b : ℂˣ) :
    stringMonomial r i k a (j, b) =
      if j = i then (((Multiset.range k).map fun s => a * r ^ (2 * s)).count b : ℤ) else 0 := by
  have h : stringMonomial r i k a =
      variablesAt i ((Multiset.range k).map fun s => a * r ^ (2 * s)) := by
    rw [variablesAt, Multiset.map_map]
    rfl
  rcases eq_or_ne j i with rfl | hj
  · rw [if_pos rfl, h, Checks.QuantumAffine.variablesAt_apply]
  · rw [if_neg hj, stringMonomial, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun s _ =>
      Finsupp.single_eq_of_ne fun h => hj (congrArg Prod.fst h)

section Modules

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- Example. The Kirillov–Reshetikhin module `W^{(i)}_{k,a}` has a highest ℓ-weight vector with the
eigenvalues of the monomial of the string. -/
theorem exists_highest_of_isKirillovReshetikhin {i : I} {k : ℕ} {a : ℂˣ}
    (h : IsKirillovReshetikhin C q V i k a) :
    ∃ v : V, v ≠ 0 ∧ (∀ j n, x C q 1 j n • v = 0) ∧ ∀ (s : ℤˣ) (j : I) (n : ℕ),
      phi C q s j (s * n) • v =
        lWeightEigenvalue C q (stringMonomial (qPow C q i) i k a) s j n • v := by
  classical
  obtain ⟨-, -, -, v, hv⟩ := h
  obtain ⟨-, Φ, ⟨hv0, -, hx, hphi⟩, hΦ⟩ := Checks.QuantumAffine.isHighestLWeightVector_iff.1 hv
  refine ⟨v, hv0, hx, fun s j n => ?_⟩
  rw [hphi]
  congr 1
  set μ : Multiset ℂˣ := if j = i then (Multiset.range k).map fun s => a * qPow C q i ^ (2 * s)
    else 0 with hμ
  have hm (b : ℂˣ) : stringMonomial (qPow C q i) i k a (j, b) =
      μ.count b - (0 : Multiset ℂˣ).count b := by
    rw [stringMonomial_apply, hμ]
    split_ifs <;> simp
  have hP : Checks.QuantumAffine.pointPolynomial μ =
      if j = i then krPolynomial C q i k a else 1 := by
    rw [hμ]
    split_ifs
    · rw [Checks.QuantumAffine.pointPolynomial, Multiset.map_map]
      rfl
    · simp [Checks.QuantumAffine.pointPolynomial]
  have h1 : Checks.QuantumAffine.pointPolynomial 0 = 1 := by
    simp [Checks.QuantumAffine.pointPolynomial]
  obtain ⟨hE, hE'⟩ := Checks.QuantumAffine.lWeightEigenvalue_eq (C := C) (q := q) hm
  rw [hP, h1] at hE hE'
  rcases Int.units_eq_one_or s with rfl | rfl
  · have := congrArg (PowerSeries.coeff n)
      (HahnSeries.ofPowerSeries_injective (hE.trans (hΦ j).1.symm))
    simpa using this.symm
  · have := congrArg (PowerSeries.coeff n)
      (HahnSeries.ofPowerSeries_injective (hE'.trans (hΦ j).2.symm))
    simpa using this.symm

end Modules

/-! ### Products of the `A_{i,a}` -/

/-- Value. One factor. -/
theorem aMonomial_single {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (i : I) (a : ℂˣ) (n : ℤ) :
    aMonomial C q (Finsupp.single (i, a) n) = n • aExponent C q i a := by
  simp [aMonomial]

section AMonomial

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- Link. For exponents that are natural numbers this is the product with which the library orders
the monomials. -/
theorem aMonomial_natCast (β : I × ℂˣ →₀ ℕ) :
    aMonomial C q (β.mapRange (↑) Nat.cast_zero) = aProduct C q β := by
  rw [aProduct, aMonomial, Finsupp.liftAddHom_apply, Finsupp.sum_mapRange_index (by simp)]
  simp

/-- Property. The order of the monomials: `m` is above `n` if the quotient is a product of the
`A_{i,a}`. -/
theorem isAProductBelow_iff {n m : I × ℂˣ →₀ ℤ} :
    IsAProductBelow C q n m ↔ n ≠ m ∧ ∃ v, 0 ≤ v ∧ m - n = aMonomial C q v := by
  refine and_congr_right fun _ => ⟨fun ⟨β, hβ⟩ => ?_, fun ⟨v, hv, h⟩ => ?_⟩
  · refine ⟨β.mapRange (↑) Nat.cast_zero, fun x => ?_, ?_⟩
    · simp
    · rw [aMonomial_natCast, ← hβ, add_sub_cancel_left]
  · refine ⟨v.mapRange Int.toNat Int.toNat_zero, ?_⟩
    rw [← aMonomial_natCast, show (v.mapRange Int.toNat Int.toNat_zero).mapRange _ Nat.cast_zero = v
      from Finsupp.ext fun x => by simpa using hv x, ← h, add_sub_cancel]

/-- Value. For `𝔰𝔩₂` the monomial `A_a` is `Y_{a q} Y_{a q⁻¹}`.  So dividing the highest monomial
`Y_a Y_{a q ^ 2} ⋯ Y_{a q ^ (2 k - 2)}` of a Kirillov–Reshetikhin module by the product of the `A_b`
at the `k` points `b = a q, a q ^ 3, …` gives the inverse of the string shifted by one step, the
lowest monomial of the module. -/
theorem stringMonomial_sub_aMonomial (k : ℕ) (a : ℂˣ) :
    stringMonomial q 0 k a - aMonomial CartanDatum.slTwo q (stringMonomial q 0 k (a * q)) =
      -stringMonomial q 0 k (a * q ^ 2) := by
  have hA (c : ℂˣ) : aExponent CartanDatum.slTwo q 0 c =
      Finsupp.single (0, c * q⁻¹) 1 + Finsupp.single (0, c * q) 1 := by
    simp [aExponent, rootExponent, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]
  have h1 (s : ℕ) : a * q * q ^ (2 * s) * q⁻¹ = a * q ^ (2 * s) := by
    rw [mul_right_comm a q, mul_inv_cancel_right]
  have h2 (s : ℕ) : a * q * q ^ (2 * s) * q = a * q ^ 2 * q ^ (2 * s) := by
    rw [mul_right_comm a q, mul_assoc, ← pow_two, mul_right_comm]
  simp only [stringMonomial, map_sum, aMonomial_single, hA, one_smul, h1, h2,
    Finset.sum_add_distrib, sub_add_cancel_left]

end AMonomial

end Published2.QCharacter.MonomialsSanity
