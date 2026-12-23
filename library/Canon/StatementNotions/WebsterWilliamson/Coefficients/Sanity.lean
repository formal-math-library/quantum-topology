import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.BaseTwists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.PadicPowers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart

/-!
# Tests of the square roots of the number of elements of a finite field

* Some finite extension of the field of `ℓ`-adic numbers has a square root.
* If `ℓ` does not divide the number of elements, all its square roots in `E` are units of the ring
  of integers.
* Two square roots agree up to the sign.
* All conjugates of a square root have the absolute value `√q`.
* The square roots for a field with `m ^ 2` elements are `m` and `-m`. Every extension has them.
* The field of `3`-adic numbers has no square root of two.
* In characteristic `ℓ` no square root is a unit of the ring of integers.
-/

namespace WebsterWilliamson.SquareRoot.Sanity

open StatementNotions.WebsterWilliamson

variable {k : Type} {ℓ : ℕ} [Fact ℓ.Prime]

/-- Some finite extension of the field of `ℓ`-adic numbers has a square root. -/
theorem exists_nonempty [Field k] [Fintype k] [NeZero (ℓ : k)] :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E),
      Nonempty (SquareRoot E k) :=
  exists_squareRoot k ℓ

variable {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- If `ℓ` does not divide the number of elements, all its square roots in `E` are units of the ring
of integers. -/
theorem exists_eq_of_sq_eq (h : ℓ.Coprime (Nat.card k)) {x : E} (hx : x ^ 2 = Nat.card k) :
    ∃ r : SquareRoot E k, algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) r.1 = x := by
  have h₁ : IsIntegral ℤ_[ℓ] x := .of_pow two_pos (hx ▸ isIntegral_natCast ..)
  let y : IntegerRing E := (⟨x, h₁⟩ : integralClosure ℤ_[ℓ] E)
  have hy : y ^ 2 = Nat.card k := Subtype.ext hx
  have h₂ : IsUnit (Nat.card k : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 h)
  have h₃ : IsUnit (y ^ 2) := by
    simpa [hy] using h₂.map (algebraMap ℤ_[ℓ] (IntegerRing E))
  exact ⟨⟨((isUnit_pow_iff two_ne_zero).1 h₃).unit, hy⟩, rfl⟩

/-- Two square roots agree up to the sign. -/
theorem eq_or_eq_neg (r r' : SquareRoot E k) : r'.1 = r.1 ∨ r'.1 = -r.1 := by
  simp_rw [← Units.val_inj, Units.val_neg]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (r'.2.trans r.2.symm)

/-- All conjugates of a square root have the absolute value `√q`. -/
theorem isWeilNumber (r : SquareRoot E k) :
    IsWeilNumber (Nat.card k) 1 (algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) r.1) := by
  simpa using isWeilNumber_algebraMap_zpow (AlgebraicClosure ℚ_[ℓ]) r.2 1

/-- The square roots for a field with `m ^ 2` elements are `m` and `-m`. -/
theorem eq_natCast (r : SquareRoot E k) {m : ℕ} (hm : Nat.card k = m ^ 2) :
    (r.1 : IntegerRing E) = m ∨ (r.1 : IntegerRing E) = -m :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (r.2.trans (by rw [hm, Nat.cast_pow]))

/-- Every extension has a square root for a field with `m ^ 2` elements, if `ℓ` does not divide
`m`. -/
theorem nonempty_of_natCard_eq {m : ℕ} (hm : Nat.card k = m ^ 2) (h : ℓ.Coprime m) :
    Nonempty (SquareRoot E k) := by
  have h : IsUnit (m : ℤ_[ℓ]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 h)
  exact ⟨(h.map (algebraMap ℤ_[ℓ] (IntegerRing E))).unit, by simp [hm]⟩

/-- The field of `3`-adic numbers has no square root of two. -/
theorem isEmpty : IsEmpty (SquareRoot (⊥ : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]))
    (ZMod 2)) :=
  ⟨fun r ↦ pow_ne_intCast (c := 2) (by decide) r.1.1 (r.2.trans (by rw [Nat.card_zmod]; rfl))⟩

/-- In characteristic `ℓ` no square root is a unit of the ring of integers. -/
theorem isEmpty_of_charP [FiniteDimensional ℚ_[ℓ] E] [Field k] [Finite k] [CharP k ℓ] :
    IsEmpty (SquareRoot E k) := ⟨fun r ↦ by
  have := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k ℓ
  have h : (r.1 : IntegerRing E) ^ 2 = ℓ ^ (n : ℕ) := by
    rw [r.2, Nat.card_eq_fintype_card, hn, Nat.cast_pow]
  exact not_isUnit_natCast ℓ (IntegerRing E)
    ((isUnit_pow_iff n.ne_zero).1 (h ▸ r.1.isUnit.pow 2))⟩

end WebsterWilliamson.SquareRoot.Sanity
