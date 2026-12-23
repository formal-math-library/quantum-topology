import Canon.RingTheory.Localization.FractionRing.Elementary
import Mathlib.Algebra.CharP.Algebra

namespace FormalFraction.Sanity

/-- `(1, 2) ∼ (2, 4)` over `ℤ`: equal fractions with different representatives are related.

Catalogue: nt-con-formal-fractions-and-their-equivalence-relation. -/
theorem rel_one_two_two_four :
    Rel (⟨1, 2, by norm_num⟩ : FormalFraction ℤ) ⟨2, 4, by norm_num⟩ := by
  show (1 : ℤ) * 4 = 2 * 2
  norm_num

/-- `(1, 2) ≁ (2, 1)` over `ℤ`: `1/2` and `2/1` are different fractions (although
`1 · 2 = 2 · 1`, so the relation `a₁ a₂ = b₁ b₂` would identify them).

Catalogue: nt-con-formal-fractions-and-their-equivalence-relation. -/
theorem not_rel_one_two_two_one :
    ¬ Rel (⟨1, 2, by norm_num⟩ : FormalFraction ℤ) ⟨2, 1, by norm_num⟩ := by
  show ¬ (1 : ℤ) * 1 = 2 * 2
  norm_num

/-- Over any integral domain, `(a, b) ∼ (c a, c b)` for every `c ≠ 0`.

Catalogue: nt-con-formal-fractions-and-their-equivalence-relation. -/
theorem rel_mul_left {D : Type*} [CommRing D] [IsDomain D] (x : FormalFraction D) {c : D}
    (hc : c ≠ 0) : Rel x ⟨c * x.num, c * x.den, mul_ne_zero hc x.den_ne_zero⟩ := by
  show x.num * (c * x.den) = c * x.num * x.den
  ring

end FormalFraction.Sanity

namespace FormalFractionClass.Sanity

/-- `[1, 2] + [1, 2] = [1, 1]` over `ℤ`.

Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
theorem half_add_half :
    mk (1 : ℤ) 2 (by norm_num) + mk 1 2 (by norm_num) = mk 1 1 (by norm_num) := by
  apply Quotient.sound
  show ((1 : ℤ) * 2 + 1 * 2) * 1 = 1 * (2 * 2)
  norm_num

/-- `[2, 3] · [3, 2] = [1, 1]` over `ℤ`.

Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
theorem two_thirds_mul_three_halves :
    mk (2 : ℤ) 3 (by norm_num) * mk 3 2 (by norm_num) = mk 1 1 (by norm_num) := by
  apply Quotient.sound
  show ((2 : ℤ) * 3) * 1 = 1 * (3 * 2)
  norm_num

/-- `[1, 2] + [1, 3] ≠ [2, 5]` over `ℤ`: fractions are not added numerator-wise and
denominator-wise.

Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
theorem half_add_third_ne :
    mk (1 : ℤ) 2 (by norm_num) + mk 1 3 (by norm_num) ≠ mk 2 5 (by norm_num) := by
  intro h
  have h' : ((1 : ℤ) * 3 + 1 * 2) * 5 = 2 * (2 * 3) := Quotient.exact h
  norm_num at h'

/-- The image of `2 : ℤ` in `FractionRing ℤ` is non-zero. -/
private theorem two_ne_zero' : algebraMap ℤ (FractionRing ℤ) 2 ≠ 0 := fun h0 =>
  (by norm_num : (2 : ℤ) ≠ 0)
    (IsFractionRing.injective ℤ (FractionRing ℤ) (by rw [h0, map_zero]))

/-- `[1, 2]`, read as a fraction in `FractionRing ℤ`, times `2` is `1`.

Catalogue: nt-not-fraction-notation-a-b-for-elements-of-the-field-of-fractions. -/
theorem toFractionRing_half_mul_two :
    toFractionRing (mk (1 : ℤ) 2 (by norm_num)) * algebraMap ℤ (FractionRing ℤ) 2 = 1 := by
  rw [toFractionRing_mk, div_mul_cancel₀ _ two_ne_zero', map_one]

/-- `[1, 2]` and `[1, 3]` name different elements of `FractionRing ℤ`.

Catalogue: nt-not-fraction-notation-a-b-for-elements-of-the-field-of-fractions. -/
theorem toFractionRing_half_ne_third :
    toFractionRing (mk (1 : ℤ) 2 (by norm_num)) ≠ toFractionRing (mk (1 : ℤ) 3 (by norm_num)) := by
  have h3 : algebraMap ℤ (FractionRing ℤ) 3 ≠ 0 := fun h0 =>
    (by norm_num : (3 : ℤ) ≠ 0)
      (IsFractionRing.injective ℤ (FractionRing ℤ) (by rw [h0, map_zero]))
  intro h
  rw [toFractionRing_mk, toFractionRing_mk, div_eq_div_iff two_ne_zero' h3, ← map_mul,
    ← map_mul] at h
  have h' : (1 : ℤ) * 3 = 1 * 2 := IsFractionRing.injective ℤ (FractionRing ℤ) h
  norm_num at h'

end FormalFractionClass.Sanity

namespace FractionRing.Sanity

/-- The field of fractions of `ℤ` is `ℚ`: `FractionRing ℤ` is isomorphic to `ℚ` as a `ℤ`-algebra.

Catalogue: nt-def-field-of-fractions. -/
theorem nonempty_algEquiv_int_rat : Nonempty (FractionRing ℤ ≃ₐ[ℤ] ℚ) :=
  ⟨FractionRing.algEquiv ℤ ℚ⟩

/-- `ℤ` is not its own field of fractions: `2` would have to be a unit of `ℤ`.

Catalogue: nt-def-field-of-fractions. -/
theorem not_isFractionRing_int_int : ¬ IsFractionRing ℤ ℤ := by
  intro h
  have hu : IsUnit (algebraMap ℤ ℤ 2) :=
    IsLocalization.map_units ℤ (⟨2, mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num)⟩ :
      nonZeroDivisors ℤ)
  rw [Algebra.algebraMap_self, RingHom.id_apply, Int.isUnit_iff] at hu
  norm_num at hu

end FractionRing.Sanity

namespace FormalFraction.Sanity

/-- The formal fraction `(1, 2)` over the integral domain `ℤ`: numerator `1`, non-zero
denominator `2`, a representative of `1/2 ∈ ℚ`.

Catalogue: nt-con-formal-fractions-and-their-equivalence-relation. -/
def oneHalf_prepWitness : FormalFraction ℤ :=
  ⟨1, 2, by norm_num⟩

/-- The numerator and denominator of `oneHalf_prepWitness` are `1` and `2`, so the pair is
neither `(0, 1)` nor `(1, 1)`.

Catalogue: nt-con-formal-fractions-and-their-equivalence-relation. -/
theorem oneHalf_prepWitness_num_den :
    oneHalf_prepWitness.num = 1 ∧ oneHalf_prepWitness.den = 2 :=
  ⟨rfl, rfl⟩

end FormalFraction.Sanity

namespace FormalFractionClass.Sanity

/-- Equality of classes of formal fractions is decidable when equality in `D` is: `[a₁, b₁]` and
`[a₂, b₂]` are equal exactly when `a₁ b₂ = a₂ b₁`.

Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
instance decidableEqOfDecidableEq {D : Type*} [CommRing D] [IsDomain D] [DecidableEq D] :
    DecidableEq (FormalFractionClass D) := fun p q =>
  Quotient.recOnSubsingleton₂
    (motive := fun p q : Quotient (FormalFraction.setoid D) => Decidable (p = q)) p q
    fun x y => decidable_of_iff (x.num * y.den = y.num * x.den)
      ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-- The product of the formal fractions `[1, 2]` and `[1, 2]` is `[1, 4]`, i.e. `1/2 · 1/2 = 1/4`.
The equivalence is checked by cross-multiplying: `(1 * 1) * 4 = 1 * (2 * 2)`.

Catalogue: nt-def-addition-and-multiplication-of-formal-fraction-equivalence-c. -/
theorem half_mul_half :
    mk (1 : ℤ) 2 (by norm_num) * mk 1 2 (by norm_num) = mk 1 4 (by norm_num) := by
  apply Quotient.sound
  show ((1 : ℤ) * 1) * 4 = 1 * (2 * 2)
  norm_num

/-- `[1, 2]`, read as a fraction and carried to `ℚ`, is `1 / 2`; a reading of `[a, b]` as the
reciprocal `b / a` would give `2`, and `[1, 1]` would not separate the two readings.

Catalogue: nt-not-fraction-notation-a-b-for-elements-of-the-field-of-fractions. -/
theorem toFractionRing_half_toRat :
    FractionRing.algEquiv ℤ ℚ (toFractionRing (mk (1 : ℤ) 2 (by norm_num))) = 1 / 2 := by
  rw [toFractionRing_mk, map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
  norm_num

/-- The field of fractions of `ℤ` has characteristic zero, since `ℤ` embeds in it.

Catalogue: nt-def-field-of-fractions. -/
instance charZero_fractionRing_int : CharZero (FractionRing ℤ) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective ℤ (FractionRing ℤ))

/-- `[1, 2]` is the fraction `1 / 2` of `FractionRing ℤ`. Catches a reading of `[a, b]` as the
reciprocal `b / a`, which gives `2`; `[1, 1]` would not separate the two readings.

Catalogue: nt-not-fraction-notation-a-b-for-elements-of-the-field-of-fractions. -/
theorem toFractionRing_half_eq_half :
    toFractionRing (mk (1 : ℤ) 2 (by norm_num)) = 1 / 2 := by
  rw [toFractionRing_mk, map_one, map_ofNat]

end FormalFractionClass.Sanity

namespace FractionRing.Sanity

/-- Agreement of Mathlib's `FractionRing D` with the source's field of fractions `K`: reading the
class `[a, b]` as `τ(a) / τ(b)`, with `τ = algebraMap D (FractionRing D)`, is a bijection from `K`
onto `FractionRing D`, compatible with Shoup's `+` and `·`, sending `[a, 1]` to `τ(a)`.

Catalogue: nt-def-field-of-fractions. -/
theorem fractionRing_agreement (D : Type*) [CommRing D] [IsDomain D] :
    Function.Bijective (FormalFractionClass.toFractionRing (D := D)) ∧
      (∀ x y : FormalFractionClass D, FormalFractionClass.toFractionRing (x + y) =
        FormalFractionClass.toFractionRing x + FormalFractionClass.toFractionRing y) ∧
      (∀ x y : FormalFractionClass D, FormalFractionClass.toFractionRing (x * y) =
        FormalFractionClass.toFractionRing x * FormalFractionClass.toFractionRing y) ∧
      ∀ a : D, FormalFractionClass.toFractionRing (FormalFractionClass.mk a 1 one_ne_zero) =
        algebraMap D (FractionRing D) a := by
  have hτ : ∀ {b : D}, b ≠ 0 → algebraMap D (FractionRing D) b ≠ 0 := fun hb h0 =>
    hb (IsFractionRing.injective D (FractionRing D) (by rw [h0, map_zero]))
  refine ⟨⟨fun p q => ?_, fun z => ?_⟩, fun p q => ?_, fun p q => ?_, fun a => ?_⟩
  · refine Quotient.inductionOn₂ (motive := fun p q : Quotient (FormalFraction.setoid D) =>
      FormalFractionClass.toFractionRing p = FormalFractionClass.toFractionRing q → p = q)
      p q fun x y h => Quotient.sound ?_
    change algebraMap D (FractionRing D) x.num / algebraMap D (FractionRing D) x.den =
      algebraMap D (FractionRing D) y.num / algebraMap D (FractionRing D) y.den at h
    rw [div_eq_div_iff (hτ x.den_ne_zero) (hτ y.den_ne_zero), ← map_mul, ← map_mul] at h
    exact IsFractionRing.injective D (FractionRing D) h
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective D z
    exact ⟨FormalFractionClass.mk a b (nonZeroDivisors.ne_zero hb), rfl⟩
  · refine Quotient.inductionOn₂ (motive := fun p q : FormalFractionClass D =>
      FormalFractionClass.toFractionRing (p + q) =
        FormalFractionClass.toFractionRing p + FormalFractionClass.toFractionRing q)
      p q fun x y => ?_
    change algebraMap D (FractionRing D) (x.num * y.den + y.num * x.den) /
        algebraMap D (FractionRing D) (x.den * y.den) =
      algebraMap D (FractionRing D) x.num / algebraMap D (FractionRing D) x.den +
        algebraMap D (FractionRing D) y.num / algebraMap D (FractionRing D) y.den
    rw [div_add_div _ _ (hτ x.den_ne_zero) (hτ y.den_ne_zero), map_add, map_mul, map_mul,
      map_mul]
    ring
  · refine Quotient.inductionOn₂ (motive := fun p q : FormalFractionClass D =>
      FormalFractionClass.toFractionRing (p * q) =
        FormalFractionClass.toFractionRing p * FormalFractionClass.toFractionRing q)
      p q fun x y => ?_
    change algebraMap D (FractionRing D) (x.num * y.num) /
        algebraMap D (FractionRing D) (x.den * y.den) =
      algebraMap D (FractionRing D) x.num / algebraMap D (FractionRing D) x.den *
        (algebraMap D (FractionRing D) y.num / algebraMap D (FractionRing D) y.den)
    rw [div_mul_div_comm, map_mul, map_mul]
  · rw [FormalFractionClass.toFractionRing_mk, map_one, div_one]

end FractionRing.Sanity
