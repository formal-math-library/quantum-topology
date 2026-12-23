/-
Tests of the elements `G(b)` of the global crystal basis.
-/
import Canon.Crystal.IntegralGlobalBasis.Sanity
import Canon.Lemmas.Links3.Crystal.GlobalElement
import Canon.Published3.Crystal.GlobalElement

/-!
# The elements `G(b)`, tested

The element `G(b)` lies in the integral form, is fixed by the bar involution and has the class `b`,
and it is the only such element.  The map `b ↦ G(b)` is injective and its values are the members of
Lusztig's canonical basis.  For the classes of `1`, of the divided powers `θ_i^(n)` and of the
products `θ_i θ_j`, `i ≠ j`, the element `G(b)` is the given representative.
-/

namespace Published3.GlobalElementSanity

open QuantumGroup QuantumGroup.LusztigAlgebraB BasisCrystal
open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

/-- For every `b` there is exactly one element of the integral form and of `L(∞)` that is fixed by
the bar involution and has the class `b`. -/
theorem existsUnique_globalElement (b : crystal C) :
    ∃! G : LusztigAlgebraB C, G ∈ integralForm C ∧ bar C G = G ∧
      ∃ x : crystalLattice C, (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x = b.1 :=
  ⟨globalElement b, (eq_globalElement_iff b _).mp rfl, fun _ h => (eq_globalElement_iff b _).mpr h⟩

/-- A member of Lusztig's canonical basis is `G(b)` for its own class `b`. -/
theorem globalElement_eq_of_mem_canonicalBasis (b : crystal C) (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) ∈ canonicalBasis C) (hb : Submodule.Quotient.mk x = b.1) :
    globalElement b = x :=
  globalElement_eq (IntegralGlobalBasisSanity.eq_canonicalBasis C ▸ hx) hb

/-- The elements `G(b)` are the members of the global crystal basis, as a set of elements of the
integral form or of the rational form. -/
theorem range_globalElement : Set.range (globalElement (C := C)) = integralGlobalBasis C ∧
    Set.range (globalElement (C := C)) = LusztigAlgebraB.globalBasis C := by
  rw [← integralGlobalBasis_eq_globalBasis, and_self]
  ext G
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨h1, h2, x, hx, hb⟩ := (eq_globalElement_iff b _).mp rfl
    exact ⟨h1, hx ▸ x.2, h2, x, hx, hb ▸ b.2⟩
  · rintro ⟨h1, -, h2, x, rfl, hb⟩
    exact ⟨⟨_, hb⟩, ((eq_globalElement_iff ⟨_, hb⟩ _).mpr ⟨h1, h2, x, rfl, rfl⟩).symm⟩

/-- The elements `G(b)` are the members of Lusztig's canonical basis. -/
theorem range_globalElement_eq_canonicalBasis :
    Set.range (globalElement (C := C)) = canonicalBasis C :=
  range_globalElement.1.trans (IntegralGlobalBasisSanity.eq_canonicalBasis C)

/-- Different members of `B(∞)` have different elements `G(b)`. -/
theorem injective_globalElement : Function.Injective (globalElement (C := C)) := by
  intro b b' h
  obtain ⟨-, -, x, hx, hb⟩ := (eq_globalElement_iff b _).mp rfl
  obtain ⟨-, -, y, hy, hb'⟩ := (eq_globalElement_iff b' _).mp rfl
  rw [h, ← hy] at hx
  exact Subtype.ext (by rw [← hb, ← hb', Subtype.ext hx])

/-- For the class `b` of `1` the element `G(b)` is `1`. -/
theorem globalElement_one (b : crystal C) (x : crystalLattice C) (hx : (x : LusztigAlgebraB C) = 1)
    (hb : Submodule.Quotient.mk x = b.1) : globalElement b = 1 :=
  (globalElement_eq (hx ▸ IntegralGlobalBasisSanity.one_mem C) hb).trans hx

/-- For the class `b` of a divided power `θ_i^(n)` the element `G(b)` is `θ_i^(n)`. -/
theorem globalElement_dividedPower (i : I) (n : ℕ) (b : crystal C) (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n)
    (hb : Submodule.Quotient.mk x = b.1) : globalElement b =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) n :=
  (globalElement_eq (hx ▸ IntegralGlobalBasisSanity.dividedPower_theta_mem C i n) hb).trans hx

/-- For two different indices `i`, `j` and the class `b` of `θ_i θ_j` the element `G(b)` is
`θ_i θ_j`. -/
theorem globalElement_theta_mul_theta {i j : I} (hij : j ≠ i) (b : crystal C) (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) = theta C i * theta C j) (hb : Submodule.Quotient.mk x = b.1) :
    globalElement b = theta C i * theta C j :=
  (globalElement_eq (hx ▸ (IntegralGlobalBasisSanity.theta_mul_theta_mem C hij).1) hb).trans hx

end Published3.GlobalElementSanity
