import Canon.RingTheory.PolynomialIdentity.Basic

namespace FreeAlgebra

variable {X : Type*}

/-- The printed form of a monic polynomial: some term of maximal total exponent sum has
coefficient `±1`. A term is a word `w` in the support of the coefficient function, its total
exponent sum is `w.length`, and `±1` is read literally as `1` or `-1`.
See more: Frohman–Kania-Bartoszynska–Lê, Unicity for representations of the Kauffman bracket
skein algebra, §2.3, unnumbered. -/
def MonicPrinted (f : FreeAlgebra ℤ X) : Prop :=
  ∃ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
    (∀ v ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, v.length ≤ w.length) ∧
      ((equivMonoidAlgebraFreeMonoid f).coeff w = 1 ∨
        (equivMonoidAlgebraFreeMonoid f).coeff w = -1)

/-- A polynomial `f ∈ ℤ⟨X⟩` is monic exactly when some word of maximal length in the support of
its coefficient function has coefficient `1` or `-1`. The unit condition of `Monic` is read as
`±1` by `Int.isUnit_iff`, and a unit coefficient is nonzero, so its word lies in the support
(`Finsupp.mem_support_iff`). -/
theorem monic_iff_exists_mem_support_length_max_coeff_eq_one_or_neg_one
    (f : FreeAlgebra ℤ X) :
    Monic f ↔ ∃ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      (∀ v ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, v.length ≤ w.length) ∧
        ((equivMonoidAlgebraFreeMonoid f).coeff w = 1 ∨
          (equivMonoidAlgebraFreeMonoid f).coeff w = -1) := by
  constructor
  · rintro ⟨w, hu, hmax⟩
    exact ⟨w, Finsupp.mem_support_iff.mpr hu.ne_zero, hmax, Int.isUnit_iff.mp hu⟩
  · rintro ⟨w, -, hmax, hpm⟩
    exact ⟨w, Int.isUnit_iff.mpr hpm, hmax⟩

/-- The module's `Monic` agrees with the printed form: a polynomial `f ∈ ℤ⟨X⟩` is monic if and
only if some word of maximal length in its support has coefficient `±1`. -/
theorem monic_iff_monicPrinted (f : FreeAlgebra ℤ X) : Monic f ↔ MonicPrinted f :=
  monic_iff_exists_mem_support_length_max_coeff_eq_one_or_neg_one f

end FreeAlgebra
