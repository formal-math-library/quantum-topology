import Canon.Khovanov.ArcAlgebra.TangleComplex
import Canon.Lemmas.Khovanov.ArcAlgebra.StackCrossings
import Canon.Lemmas.Links3.Khovanov.SmallTangles
import Canon.Published3.Khovanov.InternalShift

/-!
# Tests for the internal shift

A positive crossing counts `-1` and a negative one `2`; the shifts of stacked diagrams add up; it is
the shift in the tangle complex and the exponent in the Kauffman bracket.
-/

namespace Published3.Khovanov.InternalShiftSanity

open CategoryTheory TangleB KhovanovArc SmallTangles

/-- The diagram of the unknot with one positive crossing has the shift `-1`. -/
theorem internalShift_positive :
    internalShift (kink true) (kinkOrientation true) = -1 := by
  decide +kernel

/-- The diagram of the unknot with one negative crossing has the shift `2`. -/
theorem internalShift_negative :
    internalShift (kink false) (kinkOrientation false) = 2 := by
  decide +kernel

/-- The shifts of stacked diagrams add up. -/
theorem internalShift_stack {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) :
    internalShift (D₂.stack D₁) (o₂.stack o₁ h) = internalShift D₂ o₂ + internalShift D₁ o₁ := by
  simp only [internalShift, xCount_stack, yCount_stack]
  push_cast
  ring

/-- The tangle complex is the complex of the cube with this internal shift, shifted by `x`. -/
theorem tangleComplex_eq {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation) :
    tangleComplex D o = (shiftFunctor (CochainComplex _ ℤ) (D.xCount o : ℤ)).obj
      (tangleCube D (internalShift D o)).totalComplex :=
  rfl

/-- The exponent of `q` in the normalised Kauffman bracket is this number. -/
theorem normalizedBracket_eq {a b : ℕ} (D : PD a b) (o : D.Orientation) :
    D.normalizedBracket o = ((-1 : LaurentPolynomial ℤ) ^ D.xCount o *
      LaurentPolynomial.T (internalShift D o)) • D.bracket :=
  rfl

end Published3.Khovanov.InternalShiftSanity
