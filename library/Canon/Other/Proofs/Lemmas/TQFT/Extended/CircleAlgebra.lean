import Canon.Other.Proofs.Lemmas.Category.Frobenius.Cocommutative
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.DualEvaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedDuality

/-!
# The algebra of the circle

In coherent cell data of the oriented presentation the circle `coev ≫ ev` is a commutative
Frobenius object in the symmetric monoidal category of endomorphisms of the unit object. Its
multiplication and comultiplication are the saddles, its unit and counit are the birth and the
death of a circle.
-/

namespace Canon.Bord2.Oriented.CellData

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : CellData M)

/-- The circle made of the two elbows. -/
abbrev circle : (unit : M) ⟶ unit := D.coev ≫ D.ev

/-- Pairs of pants and births of circles make the circle a monoid. -/
abbrev circleMonObj (hD : D.IsCoherent) : MonObj D.circle :=
  (D.coevAdjunction hD).monObj

/-- Pairs of pants and deaths of circles make the circle a comonoid. -/
abbrev circleComonObj (hD : D.IsCoherent) : ComonObj D.circle :=
  (D.evAdjunction hD).comonObj_o

/-- The circle is a Frobenius object. -/
theorem isFrobeniusObj_circle (hD : D.IsCoherent) :
    @IsFrobeniusObj _ _ _ D.circle (D.circleMonObj hD) (D.circleComonObj hD) :=
  (D.coevAdjunction hD).isFrobeniusObj (D.evAdjunction hD)

/-- The multiplication of the circle is commutative. -/
theorem isCommMonObj_circle (hD : D.IsCoherent) :
    @IsCommMonObj ((unit : M) ⟶ unit) _ _ _ D.circle (D.circleMonObj hD) :=
  (D.dualData hD).isCommMonObj (D.coevAdjunction hD)

/-- The comultiplication of the circle is cocommutative. -/
theorem isCommComonObj_circle (hD : D.IsCoherent) :
    @IsCommComonObj ((unit : M) ⟶ unit) _ _ _ D.circle (D.circleComonObj hD) := by
  let := D.circleMonObj hD
  let := D.circleComonObj hD
  have := D.isFrobeniusObj_circle hD
  have := D.isCommMonObj_circle hD
  exact IsFrobeniusObj.isCommComonObj D.circle

end Canon.Bord2.Oriented.CellData
