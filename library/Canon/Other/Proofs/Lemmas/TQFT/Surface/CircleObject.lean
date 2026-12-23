import Canon.Other.Proofs.Lemmas.TQFT.Surface.AssociativityRelations
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CommutativityPants
import Canon.Other.Proofs.Lemmas.TQFT.Surface.FrobeniusRelations
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelClassification
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnitRelations

/-!
# The circle is a commutative Frobenius object of oriented bordisms

The discs are unit and counit, the pairs of pants product and coproduct. The structures are
definitions, to be made instances where they are used.

## Main definitions

* `TQFT.circleMonObj`, `TQFT.circleComonObj`.

## Main results

* `TQFT.isFrobeniusObj_circle`, `TQFT.isCommMonObj_circle`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

noncomputable section

namespace Canon.TQFT

/-- The circle with the disc and the pair of pants. -/
abbrev circleMonObj : MonObj Bord.circle where
  one := discFromHom
  mul := pantsMulHom
  one_mul := by
    have hm : (β_ Bord.circle Bord.circle).hom ≫ pantsMulHom = pantsMulHom :=
      braiding_comp_pantsMul
    rw [← hm, BraidedCategory.braiding_naturality_left_assoc,
      pantsMulHom_unit isModelHom_of_oneCriticalPoint, braiding_rightUnitor]
  mul_one := pantsMulHom_unit isModelHom_of_oneCriticalPoint
  mul_assoc := pantsMulHom_assoc isModelHom_of_oneCriticalPoint

/-- The circle with the reversed disc and pair of pants. -/
abbrev circleComonObj : ComonObj Bord.circle where
  counit := discToHom
  comul := pantsComulHom
  counit_comul := by
    have hd : pantsComulHom ≫ (β_ Bord.circle Bord.circle).hom = pantsComulHom :=
      pantsComul_comp_braiding
    rw [← hd, Category.assoc, ← BraidedCategory.braiding_naturality_right,
      reassoc_of% (pantsComulHom_counit isModelHom_of_oneCriticalPoint),
      rightUnitor_inv_braiding]
  comul_counit := pantsComulHom_counit isModelHom_of_oneCriticalPoint
  comul_assoc := (pantsComulHom_assoc isModelHom_of_oneCriticalPoint).symm

attribute [local instance] circleMonObj circleComonObj

/-- The Frobenius laws. -/
theorem isFrobeniusObj_circle : IsFrobeniusObj (X := Bord.circle) :=
  ⟨(pantsMulHom_frobenius isModelHom_of_oneCriticalPoint).1,
    (pantsMulHom_frobenius isModelHom_of_oneCriticalPoint).2⟩

/-- The product is commutative. -/
theorem isCommMonObj_circle : IsCommMonObj Bord.circle :=
  ⟨braiding_comp_pantsMul⟩

end Canon.TQFT
