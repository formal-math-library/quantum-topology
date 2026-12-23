import Canon.Other.Proofs.TQFT.Disc
import Canon.Other.Proofs.TQFT.Frobenius.Induced
import Canon.Other.Proofs.TQFT.Pants

/-!
# The four models as morphisms between circles

The pairs of pants and the discs as morphisms of the bordism category between tensor products of
the circle.

## Main definitions

* `Canon.TQFT.pantsMulHom`, `Canon.TQFT.pantsComulHom`, `Canon.TQFT.discToHom`,
  `Canon.TQFT.discFromHom`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.TQFT

/-- The pair of pants from two circles to one as a morphism. -/
def pantsMulHom : Bord.circle ⊗ Bord.circle ⟶ Bord.circle :=
  Bord.homMk pantsMul

/-- The pair of pants from one circle to two as a morphism. -/
def pantsComulHom : Bord.circle ⟶ Bord.circle ⊗ Bord.circle :=
  Bord.homMk pantsComul

/-- The disc out of the circle as a morphism. -/
def discToHom : Bord.circle ⟶ 𝟙_ (Bord 1) :=
  Bord.homMk discTo

/-- The disc into the circle as a morphism. -/
def discFromHom : 𝟙_ (Bord 1) ⟶ Bord.circle :=
  Bord.homMk discFrom

end Canon.TQFT
