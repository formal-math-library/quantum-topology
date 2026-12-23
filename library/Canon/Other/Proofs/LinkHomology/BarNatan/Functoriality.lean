import Canon.Other.Proofs.Category.UpToSign
import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DrawnPlanar
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The formal Khovanov complex on diagrams, up to homotopy and sign

The category of formal complexes over `Cob³/l` without boundary up to homotopy and sign, and the
complex of a drawn diagram as an object of it.

## Main definitions

* `Canon.BarNatan.KobUpToSign`: complexes up to homotopy, maps up to sign;
* `Canon.BarNatan.toKobUpToSign`: the projection from complexes;
* `Canon.DrawnDiagram.undottedBracket`: the formal bracket of a drawn diagram there.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace BarNatan

variable (k : Type*) [CommRing k]

/-- The category `Kob/±h(∅)`: complexes over the additive closure of `Cob³/l` without boundary,
chain maps taken up to homotopy and up to sign.

-/
def KobUpToSign : Type _ :=
  UpToSign (HomotopyCategory (Mat_ (UndottedCob k 0)) (ComplexShape.up ℤ))

instance : Category (KobUpToSign k) :=
  inferInstanceAs (Category (CategoryTheory.Quotient _))

/-- The projection of `Kob(∅)` to `Kob/±h(∅)`: a chain map goes to its homotopy class up to sign.
-/
abbrev toKobUpToSign : CochainComplex (Mat_ (UndottedCob k 0)) ℤ ⥤ KobUpToSign k :=
  HomotopyCategory.quotient (Mat_ (UndottedCob k 0)) (ComplexShape.up ℤ) ⋙ UpToSign.quotient _

end BarNatan

open BarNatan

/-- The formal bracket `[T]` of the code of a drawn diagram `T`, regarded in `Kob/±h(∅)`, as the
invariance theorem regards it in `Kob/h`. That bracket already has the states with `r + n₋`
crossings smoothed to `1` in degree `r`.

-/
def DrawnDiagram.undottedBracket (k : Type*) [CommRing k] (X : DrawnDiagram) : KobUpToSign k :=
  (toKobUpToSign k).obj
    ((VirtualTangleDiagram.ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram)

end Canon
