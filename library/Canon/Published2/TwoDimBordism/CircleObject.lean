/-
The circle as a monoid and as a comonoid in the oriented bordism category of dimension two.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Mathlib.CategoryTheory.Monoidal.Comon_

/-!
# The circle as a monoid and as a comonoid

In the monoidal category of closed oriented one-manifolds and classes of oriented surfaces the
circle carries a product and a coproduct: the pair of pants read in its two directions.  The disc,
read in its two directions, is the unit of the one and the counit of the other.

## Main definitions

* `Published2.TwoDimBordism.circleMonObj`: the circle as a monoid object.
* `Published2.TwoDimBordism.circleComonObj`: the circle as a comonoid object.
-/

open CategoryTheory MonoidalCategory BordismB

noncomputable section

namespace Published2.TwoDimBordism

/-- The circle as a monoid object of the oriented bordism category of dimension two: the unit is
the class of the disc, a morphism from the empty manifold to the circle, and the product is the
class of the pair of pants, a morphism from two circles to one circle.

See more: kock-frobenius-algebras-2d-tqft-notes p.45
See more: kock-frobenius-algebras-2d-tqft-notes p.16 -/
abbrev circleMonObj : MonObj circle where
  one := Hom.mk disc
  mul := Hom.mk pants
  one_mul := mk_disc_whiskerRight_comp_mk_pants
  mul_one := whiskerLeft_mk_disc_comp_mk_pants
  mul_assoc := mk_pants_whiskerRight_comp_mk_pants

/-- The circle as a comonoid object of the oriented bordism category of dimension two: the counit
is the class of the reversed disc, a morphism from the circle to the empty manifold, and the
coproduct is the class of the reversed pair of pants, a morphism from one circle to two circles.

See more: kock-frobenius-algebras-2d-tqft-notes p.45
See more: kock-frobenius-algebras-2d-tqft-notes p.16 -/
abbrev circleComonObj : ComonObj circle where
  counit := Hom.mk cap
  comul := Hom.mk copants
  counit_comul := mk_copants_comp_mk_cap_whiskerRight
  comul_counit := mk_copants_comp_whiskerLeft_mk_cap
  comul_assoc := Hom.reverse_comp_whiskerLeft_reverse mk_pants_whiskerRight_comp_mk_pants

end Published2.TwoDimBordism
