/-
The knowledgeable Frobenius algebra object of the open-closed cobordism category.
-/
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable
import Canon.Lemmas.Links3.OpenClosed.Relations

/-!
# The interval and the circle as a knowledgeable Frobenius algebra object

In the category `2Cob^ext` of open-closed cobordisms the circle is a commutative and the interval a
symmetric Frobenius algebra object, and the zipper and the cozipper join them to a knowledgeable
Frobenius algebra object.

## Main definitions

* `Published3.OpenClosed.knowledgeableFrobenius`: the knowledgeable Frobenius algebra object.
-/

noncomputable section

namespace Published3.OpenClosed

open CategoryTheory OpenClosedWord

/-- The **knowledgeable Frobenius algebra object of `2Cob^ext`**.  The circle is a commutative
Frobenius algebra object: its multiplication is the pair of pants and its unit the disc.  The
interval is a symmetric one: its multiplication is the flat strip which merges two intervals and its
unit the half disc.  The comultiplications and the counits are these surfaces read backwards, and
the two algebras are joined by the zipper, from the circle to the interval, and the cozipper.

See more: lauda-pfeiffer-open-closed-strings p.21, lauda-pfeiffer-open-closed-strings p.22 -/
def knowledgeableFrobenius : KnowledgeableFrobenius OpenClosedWord :=
  letI : FrobeniusObj interval :=
    { mul := mergeHom
      one := halfDiscHom
      comul := splitHom
      counit := halfDiscCapHom
      one_mul := one_merge
      mul_one := merge_one
      mul_assoc := merge_assoc
      counit_comul := counit_split
      comul_counit := split_counit
      comul_assoc := split_assoc
      mul_comul := merge_split
      mul_comul' := merge_split' }
  letI : FrobeniusObj circle :=
    { mul := pantsHom
      one := discHom
      comul := copantsHom
      counit := capHom
      one_mul := one_pants
      mul_one := pants_one
      mul_assoc := pants_assoc
      counit_comul := counit_copants
      comul_counit := copants_counit
      comul_assoc := copants_assoc
      mul_comul := pants_copants
      mul_comul' := pants_copants' }
  { A := interval
    C := circle
    symmA := ⟨merge_symm⟩
    commC := ⟨pants_comm⟩
    ι := zipperHom
    ιStar := cozipperHom
    isKnowledgeable :=
      { one_hom := disc_zipper
        mul_hom := pants_zipper
        knowledge := zipper_merge
        duality := cozipper_adjoint
        cardy := split_merge } }

end Published3.OpenClosed

end
