/-
Ambidextrous traces on a class of objects of a pivotal category.
-/
import Canon.ModifiedTrace
import Canon.TensorCat.PartialTrace
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace

/-!
# Ambidextrous traces

Closing one strand of an endomorphism of `Y ⊗ X*` in a pivotal category leaves an endomorphism of
`Y` or one of `X*`, which turned round is an endomorphism of `X`. A family of linear forms on the
endomorphisms of the objects of a class is an ambidextrous trace when it has the same value on the
two. The trace of a spherical category is one; on simple objects of dimension zero there may be
others that do not vanish, and their values on the identities are modified dimensions.

## Main definitions

* `FurtherTheory.IsAmbidextrousTrace k O t`: `t` is an ambidextrous trace on the class `O`.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

universe w v u

/-- A family `t` of linear forms on the endomorphisms of the objects of a pivotal `k`-linear
category is an *ambidextrous trace* on the class `O` when it is a left and a right one: for `X` and
`Y` in `O` and an endomorphism of `Y ⊗ Xᘁ` or of `Xᘁ ⊗ Y`, closing the strand `Xᘁ` gives an
endomorphism of `Y` with the same value as the endomorphism of `X` that is left when the strand `Y`
is closed and the other one turned round. On an ideal these are the traces on the ideal, cyclic and
compatible with the partial traces on both sides (`isAmbidextrousTrace_iff_of_isIdeal`).

See more: geer-patureau-virelizier-traces-ideals p.18
See more: geer-patureau-virelizier-traces-ideals p.9
Convention: the trace is left and right ambidextrous at once, where the page names the two one-sided notions; the family has a form for every object, and those of objects outside `O` are not used. -/
structure IsAmbidextrousTrace (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] (O : ObjectProperty C)
    (t : ∀ X : C, (X ⟶ X) →ₗ[k] k) : Prop where
  /-- The left law. -/
  left : ∀ X Y : C, O X → O Y → ∀ f : Y ⊗ Xᘁ ⟶ Y ⊗ Xᘁ,
    t X ((pivotalIso X).hom ≫ (partialTraceMinus pivotalNatIso f)ᘁ ≫ (pivotalIso X).inv) =
      t Y (partialTracePlus pivotalNatIso f)
  /-- The right law. -/
  right : ∀ X Y : C, O X → O Y → ∀ f : Xᘁ ⊗ Y ⟶ Xᘁ ⊗ Y,
    t X ((pivotalIso X).hom ≫ (partialTracePlus pivotalNatIso f)ᘁ ≫ (pivotalIso X).inv) =
      t Y (partialTraceMinus pivotalNatIso f)

end FurtherTheory
