/-
The extension data of a graded extension with a central structure.
-/
import Canon.Lemmas.Published5.CentralUnitIso
import Canon.Published5.ExtensionData

/-!
# Extensions of braided categories with a central structure

Let `E` be a graded extension of a braided fusion category `C`, with a central structure on the
embedding of `C`. The components of `E` are then invertible module categories over `C`, and the
tensor product of `E` is a product of module categories.

## Main definition

* `Published5.CentralStructure.extensionData`: the components of `E` as module categories, with the
  tensor product and the associator of `E`, as extension data.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type w} [Group G] {E : GradedExtension C G}

/-- The extension data of a graded extension `E` of a braided category `C`, with a central structure
on the embedding `ι` of `C`:
* the bimodule category of degree `g` is the component of `E` as a module category over `C`, with the
  action `c ⊙ x = ι c ⊗ x`, made into a bimodule category by the reversed braiding;
* the products of these categories are given by the tensor product of `E`;
* the associativity isomorphisms are those of `E`;
* the unit isomorphisms on the right are the half-braidings `ι c ⊗ x ≅ x ⊗ ι c`.

See more: bbcw-symmetry-fractionalization-defects p.164
See more: egno-tensor-categories p.281
See more: gjs-cyclic-extensions-fusion p.5

Convention: the right action is `x ⊙ c = c ⊙ x`, with the reversed braiding of `C` in its constraints, so that the central structure identifies it with `x ⊗ ι c`. -/
def CentralStructure.extensionData (s : CentralStructure E.incl) : ExtensionData C G where
  component g := (moduleComponent E g).revBimod
  product := s.componentProduct
  assoc := s.componentAssoc
  pentagon {f g h l _ _ _ _ _ _} _ _ _ _ _ _ _ _ _ _
      (w : (E.grading.component f).FullSubcategory) (x : (E.grading.component g).FullSubcategory)
      (y : (E.grading.component h).FullSubcategory) (z : (E.grading.component l).FullSubcategory) :=
    ObjectProperty.hom_ext _ (MonoidalCategory.pentagon w.obj x.obj y.obj z.obj)
  unit := s.unitFunctor
  unit_isEquivalence := E.ι_isEquivalence
  leftUnit _ _ := Iso.refl _
  isInducedIso_leftUnit := s.isInducedIso_leftUnit
  rightUnit {g} (x : (E.grading.component g).FullSubcategory) c :=
    ObjectProperty.isoMk _ (s.halfBraiding c x.obj)
  isInducedIso_rightUnit := s.isInducedIso_rightUnit
  triangle _ _ _ _ :=
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

end Published5

end
