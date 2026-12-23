/-
The categorical group of braided autoequivalences.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence

/-!
# The categorical group of braided autoequivalences

The `k`-linear braided autoequivalences of a braided monoidal category, with monoidal natural
isomorphisms as morphisms and composition as tensor product, form a categorical group.

* `CategoryTheory.MonoidalCategory.BraidedAutGroupoid k C`: the underlying groupoid.
* `CategoryTheory.MonoidalCategory.braidedAutMonoidal k C`: its tensor product, by composition.
-/

universe v u w

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- Braided linear autoequivalences contain the identity and are closed under composition. -/
instance LaxMonoidalFunctor.isBraidedEquivalence_self_isMonoidal :
    (LaxMonoidalFunctor.isBraidedEquivalence k C C).IsMonoidal where
  prop_unit := (BraidedEquivalenceGroupoid.id k C).of.property
  prop_tensor F G hF hG :=
    (BraidedEquivalenceGroupoid.comp C (⟨⟨G, hG⟩⟩ : BraidedEquivalenceGroupoid k C C)
      ⟨⟨F, hF⟩⟩).of.property

namespace MonoidalCategory

/-- The groupoid underlying the categorical group `Aut^br(C)` of braided autoequivalences of a
`k`-linear braided monoidal category: the objects are the `k`-linear braided monoidal functors
`C ⥤ C` that are equivalences of categories, the morphisms are the monoidal natural isomorphisms.
The tensor product is `braidedAutMonoidal`; that each object is invertible for it is
`isCategoricalGroup_braidedAutGroupoid`.

See more: egno-tensor-categories p.280
See more: bbcw-symmetry-fractionalization-defects p.163
Convention: the type is the underlying groupoid; its tensor product is `braidedAutMonoidal`, composition, with inverses by `isCategoricalGroup_braidedAutGroupoid`. Monoidal functors are lax ones with invertible structure maps; the category is any linear braided one, generalising fusion categories. -/
abbrev BraidedAutGroupoid : Type (max u v) :=
  Core (LaxMonoidalFunctor.isBraidedEquivalence k C C).FullSubcategory

/-- The tensor product of the categorical group `Aut^br(C)` of braided autoequivalences is
composition: `F ⊗ G` applies `G` first and then `F`, with tensor structure the composite one, the
unit is the identity functor, and morphisms are composed horizontally.

See more: bbcw-symmetry-fractionalization-defects p.163
Convention: the tensor product is that of endofunctors under composition, restricted to the full subcategory of braided autoequivalences and to its core; `F ⊗ G` applies `G` first. -/
@[instance_reducible]
def braidedAutMonoidal :
    MonoidalCategory (Core (LaxMonoidalFunctor.isBraidedEquivalence k C C).FullSubcategory) :=
  inferInstance

/-- Every braided autoequivalence has an inverse up to monoidal natural isomorphism, so they
form a categorical group. -/
instance isCategoricalGroup_braidedAutGroupoid :
    IsCategoricalGroup (BraidedAutGroupoid k C) where
  isUnit_skeleton x := by
    obtain ⟨F, rfl⟩ := Quotient.exists_rep x
    exact ⟨⟨toSkeleton F, toSkeleton (BraidedEquivalenceGroupoid.inv F),
      ((Skeleton.toSkeleton_tensorObj F (BraidedEquivalenceGroupoid.inv F)).symm.trans
        (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.invCompIso F))).trans
          Skeleton.one_eq.symm,
      ((Skeleton.toSkeleton_tensorObj (BraidedEquivalenceGroupoid.inv F) F).symm.trans
        (congr_toSkeleton_of_iso (BraidedEquivalenceGroupoid.compInvIso F))).trans
          Skeleton.one_eq.symm⟩, rfl⟩

end MonoidalCategory

end CategoryTheory
