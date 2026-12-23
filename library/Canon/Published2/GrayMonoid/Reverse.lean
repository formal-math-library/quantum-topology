/-
The monoidal opposite of a semistrict monoidal 2-category.
-/
import Canon.Lemmas.Bicategory.Semistrict.Basic

/-!
# The monoidal opposite of a semistrict monoidal 2-category

The order of the tensor product of a semistrict monoidal 2-category (a Gray monoid) can be reversed,
as for a monoidal category. The 2-category stays the same; left and right tensor product trade
places and the interchange 2-isomorphisms are inverted.

## Main definitions

* `Published2.GrayMonoid.reverse`: the monoidal opposite of a semistrict monoidal 2-category.
-/

namespace Published2.GrayMonoid

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The *monoidal opposite* (or *reverse*) of a semistrict monoidal 2-category: the same 2-category
and unit object, with the tensor product `A ⊗ᵣ X = X ⊗ A` of objects, and of an object with a 1- or
2-morphism. The interchange 2-isomorphism of `f` and `g` is the inverse of the one of `g` and `f`.

See more: standard textbooks -/
def reverse (M : SemistrictMonoidal B) : SemistrictMonoidal B where
  tensorObj A X := M.tensorObj X A
  tensorUnit := M.tensorUnit
  tensorLeft A _ _ := M.tensorRight A
  tensorRight A _ _ := M.tensorLeft A
  tensorLeft_id := M.tensorRight_id
  tensorLeft_comp := M.tensorRight_comp
  tensorLeft_whiskerLeft := M.tensorRight_whiskerLeft
  tensorLeft_whiskerRight := M.tensorRight_whiskerRight
  tensorRight_id := M.tensorLeft_id
  tensorRight_comp := M.tensorLeft_comp
  tensorRight_whiskerLeft := M.tensorLeft_whiskerLeft
  tensorRight_whiskerRight := M.tensorLeft_whiskerRight
  tensorObj_unit_left := M.tensorObj_unit_right
  tensorObj_unit_right := M.tensorObj_unit_left
  tensorObj_assoc A X Y := (M.tensorObj_assoc Y X A).symm
  tensorLeft_unit := M.tensorRight_unit
  tensorRight_unit := M.tensorLeft_unit
  tensorLeft_tensorLeft A A' := M.tensorRight_tensorRight A' A
  tensorRight_tensorRight A A' := M.tensorLeft_tensorLeft A' A
  tensorLeft_tensorRight A A' X Y := (M.tensorLeft_tensorRight A' A X Y).symm
  interchange f g := (M.interchange g f).symm
  interchange_id_left A _ _ g := inv_eq_eqToHom _ _ (M.interchange_id_right g A)
  interchange_id_right f X := inv_eq_eqToHom _ _ (M.interchange_id_left X f)
  interchange_comp_left f f' g := by
    rw [Iso.symm_hom, ← cancel_epi (M.interchange g (f ≫ f')).hom, Iso.hom_inv_id, M.interchange_comp_right]
    simp
  interchange_comp_right f g g' := by
    rw [Iso.symm_hom, ← cancel_epi (M.interchange (g ≫ g') f).hom, Iso.hom_inv_id, M.interchange_comp_left]
    simp
  interchange_naturality_left α g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (M.interchange_naturality_right g α).symm
  interchange_naturality_right f _ _ β := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (M.interchange_naturality_left β f).symm
  interchange_tensorLeft A X X' Y Y' g h := by
    refine inv_heq_of_hom_heq (M.tensorObj_assoc Y X A).symm (M.tensorObj_assoc Y' X' A).symm ?_ ?_
      (M.interchange h ((M.tensorRight A).obj g)) ((M.tensorRight A).mapIso (M.interchange h g))
      (M.interchange_tensorRight A h g)
    · rw [M.tensorRight_comp]
      exact comp_heq_comp (M.tensorObj_assoc Y X A).symm (M.tensorObj_assoc Y X' A).symm
        (M.tensorObj_assoc Y' X' A).symm (M.tensorLeft_tensorRight_obj Y A g)
        (M.tensorRight_tensorRight_obj X' A h).symm
    · rw [M.tensorRight_comp]
      exact comp_heq_comp (M.tensorObj_assoc Y X A).symm (M.tensorObj_assoc Y' X A).symm
        (M.tensorObj_assoc Y' X' A).symm (M.tensorRight_tensorRight_obj X A h).symm
        (M.tensorLeft_tensorRight_obj Y' A g)
  interchange_tensorRight_tensorLeft X A A' Y Y' f h := by
    refine inv_heq_of_hom_heq (M.tensorObj_assoc Y X A).symm (M.tensorObj_assoc Y' X A').symm ?_ ?_
      (M.interchange h ((M.tensorLeft X).obj f)) (M.interchange ((M.tensorRight X).obj h) f)
      (M.interchange_tensorRight_tensorLeft X h f).symm
    · exact comp_heq_comp (M.tensorObj_assoc Y X A).symm (M.tensorObj_assoc Y X A').symm
        (M.tensorObj_assoc Y' X A').symm (M.tensorLeft_tensorLeft_obj Y X f)
        (M.tensorRight_tensorRight_obj X A' h).symm
    · exact comp_heq_comp (M.tensorObj_assoc Y X A).symm (M.tensorObj_assoc Y' X A).symm
        (M.tensorObj_assoc Y' X A').symm (M.tensorRight_tensorRight_obj X A h).symm
        (M.tensorLeft_tensorLeft_obj Y' X f)
  interchange_tensorRight C A A' X X' f g := by
    refine inv_heq_of_hom_heq (M.tensorObj_assoc C X A) (M.tensorObj_assoc C X' A') ?_ ?_
      (M.interchange ((M.tensorLeft C).obj g) f) ((M.tensorLeft C).mapIso (M.interchange g f))
      (M.interchange_tensorLeft C g f)
    · rw [M.tensorLeft_comp]
      exact comp_heq_comp (M.tensorObj_assoc C X A) (M.tensorObj_assoc C X A')
        (M.tensorObj_assoc C X' A') (M.tensorLeft_tensorLeft_obj C X f).symm
        (M.tensorLeft_tensorRight_obj C A' g).symm
    · rw [M.tensorLeft_comp]
      exact comp_heq_comp (M.tensorObj_assoc C X A) (M.tensorObj_assoc C X' A)
        (M.tensorObj_assoc C X' A') (M.tensorLeft_tensorRight_obj C A g).symm
        (M.tensorLeft_tensorLeft_obj C X' f).symm

end Published2.GrayMonoid
