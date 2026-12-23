import Canon.BarNatan.Cob3
import Canon.Lemmas.Links3.Frobenius.NumberedCircles
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of two-dimensional cobordisms

Every closed oriented one-manifold is a finite collection of circles. So the category `2Cob` of
closed oriented one-manifolds and two-dimensional cobordisms has a skeleton whose objects are the
natural numbers, the number `n` standing for `n` circles.

## Main definition

* `Published3.Frobenius.TwoCob.symmetric`: the skeleton of `2Cob` as a symmetric monoidal category.
-/

open CategoryTheory MonoidalCategory BarNatan

open BarNatan.Smoothing (circles)

namespace Published3.Frobenius

/-- The skeleton of the category `2Cob`: the full subcategory on the collections of `n` numbered
circles, one for every natural number `n`. -/
def TwoCob : Type :=
  InducedCategory (Cob3 0) fun n : ℕ => Cob3.of (circles n)

namespace TwoCob

instance category : Category TwoCob :=
  inferInstanceAs (Category (InducedCategory (Cob3 0) fun n : ℕ => Cob3.of (circles n)))

/-- The object of `n` numbered circles. -/
def of (n : ℕ) : TwoCob := n

/-- The number of circles. -/
def card (l : TwoCob) : ℕ := l

/-- A cobordism between numbered circles as a morphism. -/
def homMk {l m : TwoCob} (S : Cobordism (circles l.card) (circles m.card)) : l ⟶ m :=
  InducedCategory.homMk (Cob3.homMk S)

/-- The cobordism of a morphism. -/
def cob {l m : TwoCob} (S : l ⟶ m) : Cobordism (circles l.card) (circles m.card) :=
  Cob3.cob (InducedCategory.Hom.hom S)

/-- The cobordism of a bijection of the circles, which consists of cylinders. -/
def cylinders {l m : TwoCob} (e : Fin l.card ≃ Fin m.card) : l ≅ m where
  hom := homMk (Cobordism.ofIso (renumber e))
  inv := homMk (Cobordism.ofIso (renumber e.symm))
  hom_inv_id := congrArg homMk (Cobordism.ofIso_comp_ofIso_symm (renumber e))
  inv_hom_id := congrArg homMk (Cobordism.ofIso_symm_comp_ofIso (renumber e))

/-- Renumbering the circles is natural. -/
theorem comp_cylinders {l m l' m' : TwoCob} {e : Fin l.card ≃ Fin l'.card}
    {f : Fin m.card ≃ Fin m'.card} {S : l ⟶ m} {S' : l' ⟶ m'}
    (h : cob S' = Cobordism.transport (renumber e) (renumber f) (cob S)) :
    S ≫ (cylinders f).hom = (cylinders e).hom ≫ S' :=
  congrArg homMk (Cobordism.ofIso_comp_eq_comp_ofIso (renumber e) (renumber f) _ _ h).symm

/-- The data of the disjoint union in the skeleton of `2Cob`. The circles of the first collection
come before those of the second one. -/
instance monoidalStruct : MonoidalCategoryStruct TwoCob where
  tensorObj l m := of (m.card + l.card)
  tensorHom S T := homMk (sideBySide (cob S) (cob T))
  whiskerLeft l _ _ T := homMk (sideBySide (Cobordism.id (circles l.card)) (cob T))
  whiskerRight S m := homMk (sideBySide (cob S) (Cobordism.id (circles m.card)))
  tensorUnit := of 0
  associator l m n := cylinders (finCongr (Nat.add_assoc n.card m.card l.card).symm)
  leftUnitor _ := cylinders (Equiv.refl _)
  rightUnitor n := cylinders (finCongr (Nat.zero_add n.card))

/-- The disjoint union makes the skeleton of `2Cob` a monoidal category. -/
instance monoidal : MonoidalCategory TwoCob := .ofTensorHom
  (id_tensorHom_id := fun l m => congrArg homMk (sideBySide_id l.card m.card))
  (tensorHom_comp_tensorHom := fun S T S' T' =>
    congrArg homMk (sideBySide_comp (cob S) (cob T) (cob S') (cob T')))
  (associator_naturality := fun S T U => comp_cylinders (sideBySide_assoc (cob S) (cob T) (cob U)))
  (leftUnitor_naturality := fun S => comp_cylinders (id_sideBySide (cob S)))
  (rightUnitor_naturality := fun S => comp_cylinders (sideBySide_id_zero (cob S)))
  (pentagon := fun _ _ _ _ => congrArg homMk (IsProduct.eq
    ((IsProduct.sideBySide ⟨_, rfl⟩ (isProduct_id _)).comp
      (IsProduct.comp ⟨_, rfl⟩ (IsProduct.sideBySide (isProduct_id _) ⟨_, rfl⟩)))
    (IsProduct.comp ⟨_, rfl⟩ ⟨_, rfl⟩)))
  (triangle := fun _ _ => congrArg homMk (IsProduct.eq
    (IsProduct.comp ⟨_, rfl⟩ (IsProduct.sideBySide (isProduct_id _) ⟨rfl, rfl⟩))
    (IsProduct.sideBySide ⟨_, rfl⟩ (isProduct_id _))))

/-- **`2Cob` as a symmetric monoidal category.** This is its skeleton, in which the number `n`
stands for `n` numbered circles. The morphisms from `l` to `m` are the classes of oriented surfaces
that are cobordisms from `l` to `m` circles, composed by gluing. The tensor product is the disjoint
union, with the circles of the first collection before those of the second one, and the unit object
is the empty collection. The symmetry is the twist, the cylinders that exchange two collections of
circles.

See more: kock-frobenius-algebras-2d-tqft-notes p.13
See more: kock-frobenius-algebras-2d-tqft-notes p.11
Convention: the cobordisms are taken up to diffeomorphism, as those of `BarNatan.Cobordism` without corners. -/
instance symmetric : SymmetricCategory TwoCob where
  braiding l m := cylinders (swapBlocks l.card m.card)
  braiding_naturality_right _ _ _ T := comp_cylinders (sideBySide_comm (Cobordism.id _) (cob T))
  braiding_naturality_left S _ := comp_cylinders (sideBySide_comm (cob S) (Cobordism.id _))
  hexagon_forward l m n := congrArg homMk (ofIso_swapBlocks_right l.card m.card n.card)
  hexagon_reverse l m n := congrArg homMk (ofIso_swapBlocks_left l.card m.card n.card)
  symmetry l m := congrArg homMk (ofIso_swapBlocks_comp l.card m.card)

end TwoCob

end Published3.Frobenius
