/-
Tests for the nudged tensor product.
-/
import Canon.Lemmas.Links2.GrayMonoid.Chaotic
import Canon.Published2.GrayMonoid.NudgedTensor
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for `Published2.GrayMonoid.nudgedTensor`

* The tensor product with an identity 1-morphism is the tensor product with the object, and the
  tensor product of `f` and `g` is the composite of that of an identity with `g` and that of `f`
  with an identity.
* The interchange 2-isomorphisms form a natural isomorphism to the composite in the other order. Up
  to them the tensor product respects the composition of 1-morphisms.
* Example: in a Gray monoid whose 1-morphisms are the elements of a monoid `G`, with exactly one
  2-morphism between any two of them, the tensor product of `f` and `g` is `g * f`. For permutations
  of three letters it does not strictly respect composition.
-/

namespace Published2.GrayMonoid.NudgedTensorSanity

open CategoryTheory Bicategory

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The tensor product of an identity 1-morphism with `g` is the tensor product of the object with
`g`. -/
theorem obj_id_left (M : SemistrictMonoidal B) (A : B) {X X' : B} (g : X ⟶ X') :
    (nudgedTensor M A A X X').obj (𝟙 A, g) = (M.tensorLeft A).obj g := by
  simp [nudgedTensor, M.tensorRight_id]

/-- The tensor product of `f` with an identity 1-morphism is the tensor product of `f` with the
object. -/
theorem obj_id_right (M : SemistrictMonoidal B) {A A' : B} (f : A ⟶ A') (X : B) :
    (nudgedTensor M A A' X X).obj (f, 𝟙 X) = (M.tensorRight X).obj f := by
  simp [nudgedTensor, M.tensorLeft_id]

/-- The tensor product of `f` and `g` is made of those with identity 1-morphisms, the one of `g`
first. -/
theorem obj_comp_obj {B : Type} [Bicategory.{0, 0} B] [Bicategory.Strict B] (M : SemistrictMonoidal B)
    {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X') :
    (nudgedTensor M A A X X').obj (𝟙 A, g) ≫ (nudgedTensor M A A' X' X').obj (f, 𝟙 X') =
      (nudgedTensor M A A' X X').obj (f, g) := by
  rw [obj_id_left, obj_id_right]
  rfl

/-- The interchange 2-isomorphisms are natural: they lead from the tensor product to the composite
of `f ⊗ X` and `A' ⊗ g` in the other order. -/
theorem map_interchange (M : SemistrictMonoidal B) {A A' X X' : B} {f f' : A ⟶ A'} {g g' : X ⟶ X'}
    (α : f ⟶ f') (β : g ⟶ g') :
    (nudgedTensor M A A' X X').map (X := (f, g)) (Y := (f', g')) (α, β) ≫ (M.interchange f' g').hom =
      (M.interchange f g).hom ≫ ((M.tensorRight X).map α ▷ (M.tensorLeft A').obj g) ≫
        ((M.tensorRight X).obj f' ◁ (M.tensorLeft A').map β) := by
  simp only [nudgedTensor, Category.assoc]
  rw [M.interchange_naturality_left, ← Category.assoc, M.interchange_naturality_right]
  simp [whisker_exchange]

/-- Up to a 2-isomorphism the tensor product respects the composition of 1-morphisms. -/
theorem nonempty_obj_comp_iso (M : SemistrictMonoidal B) {A A' A'' X X' X'' : B} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : X ⟶ X') (g' : X' ⟶ X'') :
    Nonempty ((nudgedTensor M A A'' X X'').obj (f ≫ f', g ≫ g') ≅
      (nudgedTensor M A A' X X').obj (f, g) ≫ (nudgedTensor M A' A'' X' X'').obj (f', g')) := by
  refine ⟨eqToIso ?_ ≪≫ whiskerLeftIso ((M.tensorLeft A).obj g)
    (whiskerRightIso (M.interchange f g') ((M.tensorRight X'').obj f')) ≪≫ eqToIso ?_⟩
  · simp [nudgedTensor, M.tensorLeft_comp, M.tensorRight_comp]
  · simp [nudgedTensor]

end General

/-- If there is exactly one 2-morphism between any two 1-morphisms and these are the elements of a
monoid `G`, the tensor product of `f` and `g` is `g * f`. -/
theorem chaotic_obj (Q G : Type) [Monoid Q] [Monoid G] (x x' y y' : Chaotic Q G) (f g : G) :
    (nudgedTensor (chaotic Q G) x x' y y').obj (⟨f⟩, ⟨g⟩) = ⟨g * f⟩ :=
  rfl

/-- The tensor product does not strictly respect the composition of 1-morphisms. -/
theorem chaotic_perm {Q : Type} [Monoid Q] (x : Chaotic Q (Equiv.Perm (Fin 3))) :
    ¬ ∀ f f' g g' : x ⟶ x, (nudgedTensor (chaotic Q (Equiv.Perm (Fin 3))) x x x x).obj (f ≫ f', g ≫ g') =
      (nudgedTensor (chaotic Q (Equiv.Perm (Fin 3))) x x x x).obj (f, g) ≫
        (nudgedTensor (chaotic Q (Equiv.Perm (Fin 3))) x x x x).obj (f', g') := by
  intro h
  have h1 : 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * 1) = (1 * Equiv.swap 0 1 * (Equiv.swap 1 2 * 1) : Equiv.Perm (Fin 3)) :=
    congrArg Codiscrete.as (h ⟨Equiv.swap 0 1⟩ ⟨1⟩ ⟨1⟩ ⟨Equiv.swap 1 2⟩)
  revert h1
  decide

end Published2.GrayMonoid.NudgedTensorSanity
