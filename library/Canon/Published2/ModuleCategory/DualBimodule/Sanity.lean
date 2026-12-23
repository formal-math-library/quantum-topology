/-
Tests for the dual of a bimodule category.
-/
import Canon.CategoryTheory.Monoidal.Module.Dual
import Canon.Published2.ModuleCategory.DualBimodule
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for the dual of a bimodule category

* The formulas for the two actions on objects and on morphisms.
* The regular bimodule category: `x ↦ op (ᘁx)` carries the multiplication by `c` from one side to
  the action of `c` on the dual from the same side.
* A group as a category with the group as its objects: `c` acts on `op x` as `op (x c⁻¹)` from the
  left and as `op (c⁻¹ x)` from the right. For the permutations of three letters the two differ.
* The actions and the middle associator are those of the library's dual `RightDualBimodule`.
-/

namespace Published2.DualBimodule.Sanity

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Opposite

universe v₁ u₁ v₂ u₂ v u

attribute [local instance] leftAction rightAction

section Formulas

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {M : Type u₂} [Category.{v₂} M]

/-- An object `c` acts on `op m` from the left through the right action of its left dual, and a
morphism of `C` through its left dual. -/
theorem leftAction_formulas [MonoidalRightAction C M] (c : C) (m : M) :
    c ⊙ₗ op m = op (m ⊙ᵣ (ᘁc : C)) ∧
      (∀ {m' : M} (g : m ⟶ m'), c ⊴ₗ g.op = (g ⊵ᵣ (ᘁc : C)).op) ∧
      ∀ {c' : C} (f : c ⟶ c'), f ⊵ₗ op m = (m ⊴ᵣ (ᘁf)).op :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- An object `c` acts on `op m` from the right through the left action of its left dual, and a
morphism of `C` through its left dual. -/
theorem rightAction_formulas [MonoidalLeftAction C M] (c : C) (m : M) :
    op m ⊙ᵣ c = op ((ᘁc : C) ⊙ₗ m) ∧
      (∀ {m' : M} (g : m ⟶ m'), g.op ⊵ᵣ c = ((ᘁc : C) ⊴ₗ g).op) ∧
      ∀ {c' : C} (f : c ⟶ c'), op m ⊴ᵣ f = ((ᘁf) ⊵ₗ m).op :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The regular bimodule category is its own dual: `x ↦ op (ᘁx)` carries the multiplication by `c`
from the left and from the right to the actions of `c` on the dual. -/
theorem nonempty_iso_regular (c x : C) :
    Nonempty (op (ᘁ(c ⊗ x) : C) ≅ c ⊙ₗ op (ᘁx : C)) ∧
      Nonempty (op (ᘁ(x ⊗ c) : C) ≅ op (ᘁx : C) ⊙ᵣ c) :=
  ⟨⟨(leftDualTensorIso c x).symm.op⟩, ⟨(leftDualTensorIso x c).symm.op⟩⟩

end Formulas

/-- A group as a monoidal category, with its elements as objects and only identities as morphisms:
`c` acts on the dual of the regular bimodule category by division by `c`, from the left as
`op (x c⁻¹)` and from the right as `op (c⁻¹ x)`. -/
theorem discrete_group {G : Type} [Group G] [LeftRigidCategory (Discrete G)] (c x : G) :
    (Discrete.mk c ⊙ₗ op (Discrete.mk x) = op (Discrete.mk (x * c⁻¹))) ∧
      op (Discrete.mk x) ⊙ᵣ Discrete.mk c = op (Discrete.mk (c⁻¹ * x)) := by
  have h : (ᘁ(Discrete.mk c) : Discrete G) = Discrete.mk c⁻¹ :=
    Discrete.ext (eq_inv_of_mul_eq_one_right (Discrete.eq_of_hom (ε_ (ᘁ(Discrete.mk c)) _)))
  exact ⟨congrArg (fun y : Discrete G => op (Discrete.mk x ⊗ y)) h,
    congrArg (fun y : Discrete G => op (y ⊗ Discrete.mk x)) h⟩

/-- In the discrete category of a group every object has its inverse as a left dual. -/
@[instance_reducible]
def leftRigid (G : Type) [Group G] : LeftRigidCategory (Discrete G) where
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := Discrete.eqToHom (inv_mul_cancel X.as).symm
          evaluation' := Discrete.eqToHom (mul_inv_cancel X.as) } }

/-- Two transpositions of three letters that do not commute: the actions of the one on the other in
the dual are the two cycles, one from each side. -/
theorem discrete_perm :
    letI := leftRigid (Equiv.Perm (Fin 3))
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let x : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    Discrete.mk c ⊙ₗ op (Discrete.mk x) = op (Discrete.mk (finRotate 3)⁻¹) ∧
      op (Discrete.mk x) ⊙ᵣ Discrete.mk c = op (Discrete.mk (finRotate 3)) := by
  let _ := leftRigid (Equiv.Perm (Fin 3))
  obtain ⟨h, h'⟩ := discrete_group (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
  exact ⟨h.trans (congrArg (fun g => op (Discrete.mk g)) (by decide)),
    h'.trans (congrArg (fun g => op (Discrete.mk g)) (by decide))⟩

/-- The two actions are those of the library's dual of a bimodule category. -/
theorem eq_rightDualBimodule (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [LeftRigidCategory C] (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]
    [MonoidalRightAction C M] :
    letI := leftDualMonoidal C
    leftAction C M =
        (inferInstance : MonoidalLeftAction C
          (RightDualBimodule C C M (fun _ _ => rfl) fun _ _ => rfl)) ∧
      rightAction C M =
        (inferInstance : MonoidalRightAction C
          (RightDualBimodule C C M (fun _ _ => rfl) fun _ _ => rfl)) :=
  ⟨rfl, rfl⟩

/-- The middle associator of the dual of the regular bimodule category is the associator of `C` at
the left duals. -/
theorem middleAssocIso_regular (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] (d x c : C) :
    (bimoduleCategory C C C).middleAssocIso d (op x) c = (α_ (ᘁc : C) x (ᘁd)).op :=
  rfl

/-- The dual of a bimodule category is the library's dual also as a bimodule category. -/
theorem middleAssocIso_eq_rightDualBimodule (C D M : Type u) [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] [Category.{v} D] [MonoidalCategory D] [LeftRigidCategory D]
    [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [TensorCat.BimoduleCategory C D M] [BimoduleAction C D M]
    (h : ∀ (c : C) (m : M) (d : D),
      TensorCat.BimoduleCategory.middleAssocIso c m d = BimoduleAction.middleAssoc c m d)
    (d : D) (m : M) (c : C) :
    letI := leftDualMonoidal C
    letI := leftDualMonoidal D
    (bimoduleCategory C D M).middleAssocIso d (op m) c =
      BimoduleAction.middleAssoc (M := RightDualBimodule C D M (fun _ _ => rfl) fun _ _ => rfl)
        d (op m) c :=
  congrArg Iso.op (h (ᘁc) m (ᘁd))

end Published2.DualBimodule.Sanity
