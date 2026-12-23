/-
Tests for the internal Hom of a module category in the opposite category.
-/
import Canon.Lemmas.Links2.InternalHom.OneObject
import Canon.Published2.InternalHom.Opposite

/-!
# Tests for the internal Hom in the opposite module category

* The bijections of the adjunction, read through the evaluations of the internal Homs: they
  determine it.
* Module categories over finite multitensor categories satisfy the hypotheses.
* The one-object category of a commutative group: the bijections are the multiplications by the
  evaluation of the duality, divided by the evaluation of the internal Hom.
-/

namespace Published2.InternalHom.OppositeSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂

attribute [local instance] DualBimodule.rightAction

section General

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] [HasInternalHom C M]

/-- The morphism `g : c ⟶ Hom(m, n)` matched with `f : m ⟶ ᘁc ⊙ₗ n` is the one whose transpose is
`f`, acted on by `c`, followed by the evaluation of `c` on its left dual. -/
theorem homEquiv_eq_iff {c : C} {m n : M} (f : m ⟶ (ᘁc : C) ⊙ₗ n)
    (g : c ⟶ (internalHomFunctor C m).obj n) :
    (oppositeAdjunction C n).homEquiv c (op m) f.op = g ↔
      g ⊵ₗ m ≫ internalHomEv C m n =
        c ⊴ₗ f ≫ (αₗ c (ᘁc : C) n).inv ≫ ε_ (ᘁc : C) c ⊵ₗ n ≫ (λₗ n).hom := by
  have h : (oppositeAdjunction C n).homEquiv c (op m) f.op =
      (internalHomAdjunction C m).homEquiv c n
        (((TensorCat.actionLeftAdjunction M (ᘁc : C) c).homEquiv m n).symm f) :=
    DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) c) (op m)) f.op
  exact (Eq.congr_left h).trans ((Equiv.eq_symm_apply _).symm.trans
    ((Eq.congr ((TensorCat.actionLeftAdjunction M (ᘁc : C) c).homEquiv_counit m n f)
      ((internalHomAdjunction C m).homEquiv_counit c n g)).trans eq_comm))

/-- The source's setting: over a finite multitensor category with left duals, every module category
has this adjunction. -/
theorem isLeftAdjoint_of_isModuleCategory (k : Type*) [Field k] (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [LeftRigidCategory A]
    [TensorCat.IsFiniteAbelian k A] {N : Type u₂} [Category.{v₁} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction A N] [TensorCat.IsModuleCategory k A N] (n : N) :
    (MonoidalRightAction.actionLeft A (op n)).IsLeftAdjoint :=
  have := hasInternalHom_of_isModuleCategory (k := k) (C := A) (M := N)
  (oppositeAdjunction A n).isLeftAdjoint

end General

section OneObject

attribute [local instance] SingleObj.commMonoidalCategory OneObject.hasInternalHom

/-- In the one-object category of a commutative group, with the duality that has the evaluation
`g⁻¹`, the adjunction multiplies by `g⁻¹` and divides by the evaluation of the internal Hom. -/
theorem homEquiv_oneObject {G : Type} [CommGroup G] (g f : G) :
    letI := OneObject.leftRigid g
    (oppositeAdjunction (SingleObj G) (SingleObj.star G)).homEquiv (SingleObj.star G)
        (op (SingleObj.star G)) (Quiver.Hom.op (V := SingleObj G) f) =
      (internalHomEv (SingleObj G) (SingleObj.star G) (SingleObj.star G) : G)⁻¹ * (g⁻¹ * f) := by
  let _ := OneObject.leftRigid g
  refine (homEquiv_eq_iff (SingleObj G) (c := SingleObj.star G) (m := SingleObj.star G)
    (n := SingleObj.star G) f _).2 ?_
  let e : G := internalHomEv (SingleObj G) (SingleObj.star G) (SingleObj.star G)
  change e * (e⁻¹ * (g⁻¹ * f)) = (((1 * g⁻¹) * 1) * f : G)
  simp

end OneObject

end Published2.InternalHom.OppositeSanity
