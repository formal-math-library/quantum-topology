/-
Internal co-Homs in the opposite category.
-/
import Canon.Lemmas.TensorCat.ActionAdjunctionRight
import Canon.Published2.ModuleCategory.DualBimodule
import Canon.Published2.ModuleCategory.InternalCoHom.Functor

/-!
# Internal co-Homs in the opposite module category

Let a monoidal category `B` with left duals act on a category `M` from the right. The opposite
category of `M` is a left module category with the action `b ⊙ₗ op m = op (m ⊙ᵣ ᘁb)`.

## Main definition

* `Published2.InternalCoHom.oppositeAdjunction`: the functor `op m ↦ ⟨m, n⟩` is left adjoint to
  `b ↦ b ⊙ₗ op n`.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

private theorem homEquiv_symm_comp {X X' Y : M} (h : InternalCoHom B X Y)
    (h' : InternalCoHom B X' Y) (g : X' ⟶ X) {Z : B} (k : Y ⟶ X' ⊙ᵣ Z) :
    (h.homEquiv Z).symm (k ≫ g ⊵ᵣ Z) = map h h' g (𝟙 Y) ≫ (h'.homEquiv Z).symm k :=
  h.hom_ext (by simp [← action_exchange])

variable [LeftRigidCategory B]

private theorem homEquiv_mate {b b' : B} (f : b ⟶ b') {m n : M} (h : n ⊙ᵣ (ᘁb : B) ⟶ m) :
    (TensorCat.actionRightAdjunction M (ᘁb' : B) b').homEquiv n m (n ⊴ᵣ (ᘁf) ≫ h) =
      (TensorCat.actionRightAdjunction M (ᘁb : B) b).homEquiv n m h ≫ m ⊴ᵣ f := by
  have e := congrArg (fun t => n ⊴ᵣ t ≫ (αᵣ n (ᘁb : B) b').hom ≫ h ⊵ᵣ b')
    (coevaluation_comp_leftAdjointMate f)
  simp only [actionHomRight_comp, Category.assoc, actionHomRight_whiskerRight,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc, action_exchange] at e
  change ((ρᵣ n).inv ≫ n ⊴ᵣ η_ (ᘁb' : B) b' ≫ (αᵣ n (ᘁb' : B) b').hom) ≫
      (n ⊴ᵣ (ᘁf) ≫ h) ⊵ᵣ b' =
    (((ρᵣ n).inv ≫ n ⊴ᵣ η_ (ᘁb : B) b ≫ (αᵣ n (ᘁb : B) b).hom) ≫ h ⊵ᵣ b) ≫ m ⊴ᵣ f
  rw [comp_actionHomLeft, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, e]

attribute [local instance] DualBimodule.leftAction in
/-- The internal co-Hom of `M` in the opposite category, which has the left action
`b ⊙ₗ op m = op (m ⊙ᵣ ᘁb)` of `B`: for a choice of internal co-Homs and an object `n` of `M`, the
functor `op m ↦ ⟨m, n⟩` from the opposite category to `B` is left adjoint to the functor
`b ↦ b ⊙ₗ op n`, by the bijections
`Hom_B(⟨m, n⟩, b) ≃ Hom_M(n, m ⊙ᵣ b) ≃ Hom_M(n ⊙ᵣ ᘁb, m)`.

See more: standard notion (the dual of the adjunction of internal Homs, Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.21), and the adjunction between the actions of an object and of its dual)
Convention: the left dual `ᘁb` of `b` has the evaluation `b ⊗ ᘁb ⟶ 𝟙_ B`. -/
def oppositeAdjunction (h : ∀ X Y : M, InternalCoHom B X Y) (n : M) :
    (bifunctor h).flip.obj n ⊣ MonoidalLeftAction.actionRight B (op n) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun m b => ((h m.unop n).homEquiv b).trans
        (((TensorCat.actionRightAdjunction M (ᘁb : B) b).homEquiv n m.unop).symm.trans
          (opEquiv m _).symm)
      homEquiv_naturality_left_symm := fun {m _ b} f g =>
        (congrArg ((h m.unop n).homEquiv b).symm
          ((TensorCat.actionRightAdjunction M (ᘁb : B) b).homEquiv_naturality_right g.unop
            f.unop)).trans (homEquiv_symm_comp _ _ _ _)
      homEquiv_naturality_right := fun {m _ b} f g => Quiver.Hom.unop_inj
        ((congrArg ((TensorCat.actionRightAdjunction M (ᘁb : B) b).homEquiv n m.unop).symm
          ((h m.unop n).homEquiv_naturality f g)).trans ((Equiv.symm_apply_eq _).2
            ((homEquiv_mate g _).trans
              (congrArg (· ≫ m.unop ⊴ᵣ g) (Equiv.apply_symm_apply _ _))).symm)) }

end Published2.InternalCoHom
