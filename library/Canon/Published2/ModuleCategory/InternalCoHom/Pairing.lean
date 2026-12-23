/-
The internal co-Hom of a bimodule category as a balanced functor.
-/
import Canon.Lemmas.Links2.InternalCoHom.DualMap
import Canon.Lemmas.Links2.InternalCoHom.Exact
import Canon.Lemmas.Links2.ModuleCategory.Mates
import Canon.Published2.ModuleCategory.DualBimodule
import Canon.Published2.ModuleCategory.InternalCoHom.Finite
import Canon.TensorCat.BimoduleBalanced

/-!
# The internal co-Hom pairing

Let `M` be an `(A, B)`-bimodule category with internal co-Homs `⟨X, Y⟩` in `B`. They pair the dual
of `M` with `M`. The dual is the opposite category of `M` with the left action
`b ⊙ₗ op X = op (X ⊙ᵣ ᘁb)` of `B` and the right action `op X ⊙ᵣ a = op (ᘁa ⊙ₗ X)` of `A`.

* `Published2.InternalCoHom.dualLinear`: the functor `op X ↦ ⟨X, Y⟩` as a functor of left `B`-module
  categories.
* `Published2.InternalCoHom.pairing`: the `A`-balanced functor `(op X, Y) ↦ ⟨X, Y⟩`.
* `Published2.InternalCoHom.finitePairing`: the pairing of a finite bimodule category.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat

section Right

universe v₁ u₁ v₂ u₂

attribute [local instance] DualBimodule.leftAction in
/-- For a choice of internal co-Homs in `B` and an object `Y` of `M`, the functor `op X ↦ ⟨X, Y⟩`
from the opposite category of `M`, with the left action `b ⊙ₗ op X = op (X ⊙ᵣ ᘁb)`, to `B` is a
functor of left module categories over `B`: its structure isomorphisms are the canonical
isomorphisms `⟨X ⊙ᵣ ᘁb, Y⟩ ≅ b ⊗ ⟨X, Y⟩`.

See more: standard notion (the dual of the canonical isomorphisms of internal Homs: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.26))
Convention: the left dual `ᘁb` of `b` has the evaluation `b ⊗ ᘁb ⟶ 𝟙_ B`. -/
@[reducible]
def dualLinear {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [LeftRigidCategory B]
    {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction B M]
    (h : ∀ X Y : M, InternalCoHom B X Y) (Y : M) :
    Functor.LeftLinear ((bifunctor h).flip.obj Y) B :=
  leftLinearOfLineator _ (fun b X => tensorLeftIso (h X.unop Y) b (h (X.unop ⊙ᵣ (ᘁb : B)) Y))
    (fun {b b'} f X => by
      have e := map_comp_tensorLeftIso_hom (h X.unop Y) (h X.unop Y) (h (X.unop ⊙ᵣ (ᘁb : B)) Y)
        (h (X.unop ⊙ᵣ (ᘁb' : B)) Y) (𝟙 _) (𝟙 Y) f (ᘁf) (coevaluation_comp_leftAdjointMate f)
      rw [MonoidalRightAction.id_actionHom, map_id, tensorHom_id] at e
      exact e)
    (fun b {X X'} f => by
      have e := map_comp_tensorLeftIso_hom (h X.unop Y) (h X'.unop Y) (h (X.unop ⊙ᵣ (ᘁb : B)) Y)
        (h (X'.unop ⊙ᵣ (ᘁb : B)) Y) f.unop (𝟙 Y) (𝟙 b) (𝟙 _) (by simp)
      rw [MonoidalRightAction.actionHom_id, id_tensorHom] at e
      exact e)
    (fun b b' X => tensorLeftIso_associator (h X.unop Y) (h (X.unop ⊙ᵣ (ᘁb' : B)) Y)
      (h ((X.unop ⊙ᵣ (ᘁb' : B)) ⊙ᵣ (ᘁb : B)) Y) (h (X.unop ⊙ᵣ (ᘁ(b ⊗ b') : B)) Y)
      (leftDualTensorIso b b').inv ((areMates_leftDualTensorIso_inv b b').coevaluation.trans
        (by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id])))
    (fun X => tensorLeftIso_unitor (h X.unop Y) (h _ Y) (leftDualUnitIso B).inv
      (areMates_leftDualUnitIso_inv.coevaluation.trans
        (by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id])))

end Right

section Bimodule

universe w v u

attribute [local instance] Linear.opLinear DualBimodule.rightAction in
/-- The internal co-Hom of an `(A, B)`-bimodule category `M`, for a choice of internal co-Homs in
`B`, as an `A`-balanced functor `(op X, Y) ↦ ⟨X, Y⟩` from the product of the dual of `M` and `M` to
`B`. The category `A` acts on the dual from the right by `op X ⊙ᵣ a = op (ᘁa ⊙ₗ X)`, and the
balancing is the canonical isomorphism `⟨ᘁa ⊙ₗ X, Y⟩ ≅ ⟨X, a ⊙ₗ Y⟩`.

See more: standard textbooks
Convention: the left dual `ᘁa` of `a` has the evaluation `a ⊗ ᘁa ⟶ 𝟙_ A`. -/
def pairing (k : Type w) [Field k] (A : Type u) [Category.{v} A] [MonoidalCategory A]
    [LeftRigidCategory A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [LeftRigidCategory B] {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
    (h : ∀ X Y : M, InternalCoHom B X Y)
    (hB : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M)) :
    TensorCat.BalancedFunctor k A Mᵒᵖ M B where
  functor := bifunctor h
  isRightExactBilinear := isRightExactBilinear_bifunctor k h hB
  balancing X a Y := actLeftIso (h ((ᘁa : A) ⊙ₗ X.unop) Y) (h X.unop (a ⊙ₗ Y))
  balancing_naturality {X X' a a' Y Y'} f g p := by
    have e₁ : (f ⊙ᵣₘ g).unop = (ᘁg) ⊙ₗₘ f.unop := by rw [MonoidalLeftAction.actionHom_def]; rfl
    have e := map_comp_actLeftIso_hom (h ((ᘁa : A) ⊙ₗ X.unop) Y) (h ((ᘁa' : A) ⊙ₗ X'.unop) Y')
      (h X.unop (a ⊙ₗ Y)) (h X'.unop (a' ⊙ₗ Y')) f.unop p g (ᘁg)
      (coevaluation_comp_leftAdjointMate g)
    refine (congrArg (fun t => map _ _ t (𝟙 Y) ≫ _) e₁).trans
      ((map_comp_map_assoc (h ((ᘁa : A) ⊙ₗ X.unop) Y) (h ((ᘁa' : A) ⊙ₗ X'.unop) Y)
        (h ((ᘁa' : A) ⊙ₗ X'.unop) Y') (𝟙 _) ((ᘁg) ⊙ₗₘ f.unop) (𝟙 Y) p _).trans (Eq.trans ?_
          (congrArg (_ ≫ ·) (map_comp_map (h X.unop (a ⊙ₗ Y)) (h X'.unop (a ⊙ₗ Y))
            (h X'.unop (a' ⊙ₗ Y')) (𝟙 _) f.unop (𝟙 _) (g ⊙ₗₘ p))).symm))
    rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
    exact e
  pentagon X a a' Y :=
    actLeftIso_associator (h ((ᘁ(a ⊗ a') : A) ⊙ₗ X.unop) Y)
      (h ((ᘁa' : A) ⊙ₗ ((ᘁa : A) ⊙ₗ X.unop)) Y) (h ((ᘁa : A) ⊙ₗ X.unop) (a' ⊙ₗ Y))
      (h X.unop ((a ⊗ a') ⊙ₗ Y)) (h X.unop (a ⊙ₗ (a' ⊙ₗ Y))) (leftDualTensorIso a a').inv
      ((areMates_leftDualTensorIso_inv a a').coevaluation.trans
        (by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]))
  triangle X Y :=
    actLeftIso_unitor (h _ Y) (h X.unop (𝟙_ A ⊙ₗ Y)) (h X.unop Y) (leftDualUnitIso A).inv
      (areMates_leftDualUnitIso_inv.coevaluation.trans
        (by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]))

attribute [local instance] Linear.opLinear DualBimodule.rightAction in
/-- The internal co-Hom pairing of a finite bimodule category `M` between the finite tensor
categories `A` and `B`: the `A`-balanced functor `(op X, Y) ↦ ⟨X, Y⟩` from the product of the dual
of `M` and `M` to `B`, for the internal co-Homs that a finite bimodule category has.

See more: standard textbooks
Convention: the right action of `A` on the dual is given by a choice of left duals in `A`. The field `k` lies in the universe of the morphisms. -/
noncomputable def finitePairing {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}
    [LeftRigidCategory A.carrier] (M : FinBimodCat k A B) :
    TensorCat.BalancedFunctor k A.carrier M.carrierᵒᵖ M.carrier B.carrier :=
  letI : LeftRigidCategory B.carrier := B.rigid.some.toLeftRigidCategory
  pairing k A.carrier (ofFinite M) M.rightAction_bilinear

end Bimodule

end Published2.InternalCoHom
