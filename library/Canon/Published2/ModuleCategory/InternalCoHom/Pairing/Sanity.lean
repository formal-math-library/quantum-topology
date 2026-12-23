import Canon.Published2.ModuleCategory.InternalCoHom.Finite.Sanity
import Canon.Published2.ModuleCategory.InternalCoHom.Pairing
import Canon.TensorCat.BalancedCategory

/-!
# Tests for the internal co-Hom pairing
-/

namespace Published2.InternalCoHom.PairingTests

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat Opposite

section Right

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [LeftRigidCategory B] {M : Type u₂}
  [Category.{v₂} M] [MonoidalRightAction B M]

attribute [local instance] DualBimodule.leftAction dualLinear in
/-- The lineator `⟨X ⊙ᵣ ᘁb, Y⟩ ⟶ b ⊗ ⟨X, Y⟩` carries the coevaluation of `⟨X ⊙ᵣ ᘁb, Y⟩` to that of
`⟨X, Y⟩`, followed by the coevaluation of `b` and its left dual. -/
theorem coev_lineator (h : ∀ X Y : M, InternalCoHom B X Y) (X Y : M) (b : B) :
    (h (X ⊙ᵣ (ᘁb : B)) Y).coev ≫ (X ⊙ᵣ (ᘁb : B)) ⊴ᵣ
        Functor.OplaxLeftLinear.δₗ ((bifunctor h).flip.obj Y) b (op X) =
      (h X Y).coev ≫ X ⊴ᵣ ((λ_ _).inv ≫ η_ (ᘁb : B) b ▷ (h X Y).obj ≫ (α_ _ _ _).hom) ≫
        (αᵣ X (ᘁb : B) (b ⊗ (h X Y).obj)).hom := by
  refine (coev_map _ _ _ _).trans ?_
  rw [Category.id_comp, MonoidalRightAction.id_actionHomLeft, Category.comp_id, coev_tensorLeft]
  rfl

end Right

section Bimodule

universe w v u

variable (k : Type w) [Field k] (A : Type u) [Category.{v} A] [MonoidalCategory A]
  [LeftRigidCategory A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [LeftRigidCategory B] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

attribute [local instance] Linear.opLinear DualBimodule.rightAction

variable {A} in
/-- The balancing `⟨ᘁa ⊙ₗ X, Y⟩ ⟶ ⟨X, a ⊙ₗ Y⟩` carries the coevaluation of `⟨ᘁa ⊙ₗ X, Y⟩` to the
coevaluation of `a` and its left dual, followed by the coevaluation of `⟨X, a ⊙ₗ Y⟩`. -/
theorem coev_balancing (h : ∀ X Y : M, InternalCoHom B X Y)
    (hB : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M)) (X Y : M) (a : A) :
    (h ((ᘁa : A) ⊙ₗ X) Y).coev ≫
        ((ᘁa : A) ⊙ₗ X) ⊴ᵣ ((pairing k A h hB).balancing (op X) a Y).hom =
      ((λₗ Y).inv ≫ η_ (ᘁa : A) a ⊵ₗ Y ≫ (αₗ _ _ _).hom) ≫ (ᘁa : A) ⊴ₗ (h X (a ⊙ₗ Y)).coev ≫
        (BimoduleCategory.middleAssocIso (ᘁa : A) X _).inv := by
  refine (coev_map _ _ _ _).trans ?_
  rw [Category.id_comp, MonoidalRightAction.id_actionHomLeft, Category.comp_id, coev_actLeft]
  rfl

/-- The pairings for two choices of internal co-Homs are isomorphic as balanced functors. -/
theorem nonempty_iso (h h' : ∀ X Y : M, InternalCoHom B X Y)
    (hB : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M)) :
    Nonempty (pairing k A h hB ≅ pairing k A h' hB) := by
  refine ⟨BalancedFunctor.isoMk (NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y => uniqueIso (h X.unop Y) (h' X.unop Y)) fun {Y Y'} f => ?_) fun {X X'} f => ?_)
      fun X a Y => ?_⟩
  · exact (map_comp_map _ _ _ _ _ _ _).trans
      (Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm)
  · ext Y
    exact (map_comp_map _ _ _ _ _ _ _).trans
      (Eq.trans (by simp) (map_comp_map _ _ _ _ _ _ _).symm)
  · have e := map_comp_actLeftIso_hom (h ((ᘁa : A) ⊙ₗ X.unop) Y) (h' ((ᘁa : A) ⊙ₗ X.unop) Y)
      (h X.unop (a ⊙ₗ Y)) (h' X.unop (a ⊙ₗ Y)) (𝟙 _) (𝟙 Y) (𝟙 a) (𝟙 _) (by simp)
    rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
      MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft] at e
    exact e.symm

end Bimodule

section Finite

universe v u

attribute [local instance] Linear.opLinear DualBimodule.rightAction

/-- Example. For a finite tensor category as a bimodule category over itself, the pairing of `X` and
`Y` is `X' ⊗ Y` for a dual `X'` of `X`. -/
theorem nonempty_iso_tensor {k : Type v} [Field k] (C : FinTensorCat.{v, v, u} k)
    [LeftRigidCategory C.carrier] (X X' Y : C.carrier) [ExactPairing X X'] :
    Nonempty (((finitePairing (FinBimodCat.regular C)).functor.obj (op X)).obj Y ≅
      (X' ⊗ Y : C.carrier)) :=
  FiniteTests.nonempty_iso_tensor C X X' Y

end Finite

end Published2.InternalCoHom.PairingTests
