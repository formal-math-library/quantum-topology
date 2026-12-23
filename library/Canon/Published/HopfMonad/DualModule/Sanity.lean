/-
Tests for the duals of the modules of a Hopf monad.
-/
import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.Links.HopfMonad.CentralAntipode
import Canon.Lemmas.Links.HopfMonad.IdentityMonad
import Canon.Published.HopfMonad.DualModule

/-!
# Tests for the duals of modules

* The dual module is a dual of the module, with the evaluation and the coevaluation of the category.
* For the central Hopf monad it has the dual half-braiding.
* For the identity monad of the category of graded lines the dual of the line of degree one is the
  line of degree minus one.
-/

noncomputable section

namespace Published.HopfMonad.DualModuleSanity

universe v u

open CategoryTheory MonoidalCategory Monad HopfMonadSanity

attribute [local instance] Monad.Algebra.monoidalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal] [T.IsBimonad]

/-- Property. The dual module is a dual of the module, with the evaluation and the coevaluation of
the category. -/
theorem exists_exactPairing (S : T.LeftAntipode) (M : T.Algebra) :
    ∃ p : ExactPairing M (dualModule S M),
      p.evaluation'.f = ε_ M.A (M.Aᘁ : C) ∧ p.coevaluation'.f = η_ M.A (M.Aᘁ : C) := by
  refine ⟨
    { coevaluation' := { f := η_ M.A (M.Aᘁ : C), h := S.dualAction_coevaluation M }
      evaluation' :=
        { f := ε_ M.A (M.Aᘁ : C)
          h := ((Category.assoc _ _ _).trans (S.dualAction_evaluation M)).symm }
      coevaluation_evaluation' := ?_
      evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · refine Algebra.Hom.ext ?_
    change (𝟙 (M.Aᘁ : C) ⊗ₘ η_ M.A (M.Aᘁ : C)) ≫ (α_ _ _ _).inv ≫
      (ε_ M.A (M.Aᘁ : C) ⊗ₘ 𝟙 (M.Aᘁ : C)) = (ρ_ (M.Aᘁ : C)).hom ≫ (λ_ _).inv
    rw [id_tensorHom, tensorHom_id]
    exact ExactPairing.coevaluation_evaluation M.A (M.Aᘁ : C)
  · refine Algebra.Hom.ext ?_
    change (η_ M.A (M.Aᘁ : C) ⊗ₘ 𝟙 M.A) ≫ (α_ _ _ _).hom ≫
      (𝟙 M.A ⊗ₘ ε_ M.A (M.Aᘁ : C)) = (λ_ M.A).hom ≫ (ρ_ _).inv
    rw [id_tensorHom, tensorHom_id]
    exact ExactPairing.evaluation_coevaluation M.A (M.Aᘁ : C)

end General

section Central

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}
  (s : Z.Structure)

attribute [local instance] isHopfMonad_toMonad

/-- Property. The half-braiding of the dual of a module of the central Hopf monad is the dual of its
half-braiding. -/
theorem moduleHalfBraiding_dualModule (S : s.toMonad.LeftAntipode) (M : s.toMonad.Algebra) (Y : C) :
    ((moduleHalfBraiding s (dualModule S M)).β Y).hom =
      leftTranspose ((moduleHalfBraiding s M).β (ᘁY : C)).hom :=
  universalMap_dualAction s S M Y

end Central

section Lines

open RibbonBalancedSanity

attribute [local instance] isHopfMonad_identity

/-- Value. For graded lines and the identity monad the dual of the line of degree `1` is the line of
degree `-1`. -/
theorem dualModule_lines (S : (identity (Ln ℤ)).LeftAntipode) :
    (dualModule S (identityModule ⟨1⟩)).A = ⟨-1⟩ :=
  rfl

end Lines

end Published.HopfMonad.DualModuleSanity

end
