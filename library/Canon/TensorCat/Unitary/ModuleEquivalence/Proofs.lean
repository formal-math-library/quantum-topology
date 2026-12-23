import Canon.TensorCat.Unitary.ModuleEquivalence.Statements
import Canon.Lemmas.TensorCat.Unitarise.ActionModuleEquivalence

/-!
# Proof of the uniqueness of unitary module structures

A linear module equivalence is conjugate to a module dagger functor. The endomorphisms that
measure the failure of its lineators to be unitary form a positive cocycle of the action; its
logarithm is an additive cocycle, hence a coboundary by averaging over the acting fusion
category, and conjugating by the exponential of a primitive makes the equivalence unitary. The
files with these steps are `Canon/Lemmas/TensorCat/Unitarise/Action*.lean`.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- A linear equivalence of unitary module categories over a unitary fusion category is
isomorphic, by a module natural isomorphism, to a unitary one; so module equivalent unitary
module categories are unitarily module equivalent.

Route: Proposition prop:replacefunctor (a linear functor is isomorphic to a *-functor) is
`exists_isDaggerFunctor_conjFunctor`, carried to module functors by `conjFunctorLeftLinear`.
Proposition prop:naturaltrafopolar (square roots of positive morphisms) is
`exists_isIso_eq_comp_dagger_of_forall_simple` with the spectral calculus of
`Unitarise/EndCalculus`. Departure from Propositions prop:modfunctorstep1 and
prop:modfunctorstep2: instead of polar decomposing the lineators, using Proposition prop:trick
and citing the finiteness of the group of module auto-equivalences (the invertible objects of
the multifusion category of module endofunctors), the positive
cocycle of the lineators is shown to be a coboundary by taking its logarithm and averaging with
the weights of `Ocneanu.exists_averagingData` (`exists_positive_primitive_of_actionCocycle`,
over the sliding lemma `Ocneanu.AveragingData.actionAvg_slide`); conjugation by the square roots
of the primitive gives `exists_unitary_leftLinear_conjFunctor`.
-/
theorem exists_moduleIso_isUnitaryModuleEquivalence_proved {C : Type u₀} [Category.{v₀} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsCStarFusion C] {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [MonoidalLeftAction C M] [IsCStarModuleCategory C M] {N : Type u₂}
    [Category.{v₂} N] [Preadditive N] [Linear ℂ N] [DaggerCategory N] [MonoidalLeftAction C N]
    [IsCStarModuleCategory C N] :
    (∀ (F : M ⥤ N) [F.LeftLinear C] [F.Additive] [F.Linear ℂ] [F.IsEquivalence],
      ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (η : F ≅ G),
        IsUnitaryModuleEquivalence C G ∧ NatTrans.IsLeftModuleTransformation C η.hom) ∧
    ((∃ (F : M ⥤ N) (_ : F.LeftLinear C), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence) →
      ∃ (G : M ⥤ N) (_ : G.LeftLinear C), IsUnitaryModuleEquivalence C G) := by
  have main : ∀ (F : M ⥤ N) [F.LeftLinear C] [F.Additive] [F.Linear ℂ] [F.IsEquivalence],
      ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (η : F ≅ G),
        IsUnitaryModuleEquivalence C G ∧ NatTrans.IsLeftModuleTransformation C η.hom := by
    intro F _ _ _ _
    obtain ⟨G, hGl, i, hGe, hGa, hGlin, hGd, hμ, hnat⟩ :=
      exists_iso_unitary_leftLinear_of_isEquivalence (C := C) F
    refine ⟨G, hGl, i, ⟨hGa, hGlin, hGe, hGd, hμ⟩, fun c m => ?_⟩
    -- the lineators are inverse to one another
    calc Functor.OplaxLeftLinear.δₗ F c m ≫ c ⊴ₗ i.hom.app m
        = Functor.OplaxLeftLinear.δₗ F c m ≫ (c ⊴ₗ i.hom.app m ≫
            Functor.LaxLeftLinear.μₗ G c m) ≫ Functor.OplaxLeftLinear.δₗ G c m := by
          rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
      _ = i.hom.app (c ⊙ₗ m) ≫ Functor.OplaxLeftLinear.δₗ G c m := by
          rw [← hnat, Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  refine ⟨main, ?_⟩
  rintro ⟨F, hFl, hFa, hFlin, hFe⟩
  obtain ⟨G, hGl, -, hG, -⟩ := main F
  exact ⟨G, hGl, hG⟩

end TensorCat
