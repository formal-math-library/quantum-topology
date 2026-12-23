/-
The Morita partner of the representations of the symmetric group on three letters: proof.
-/
import Canon.TensorCat.RepSymThreeMorita.Statements
import Canon.Lemmas.TensorCat.MoritaPair.RepVecG

/-!
# `Vec S₃` is Morita equivalent to `Rep S₃`: proof

The witness is `TensorCat.VecG ℂ 1` for `S₃`, with vector spaces under the fibre action as
module category (`TensorCat.exists_indecomposable_oppositeDual_fdRep`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

attribute [local instance high] ModuleCat.instLinear

/-- A fusion category with six classes of simple objects is Morita equivalent to the complex
representations of the symmetric group on three letters.

Route: the example of Etingof–Gelaki–Nikshych–Ostrik takes vector spaces as a module category over
the representations of a finite group through the forgetful functor and identifies the dual with the
graded vector spaces; here these steps are `TensorCat.isExactModuleCategory_fiber` and
`TensorCat.isTensorEquivalent_vecG_mop_moduleEnd_fdRep`. Indecomposability is
`TensorCat.GroupTheoretical.isIndecomposableModuleCategory_of_isFusion`, the dual being fusion; the
three are joined in `TensorCat.exists_indecomposable_oppositeDual_fdRep`, and the six simple classes
are `TensorCat.VecG.simpleClassEquiv`; that the representations form a fusion category is
`TensorCat.fdRep_isFusion`. Departure: none. -/
theorem exists_isMoritaEquivalent_fdRep_perm_three_proved :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D),
      IsFusion ℂ D ∧ IsFusionMoritaEquivalent ℂ (FDRep ℂ (Equiv.Perm (Fin 3))) D ∧
        Nat.card (SimpleClass D) = 6 := by
  have hS : IsFusion ℂ (FDRep ℂ (Equiv.Perm (Fin 3))) := fdRep_isFusion ℂ (Equiv.Perm (Fin 3))
  have key : ∀ (D : Type 1) [Category.{0} D] [P : Preadditive D] [Linear ℂ D]
      [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D],
      (∃ a : Abelian D, a.toPreadditive = P) →
      IsFusion ℂ D → IsFusionMoritaEquivalent ℂ (FDRep ℂ (Equiv.Perm (Fin 3))) D →
      Nat.card (SimpleClass D) = 6 →
      ∃ (D : Type 1) (_ : Category.{0} D) (_ : Abelian D) (_ : Linear ℂ D)
        (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D),
        IsFusion ℂ D ∧ IsFusionMoritaEquivalent ℂ (FDRep ℂ (Equiv.Perm (Fin 3))) D ∧
          Nat.card (SimpleClass D) = 6 := by
    intro D _ P _ _ _ _ ⟨a, ha⟩ h₁ h₂ h₃
    subst ha
    exact ⟨D, inferInstance, a, inferInstance, inferInstance, inferInstance, inferInstance,
      h₁, h₂, h₃⟩
  have hV : IsFusion ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) :=
    VecG.isFusion
  refine key (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ))
    (IsLocallyFinite.abelian (k := ℂ)) hV
    ⟨hS, hV, exists_indecomposable_oppositeDual_fdRep ℂ _⟩ ?_
  rw [← Nat.card_congr (VecG.simpleClassEquiv ℂ
    (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

end TensorCat
