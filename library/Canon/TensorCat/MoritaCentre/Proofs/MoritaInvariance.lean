import Canon.TensorCat.MoritaCentre.Statements
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence

/-!
# Morita invariance of the Drinfeld centre: proof

Proof of `TensorCat.isBraidedEquivalent_drinfeldCenter_of_isTensorEquivalent_dual`: the centre of
`C` acts on a module category `M` by module endofunctors `Z ⊙ₗ -`, and for a semisimple `M` with
a nonzero object this is a braided equivalence with the centre of the dual category
(`TensorCat.DoubleCentralizer`); the centre is invariant under tensor equivalences.
-/

universe w v₁ v₂ u₁ u₂ u₃

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

set_option linter.unusedVariables false in
/-- A fusion category and its dual category with respect to an indecomposable module category
have braided equivalent Drinfeld centres.

Route: The published text quotes Müger's observation (Remark 3.18 of his second paper, through
bimodules over Morita equivalent categories), which is not used; it is replaced by
`TensorCat.DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop`: the functor
`Z ↦ Z ⊙ₗ -` from the centre of `C` to the centre of the dual category is fully faithful and
essentially surjective (`TensorCat.DoubleCentralizer.isEquivalence_centerFunctor`), since a
natural transformation that commutes with the module endofunctors `Hom(m, -) ⊙ₗ n` is the action
of a morphism of `C` when the unit `𝟙 ⟶ Hom(m, m)` of a nonzero object `m` splits
(`TensorCat.DoubleCentralizer.exists_eq_actionHomLeft`). The given equivalence is carried to the
centres by `TensorCat.DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent`. Of the
hypothesis on `M` only semisimplicity and a nonzero object are used, and not the
characteristic. -/
theorem isBraidedEquivalent_drinfeldCenter_of_isTensorEquivalent_dual_proved
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
    {M : Type u₃} [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M]
    (hM : IsIndecomposableModuleCategory C M)
    (hD : IsTensorEquivalent k D (oppositeDualCat k C M)) :
    ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C))
      (_ : Preadditive (DrinfeldCenter D)) (_ : Linear k (DrinfeldCenter D)),
      DrinfeldCenter.IsInherited k C ∧ DrinfeldCenter.IsInherited k D ∧
        IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) := by
  obtain ⟨m, hm⟩ := not_forall.1 hM.1
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C M
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k C M
  have hD' : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ := hD
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    DrinfeldCenter.isInherited k C, DrinfeldCenter.isInherited k D,
    (DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop k C M m hm).trans
      (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
        (DrinfeldCenter.isInherited k D) (DrinfeldCenter.isInherited k _) hD').symm⟩

end TensorCat
