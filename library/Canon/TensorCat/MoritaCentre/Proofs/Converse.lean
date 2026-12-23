import Canon.TensorCat.MoritaCentre.Statements
import Canon.Lemmas.TensorCat.MoritaCentre.Bridge
import Canon.Lemmas.TensorCat.MoritaCentre.Converse
import Canon.Lemmas.TensorCat.MoritaCentre.InverseEquivalence

/-!
# Fusion categories with the same centre are Morita equivalent: proof

Proof of `TensorCat.exists_dual_of_isBraidedEquivalent_drinfeldCenter`: the inverse equivalence
`P : Z(D) ⥤ Z(C)` makes `D` the dual of `C` on a block of the functors `D ⥤ C` over the centre
(`TensorCat.MoritaCentre.isMoritaEquivalent_of_essSurj`).
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Fusion categories with braided equivalent Drinfeld centres are dual to each other with
respect to an indecomposable module category.

Route: The published proof (ENO, Theorem 3.1) moves the commutative algebra `I(1)` of the centre of
`D`, whose modules are `D` (Lemma 3.2), to the centre of `C` and takes an indecomposable summand of
it as an algebra of `C`. The functor from `D` to the bimodules over it is surjective, and an
equivalence since the Frobenius-Perron dimensions agree. Two results that this proof cites are used
here: the dual category has the same centre as `C` (Müger,
`TensorCat.DoubleCentralizer.isEquivalence_centerFunctor`), and the forgetful functor from the
centre is surjective (Etingof and Ostrik, `TensorCat.MoritaCentre.exists_retract_forget`). Neither
commutative algebras, with Lemma 3.2, nor dimensions are used. They are replaced by the category
`TensorCat.ModFunctor` of functors `D ⥤ C` that commute with the action of the centre through the
inverse `P` of the equivalence. With an induction section of the forgetful functor of `D` it is a
finite semisimple module category over `C` (`TensorCat.ModFunctor.retractGenerator`); an idempotent
of its identity module functor cuts out a block with scalar endomorphisms of the identity
(`TensorCat.RetractGenerator.exists_block`), stable under precomposition with `d ⊗ -`. The resulting
monoidal functor from `D` to the dual category of the block is faithful, full as morphisms out of
the identity absorb loops (`TensorCat.ModFunctor.exists_absorb`), and essentially surjective as
every module endofunctor is a retract of the action of an object of the centre of `C`
(`TensorCat.MoritaCentre.exists_retract_centerObj`). -/
theorem exists_dual_of_isBraidedEquivalent_drinfeldCenter_proved
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D] :
    ((∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∃ (_ : Preadditive (DrinfeldCenter D)) (_ : Linear k (DrinfeldCenter D)),
        DrinfeldCenter.IsInherited k D) ∧
    ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)]
      [Preadditive (DrinfeldCenter D)] [Linear k (DrinfeldCenter D)],
      DrinfeldCenter.IsInherited k C → DrinfeldCenter.IsInherited k D →
      IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) →
      ∃ (M : Type max u₁ v₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
        (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
        IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
          IsTensorEquivalent k D (oppositeDualCat k C M) := by
  refine ⟨⟨⟨_, _, DrinfeldCenter.isInherited k C⟩, ⟨_, _, DrinfeldCenter.isInherited k D⟩⟩, ?_⟩
  intro _ _ _ _ hC hD h
  obtain rfl := hC.preadditive_eq
  obtain rfl := hD.preadditive_eq
  obtain rfl := hC.linear_eq
  obtain rfl := hD.linear_eq
  obtain ⟨P, _, hadd, hlin, hess⟩ := MoritaCentre.exists_inverse_braided h
  exact MoritaCentre.exists_indecomposable_of_isMoritaEquivalent
    (MoritaCentre.isMoritaEquivalent_of_essSurj P)

end TensorCat
