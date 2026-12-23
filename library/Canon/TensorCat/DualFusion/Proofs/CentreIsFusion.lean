/-
The Drinfeld centre of a fusion category is abelian and fusion: proof.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.TensorCat.DualFusion.Statements

/-!
# The centre of a fusion category

Proof of `TensorCat.DrinfeldCenter.isAbelian_and_isFusion`.
-/

universe w v₁ u₁

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Proof of `TensorCat.DrinfeldCenter.isAbelian_and_isFusion`.

Route: the inherited structures are unique, so it is enough to treat those of `C`; for them
`DrinfeldCenter.isFusion_of_isFusion_of_charZero` makes the centre fusion, hence abelian. -/
theorem DrinfeldCenter.isAbelian_and_isFusion_proved [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [P : Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          HasFiniteProducts (DrinfeldCenter C) ∧ HasKernels (DrinfeldCenter C) ∧
            HasCokernels (DrinfeldCenter C) ∧ IsNormalMonoCategory (DrinfeldCenter C) ∧
            IsNormalEpiCategory (DrinfeldCenter C) ∧
            (∃ a : Abelian (DrinfeldCenter C), a.toPreadditive = P) ∧
            IsFusion k (DrinfeldCenter C) := by
  refine ⟨⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
    DrinfeldCenter.isInherited k C⟩, ?_⟩
  intro P L h
  obtain rfl := h.preadditive_eq
  obtain rfl := h.linear_eq
  have hfus : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ := IsLocallyFinite.toAbelian k (DrinfeldCenter C)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsLocallyFinite.abelian (k := k), hfus⟩

end TensorCat
