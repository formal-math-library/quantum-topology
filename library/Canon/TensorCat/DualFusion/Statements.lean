/-
The centre and the dual categories of a fusion category, and Morita equivalence: statements.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.DoubleDualFunctor.Monoidal
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DualTensorCategory
import Canon.TensorCat.Functor
import Canon.TensorCat.FusionMorita
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Duality for fusion categories

Over an algebraically closed field of characteristic zero:

* `TensorCat.DrinfeldCenter.isAbelian_and_isFusion`: the Drinfeld centre of a fusion category is
  abelian and is a fusion category.
* `TensorCat.isFusion_dualTensorCat`: the dual category with respect to an indecomposable
  finite semisimple module category is a fusion category.
* `TensorCat.doubleDualFunctor_isEquivalence`: the canonical functor to the double dual is a
  tensor equivalence.
* `TensorCat.isFusionMoritaEquivalent_equivalence`: Morita equivalence of fusion categories is
  reflexive, symmetric and transitive.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- **The centre of a fusion category is fusion.** The additive and `k`-linear structures that
the Drinfeld centre inherits from a fusion category exist, and with them the centre has finite
products, kernels and cokernels, each monomorphism is a kernel and each epimorphism a cokernel,
so it is abelian, and it is a fusion category over `k`.

Catalogue: qt-thm-w-ref-add-centreisfusion -/
theorem DrinfeldCenter.isAbelian_and_isFusion [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [P : Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          HasFiniteProducts (DrinfeldCenter C) ∧ HasKernels (DrinfeldCenter C) ∧
            HasCokernels (DrinfeldCenter C) ∧ IsNormalMonoCategory (DrinfeldCenter C) ∧
            IsNormalEpiCategory (DrinfeldCenter C) ∧
            (∃ a : Abelian (DrinfeldCenter C), a.toPreadditive = P) ∧
            IsFusion k (DrinfeldCenter C) :=
  sorry

/-- **The dual category is fusion.** Let `M` be a nonzero indecomposable finite semisimple
module category over a fusion category `C`. Every `k`-linear endofunctor of `M` is right exact,
so the objects of `C*_M` are all the `k`-linear module endofunctors; this category, with
composition as tensor product, is a fusion category over `k` (abelian, semisimple, rigid, with
finitely many simple objects and finite-dimensional morphism spaces) and its unit is simple.

Catalogue: qt-thm-w-ref-add-dualisfusion -/
theorem isFusion_dualTensorCat [IsFusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M]
    [IsSemisimple M] (hM : IsIndecomposableModuleCategory C M) :
    (∀ (F : M ⥤ M) [F.Additive] [F.Linear k], PreservesFiniteColimits F) ∧
      IsFusion k (dualTensorCat k C M) ∧ Simple (𝟙_ (dualTensorCat k C M)) :=
  sorry

/-- **The double dual is the category itself.** For a nonzero indecomposable finite semisimple
module category `M` over a fusion category `C`, the canonical functor `X ↦ X ⊙ₗ -` from `C` to
the double dual `(C*_M)*_M`, with its monoidal structure given by the constraints of the action,
is a `k`-linear tensor equivalence. Every `k`-linear endofunctor of `M` is right exact, so both
duals consist of all `k`-linear module endofunctors.

Catalogue: qt-thm-w-ref-add-doubledual -/
theorem doubleDualFunctor_isEquivalence [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [IsFiniteAbelian k M] [IsSemisimple M] (hM : IsIndecomposableModuleCategory C M) :
    (∀ (F : M ⥤ M) [F.Additive] [F.Linear k], PreservesFiniteColimits F) ∧
      IsTensorFunctor k (doubleDualFunctor k C M) ∧
      (doubleDualFunctor k C M).IsEquivalence :=
  sorry

/-- **Morita equivalence is an equivalence relation.** For fusion categories `C`, `D` and `E`
over an algebraically closed field of characteristic zero, each category with universes of its
own for objects and for morphisms: `C` is Morita equivalent to itself, the relation is
symmetric, and it is transitive.

Convention: the field lives in the universe of the morphisms of `C` (Lean checks at most six universes); this loses nothing, as a field over which `C` is fusion embeds in `End (𝟙_ C)`.

Catalogue: qt-thm-w-ref-add-moritaequivalencerelation -/
theorem isFusionMoritaEquivalent_equivalence {k : Type v₁} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E] :
    IsFusionMoritaEquivalent k C C ∧
      (IsFusionMoritaEquivalent k C D → IsFusionMoritaEquivalent k D C) ∧
      (IsFusionMoritaEquivalent k C D → IsFusionMoritaEquivalent k D E →
        IsFusionMoritaEquivalent k C E) :=
  sorry

end TensorCat
