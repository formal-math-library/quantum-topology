import Canon.TensorCat.FusionMorita
import Canon.Lemmas.TensorCat.FusionMorita
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.VecG.CarryNotSelfDual
import Canon.TensorCat.Morita.Sanity

/-!
# Tests for Morita equivalence of fusion categories

* On fusion categories the relation is categorical Morita equivalence of tensor categories,
  `TensorCat.IsMoritaEquivalent`, although that asks only for an exact module category; in
  particular the module category may be taken in any universes, and every linear endofunctor of
  a semisimple module category is right exact, so none is left out of the dual category.
* Examples: a fusion category with itself, twisted vector spaces and tensor equivalent fusion
  categories included; the representations of the symmetric group on three letters and the
  vector spaces graded by it, which are not tensor equivalent.
* Over an algebraically closed field the relation is symmetric and transitive, and it holds
  exactly when the second category is the bimodules over a separable algebra of the first.
* Non-examples: the Fibonacci category and vector spaces, plain or graded by the group of order
  two; categories that are not fusion, although they are tensor categories Morita equivalent to
  one another.
-/

namespace TensorCat.FusionMoritaSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open FSymbol FSymbol.Fibonacci

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- For fusion categories Morita equivalence through indecomposable semisimple module categories
is categorical Morita equivalence through exact module categories: exact ones are semisimple
over a fusion category, and indecomposable as the unit of the dual has scalar endomorphisms. -/
theorem isFusionMoritaEquivalent_iff_isMoritaEquivalent [IsFusion k C] [IsFusion k D] :
    IsFusionMoritaEquivalent k C D ↔ IsMoritaEquivalent k C D :=
  _root_.TensorCat.isFusionMoritaEquivalent_iff_isMoritaEquivalent

/-- The universes of the module category do not matter: an indecomposable semisimple one in any
universes, with dual `D` for the opposite composition, makes `C` and `D` Morita equivalent. -/
theorem isFusionMoritaEquivalent_of_moduleCategory [IsFusion k C] [IsFusion k D]
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M]
    (_hM : IsIndecomposableModuleCategory C M)
    (h : IsTensorEquivalent k D (oppositeDualCat k C M)) : IsFusionMoritaEquivalent k C D := by
  have := isExactModuleCategory_of_isSemisimple k C M
  exact isFusionMoritaEquivalent_iff_isMoritaEquivalent.2
    (IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance M h)

/-- On a semisimple module category every linear endofunctor is right exact, so the dual
category omits no linear module endofunctor. -/
theorem preservesFiniteColimits_endofunctor (M : Type u₃) [Category.{v₃} M] [Preadditive M]
    [Linear k M] [IsFiniteAbelian k M] [IsSemisimple M] (F : M ⥤ M) [F.Additive] [F.Linear k] :
    PreservesFiniteColimits F :=
  preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F

/-- Every fusion category is Morita equivalent to itself. -/
theorem isFusionMoritaEquivalent_self (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] :
    IsFusionMoritaEquivalent k C C :=
  isFusionMoritaEquivalent_iff_isMoritaEquivalent.2 (isMoritaEquivalent_self k C)

/-- Graded vector spaces of the group with three elements twisted by the carry cocycle are Morita
equivalent to themselves; they are tensor equivalent to no dual category of theirs with the
composition left as it is. -/
theorem isFusionMoritaEquivalent_carryCocycle_self :
    IsFusionMoritaEquivalent ℂ
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle))
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) :=
  have := VecG.isFusion (k := ℂ)
    (ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
  isFusionMoritaEquivalent_self ℂ _

/-- Over an algebraically closed field the relation is symmetric. -/
theorem isFusionMoritaEquivalent_symm [IsAlgClosed k] [IsFusion k C] [IsFusion k D]
    (h : IsFusionMoritaEquivalent k C D) : IsFusionMoritaEquivalent k D C :=
  isFusionMoritaEquivalent_iff_isMoritaEquivalent.2
    (isMoritaEquivalent_symm k (isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h))

/-- Over an algebraically closed field the relation is transitive. -/
theorem isFusionMoritaEquivalent_trans [IsAlgClosed k] [IsFusion k C] [IsFusion k D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E] (h₁ : IsFusionMoritaEquivalent k C D) (h₂ : IsFusionMoritaEquivalent k D E) :
    IsFusionMoritaEquivalent k C E :=
  isFusionMoritaEquivalent_iff_isMoritaEquivalent.2
    (isMoritaEquivalent_trans k (isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h₁)
      (isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h₂))

/-- The algebra form: `D` is Morita equivalent to `C` exactly when it is tensor equivalent to the
bimodules over a separable algebra of `C`. -/
theorem isFusionMoritaEquivalent_iff_exists_bimodCat [IsAlgClosed k] [IsFusion k C]
    [IsFusion k D] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    IsFusionMoritaEquivalent k C D ↔
      ∃ A : Mon C, IsSeparableAlgebra A.X ∧ IsTensorEquivalent k D (BimodCatB A) :=
  isFusionMoritaEquivalent_iff_isMoritaEquivalent.trans (isMoritaEquivalent_iff_exists_bimodCat k)

/-- Tensor equivalent fusion categories are Morita equivalent. -/
theorem isFusionMoritaEquivalent_of_isTensorEquivalent [IsFusion k C] [IsFusion k D]
    (h : IsTensorEquivalent k D C) : IsFusionMoritaEquivalent k C D :=
  isFusionMoritaEquivalent_iff_isMoritaEquivalent.2 h.isMoritaEquivalent

/-- Morita equivalence is weaker than tensor equivalence: the complex representations of the
symmetric group on three letters and the vector spaces graded by this group are related, and
are not tensor equivalent. -/
theorem isFusionMoritaEquivalent_not_isTensorEquivalent_fdRep_dihedralThree :
    IsFusionMoritaEquivalent ℂ (FDRep ℂ (DihedralGroup 3))
        (VecG ℂ (1 : mulCocycles₃ (DihedralGroup 3) ℂˣ)) ∧
      ¬ IsTensorEquivalent ℂ (VecG ℂ (1 : mulCocycles₃ (DihedralGroup 3) ℂˣ))
        (FDRep ℂ (DihedralGroup 3)) :=
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ (DihedralGroup 3) ℂˣ))
  have := fdRep_isFusion (G := DihedralGroup 3) (k := ℂ)
  ⟨isFusionMoritaEquivalent_iff_isMoritaEquivalent.2 (isMoritaEquivalent_fdRep_vecG ℂ _),
    isMoritaEquivalent_not_isTensorEquivalent_fdRep_dihedralThree.2.2⟩

/-- The Fibonacci category is not Morita equivalent to finite-dimensional vector spaces. -/
theorem not_isFusionMoritaEquivalent_fib_fgModuleCat :
    ¬ IsFusionMoritaEquivalent ℂ (Fib complexDatum) (FGModuleCat ℂ) := by
  have := Fib.isFusion complexDatum
  have := fgModuleCat_isFusion (k := ℂ)
  exact fun h => not_isMoritaEquivalent_fib_fgModuleCat
    (isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h)

/-- The Fibonacci category is not Morita equivalent to the vector spaces graded by the group of
order two, although both have two classes of simple objects. -/
theorem not_isFusionMoritaEquivalent_fib_vecG_cyclicTwo :
    ¬ IsFusionMoritaEquivalent ℂ (Fib complexDatum)
      (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) := by
  have := Fib.isFusion complexDatum
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
  exact fun h => not_isMoritaEquivalent_fib_vecG_cyclicTwo
    (isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h)

/-- The relation is between fusion categories only: the representations of the group of order
two over the field with two elements are not semisimple and are not related to the vector spaces
graded by that group, although the two are Morita equivalent as tensor categories. -/
theorem not_isFusionMoritaEquivalent_fdRep_vecG_cyclicTwo :
    IsMoritaEquivalent (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
        (VecG (ZMod 2) (1 : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      ¬ IsFusionMoritaEquivalent (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
        (VecG (ZMod 2) (1 : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) :=
  ⟨isMoritaEquivalent_fdRep_vecG_cyclicTwo_not_isFusion.1,
    fun h => isMoritaEquivalent_fdRep_vecG_cyclicTwo_not_isFusion.2 h.1⟩

end TensorCat.FusionMoritaSanity
