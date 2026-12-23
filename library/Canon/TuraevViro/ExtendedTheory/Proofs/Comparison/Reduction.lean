/-
The comparison of the two extended theories from the state sums of the theory of the centre.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Assembly
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.ClosedClause

/-!
# The comparison from the state sums

The theory of the centre is the one homomorphism to be computed: if it has the Turaev–Viro
values, then it has the Reshetikhin–Turaev values too, so both theories exist and agree up to
equivalence.

## Main results

* `TuraevViro.extendedTheory_isEquivalentTo_reshetikhinTuraev_of_stateSums`: the reduction.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat
open BordismPresentation BordismPresentation.Classification

universe v u

namespace TuraevViro

/-- The comparison of the two extended theories, given the Turaev–Viro values of every
homomorphism with the centre as the category of every circle. -/
theorem extendedTheory_isEquivalentTo_reshetikhinTuraev_of_stateSums {k : Type} [Field k]
    [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (D : k) (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0)
    (hTV : ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k)
      (r : {r : TensorCat.SimpleClass C → k //
        (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
        (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧
          r (TensorCat.SimpleClass.unit k C) = 1})
      (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat),
      (∀ P : BalancedPseudomonoid (BordismBicat 1),
        (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
          V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
            (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
              PivotalCategoryB.pivotalIso_naturality)) →
        IsExtendedTheory Z C r ⟨D, hD⟩) :
    TensorCat.IsModular k
        (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality) ∧
      Nonempty (FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k) ∧
      ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k)
        (r : {r : TensorCat.SimpleClass C → k //
        (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
          (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧
            r (TensorCat.SimpleClass.unit k C) = 1}),
        (∃ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P) ∧
        (∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
          IsExtendedTheory Z C r ⟨D, hD⟩) ∧
        (∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
          ReshetikhinTuraev.IsExtendedTheory (DrinfeldCenter C)
            (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
              PivotalCategoryB.pivotalIso_naturality)
            (D ^ 2) Z) ∧
        ∀ Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
          IsExtendedTheory Z C r ⟨D, hD⟩ →
          ReshetikhinTuraev.IsExtendedTheory (DrinfeldCenter C)
              (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
                PivotalCategoryB.pivotalIso_naturality)
              (D ^ 2) Z' →
            Z.IsEquivalentTo Z' :=
  extendedTheory_isEquivalentTo_reshetikhinTuraev_of C D hD hD₀ fun V r Z hZ =>
    ⟨hTV V r Z hZ, (hTV V r Z hZ).reshetikhinTuraev_center hD₀ fun P hP =>
      hZ P (FurtherNotions.isCirclePseudomonoid_iff.1 hP)⟩

end TuraevViro
