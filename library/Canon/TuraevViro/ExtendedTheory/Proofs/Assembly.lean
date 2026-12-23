/-
Turaev–Viro and Reshetikhin–Turaev as extended theories: the assembly.
-/
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells
import Canon.ReshetikhinTuraev.ExtendedTheory
import Canon.TuraevViro.ExtendedTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CentreExistence
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CircleCategory

/-!
# The comparison from its three parts

The centre is modular, linear categories have a Deligne product, and the homomorphism with the
centre as the category of every circle exists and is unique up to equivalence
(`BordismPresentation.Comparison`).  The centre as the category of the circle is among the values
of the Reshetikhin–Turaev theory, and the circle of every Turaev–Viro theory has it, once that of one
has.  So the comparison follows from two facts about that homomorphism: it has the Turaev–Viro values
and it has the Reshetikhin–Turaev values.

## Main results

* `TuraevViro.extendedTheory_isEquivalentTo_reshetikhinTuraev_of`: the assembly.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat
open BordismPresentation BordismPresentation.Classification

universe v u

namespace TuraevViro

/-- The comparison of the two extended theories, from the values of the theory of the centre. -/
theorem extendedTheory_isEquivalentTo_reshetikhinTuraev_of {k : Type} [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    (D : k) (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0)
    (hTV : ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k)
      (r : {r : TensorCat.SimpleClass C → k //
        (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
        (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
      (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat),
      (∀ P : BalancedPseudomonoid (BordismBicat 1),
        (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
          V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
            (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
              PivotalCategoryB.pivotalIso_naturality)) →
        IsExtendedTheory Z C r ⟨D, hD⟩ ∧
          ReshetikhinTuraev.IsExtendedTheory (DrinfeldCenter C)
            (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
              PivotalCategoryB.pivotalIso_naturality) (D ^ 2) Z) :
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
            Z.IsEquivalentTo Z' := by
  refine ⟨Comparison.isModular_center C hD hD₀, DeligneUnit.nonempty_structure k, fun V r => ?_⟩
  obtain ⟨Z₀, hZ₀⟩ := Comparison.exists_isBalancedCategoryOfImage_center C r V hD hD₀
  obtain ⟨hT, hR⟩ := hTV V r Z₀ hZ₀
  refine ⟨exists_isCirclePseudomonoid.imp fun _ => FurtherNotions.isCirclePseudomonoid_iff.2,
    ⟨Z₀, hT⟩, ⟨Z₀, hR⟩, fun Z Z' hZ hZ' => ?_⟩
  obtain ⟨P, hP⟩ := hZ.1.1
  have hP' := FurtherNotions.isCirclePseudomonoid_iff.1 hP
  exact Comparison.isEquivalentTo_of_isBalancedCategoryOfImage_center C V hD hD₀ hP'
    (Supplements.TuraevViro.isBalancedCategoryOfImage_center hD₀ hZ hT hP (hZ₀ P hP'))
    (hZ'.2.1.2 P hP)

end TuraevViro
