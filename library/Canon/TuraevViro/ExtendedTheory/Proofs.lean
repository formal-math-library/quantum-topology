/-
The Turaev–Viro theory of a spherical fusion category is the Reshetikhin–Turaev theory of its
Drinfeld centre: the proof.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.Reduction
import Canon.TuraevViro.ExtendedTheory.Statements

/-!
# Turaev–Viro and Reshetikhin–Turaev as extended theories: the proof

* `TuraevViro.extendedTheory_isEquivalentTo_reshetikhinTuraev_proved`
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat
open BordismPresentation.Classification

universe v u

namespace TuraevViro

/-- **The Turaev–Viro theory is the Reshetikhin–Turaev theory of the Drinfeld centre.**

Route: The centre is modular by Müger's theorem, here `Comparison.isModular_center`. That the two
theories have the same values on closed 3-manifolds, shown earlier by Balsam, is
`StateSum.isInvariant_drinfeldCenter_iff_isManifoldInvariant_proved`; by it a Turaev–Viro theory is
a theory of Reshetikhin and Turaev (`IsExtendedTheory.reshetikhinTuraev_center`). The source goes on
to match the spaces of the surfaces. Here the homomorphisms out of the bordism bicategory are
classified by the balanced category of the circle, after Bartlett, Douglas, Schommer-Pries and
Vicary: one with the centre as this category exists
(`Comparison.exists_isBalancedCategoryOfImage_center`) and is unique up to equivalence
(`Comparison.isEquivalentTo_of_isBalancedCategoryOfImage_center`). That the state sums are its
values, which rests on the construction of Kirillov and Balsam, is
`ShortProofs.TuraevViroExtended.isExtendedTheory_of_isCircleInput`. Every other Turaev–Viro theory
has the centre as this category too, `Supplements.TuraevViro.isBalancedCategoryOfImage_center`:
the
spaces of the sphere and of the torus are the same, so the functor from the centre to it, fully
faithful by Müger's theorem, is an equivalence. The Deligne product is
`DeligneUnit.nonempty_structure`. -/
theorem extendedTheory_isEquivalentTo_reshetikhinTuraev_proved {k : Type} [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    (D : k) (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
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
  refine extendedTheory_isEquivalentTo_reshetikhinTuraev_of_stateSums C D hD hD₀ fun V r Z hZ => ?_
  obtain ⟨P, hP⟩ := exists_isCirclePseudomonoid
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  exact ShortProofs.TuraevViroExtended.isExtendedTheory_of_isCircleInput hI Z hD₀ hZ

end TuraevViro
