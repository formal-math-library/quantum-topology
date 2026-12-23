/-
The theory of the centre as the extended Reshetikhin–Turaev theory.
-/
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CentreTheory
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.GenusSpaces

/-!
# The values of the theory of the centre

The centre has trivial anomaly for the root `D ^ 2` of its dimension, and a homomorphism with the
centre as the category of its circles gives the closed surfaces the state spaces of the centre.
So it is the extended Reshetikhin–Turaev theory of the centre as soon as its closed connected
three-manifolds have the invariants of the centre as values.

## Main results

* `BordismPresentation.Comparison.isExtendedTheory_center_of_closedValues`: the criterion.
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB
open BordismPresentation.Classification

universe v u

noncomputable section

namespace BordismPresentation.Comparison

variable {k : Type} [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {D : k}

/-- A homomorphism with the centre as the category of every circle is the extended
Reshetikhin–Turaev theory of the centre, given that the value of every connected closed
three-manifold is Turaev's invariant of the reversed manifold. -/
theorem isExtendedTheory_center_of_closedValues (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0)
    {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (hZ : ∀ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P →
      V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
        (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality))
    (hclosed : ∀ (η : 𝟙 (BordismBicat 1).monoidal.tensorUnit.unit ⟶
        𝟙 (BordismBicat 1).monoidal.tensorUnit.unit)
      (W : TwoBordism (cylinder (ClosedOrientedManifold.empty 1))
        (cylinder (ClosedOrientedManifold.empty 1))),
      TwoBordism.Class.mk W = η → ConnectedSpace W.carrier →
        ∀ z : k,
          ReshetikhinTuraev.IsInvariant k
              (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
                PivotalCategoryB.pivotalIso_naturality)
              (D ^ 2) W.carrier (-W.orientation) z →
            FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η z) :
    ReshetikhinTuraev.IsExtendedTheory (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality)
      (D ^ 2) Z := by
  obtain ⟨P, hP⟩ := exists_isCirclePseudomonoid
  have hP' := FurtherNotions.isCirclePseudomonoid_iff.2 hP
  exact ⟨hasTrivialAnomaly_center C hD hD₀, ⟨⟨P, hP'⟩, hZ⟩,
    genusSpaces_center C hD hD₀ hP (hZ P hP'), hclosed⟩

end BordismPresentation.Comparison

end
