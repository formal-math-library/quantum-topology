import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.StateSum.ManifoldInvariant.Proofs.InvariantValue
import Canon.StateSum.ManifoldInvariant.Proofs.TuraevVirelizier
import Canon.StateSum.ManifoldInvariant.Statements

/-!
# Proof of the theorem of Turaev and Virelizier

The theorem of the other part of the library on the state sum of a spherical fusion category
(`Canon.reshetikhinTuraev_center_eq_stateSum_proved`) is carried over to the definitions of this
library.

## Main results

* `StateSum.isInvariant_drinfeldCenter_iff_isManifoldInvariant_proved`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace StateSum

/-- **The theorem of Turaev and Virelizier.**  The only Reshetikhin–Turaev invariant of the
centre of a spherical fusion category is the only state sum invariant of that category.

Proves: `StateSum.isInvariant_drinfeldCenter_iff_isManifoldInvariant`.
Route: the source cites Müger for the modularity and the central charge of the centre, here
`Canon.exists_modular_center_centralCharge_one`, and Turaev and Virelizier for the equality of the
invariants, here `Canon.reshetikhinTuraev_center_eq_stateSum_proved`. Departure: their proof, by
state sums with links and excision, is replaced by one with Heegaard diagrams. A spherical fusion
category gives one number of every connected manifold, from any of its diagrams
(`Canon.fusionValue`, `Canon.CodeValue.Computes.unique`, by the Reidemeister–Singer theorem). On the
diagram of a triangulation it is `dim D` times the state sum
(`Canon.FusionCode.computes_stateSum`), and on a diagram drawn from surgery on a closed braid
(`Canon.SurgeryDiagram.exists_surgeryCodeDiagram`) it is `dim D` times the invariant of the centre
(`Canon.BraidSurgery.colouringSum_closeUp_eq_categoryValue`). The equality is read on the Euclidean
model of the manifold by `StateSum.exists_otherCenterValue_isManifoldInvariant_iff`; the centre is
carried over by `TensorCat.DrinfeldCenter.isInvariant_iff_other`, the value of a manifold with
several components by `ReshetikhinTuraev.isInvariant_iff_multiplicativeValue` and
`ReshetikhinTuraev.isInvariant_overEuclidean_iff`. -/
theorem isInvariant_drinfeldCenter_iff_isManifoldInvariant_proved (k : Type w) [Field k]
    [IsAlgClosed k] (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    [PivotalCategoryB D] [IsAdditiveSpherical k D] [TensorCat.IsSphericalFusion k D]
    (hdim : IsAdditiveSpherical.categoryDim k D ≠ 0)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    (∃ (_ : Preadditive (TensorCat.DrinfeldCenter D))
        (_ : Linear k (TensorCat.DrinfeldCenter D)), TensorCat.DrinfeldCenter.IsInherited k D) ∧
      ∀ [Preadditive (TensorCat.DrinfeldCenter D)] [Linear k (TensorCat.DrinfeldCenter D)],
        TensorCat.DrinfeldCenter.IsInherited k D →
        letI : PivotalCategoryB (TensorCat.DrinfeldCenter D) :=
          TensorCat.DrinfeldCenter.inducedPivotal D
        ∃ z : k,
          (∀ z' : k, ReshetikhinTuraev.IsInvariant k
              (TensorCat.pivotalTwist (TensorCat.DrinfeldCenter D) pivotalIso pivotalIso_naturality)
              (IsAdditiveSpherical.categoryDim k D) M o z' ↔ z' = z) ∧
          ∀ z' : k, IsManifoldInvariant k D M o z' ↔ z' = z := by
  classical
  refine ⟨⟨_, _, TensorCat.DrinfeldCenter.isInherited_other (C := D) k⟩, fun {P L} h => ?_⟩
  have hfus : TensorCat.IsFusion k D := ‹TensorCat.IsSphericalFusion k D›.toIsFusion
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := D)
  obtain ⟨hF, hfin, R, hpiv, hM, hmod, hsplit, hdim2, hall⟩ :=
    exists_otherCenterValue_isManifoldInvariant_iff k D hdim
  obtain ⟨x, hx, hiff⟩ := hall M o
  let _ := R
  refine ⟨x, fun z => (TensorCat.DrinfeldCenter.isInvariant_iff_other o h hpiv _ z).trans
    (ReshetikhinTuraev.isInvariant_iff_eq_of_otherValue hsplit o hx z), hiff⟩

end StateSum
