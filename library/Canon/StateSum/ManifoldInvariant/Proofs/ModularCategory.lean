import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.StateSum.ManifoldInvariant.Proofs.InvariantValue
import Canon.StateSum.ManifoldInvariant.Proofs.Square
import Canon.StateSum.ManifoldInvariant.Statements

/-!
# Proof that the state sum of a modular category is a product of surgery invariants

The theorem of the other part of the library on the state sum of a modular category
(`Canon.stateSum_eq_mul_reshetikhinTuraev_proved`) is carried over to the definitions of this
library.

## Main results

* `StateSum.isManifoldInvariant_iff_eq_mul_isInvariant_neg_proved`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace StateSum

/-- **The state sum invariant of a modular category.**  It is the product of the
Reshetikhin–Turaev invariants of the two orientations, which are conjugate in the unitary case.

Proves: `StateSum.isManifoldInvariant_iff_eq_mul_isInvariant_neg`.
Route: the source gives no proof and cites Turaev's book, here
`Canon.stateSum_eq_mul_reshetikhinTuraev_proved`. Departure: Turaev goes through state sums on
shadows; Roberts' chain mail takes their place. It is a link with one circle for each edge of a
triangulation and one meridian for each triangle. Its surgery formula is a power of `D` times the
state sum (`Canon.ChainMail.reshetikhinTuraevFormula_word`), and it presents the same manifold as
the split union of presentations of the manifold, of its reverse and of unknots framed zero
(`Canon.ChainMail.exists_chainMail_presentation`), on which the formula multiplies. This is read for
the ribbon fusion category of the twist by `StateSum.exists_otherValues_isManifoldInvariant_iff`
and, in the unitary case, by `StateSum.exists_otherValues_isManifoldInvariant_iff_norm`; the surgery
values are carried over by `ReshetikhinTuraev.isInvariant_iff_multiplicativeValue` and
`ReshetikhinTuraev.isInvariant_overEuclidean_iff`, and the opposite orientation is the negative
one by `Manifold.Orientation.eq_neg_of_reverses_id`. -/
theorem isManifoldInvariant_iff_eq_mul_isInvariant_neg_proved :
    (∀ (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
      [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
      [RightRigidCategory C] [PivotalCategoryB C]
      (_ : TensorCat.IsModular k (TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality))
      (_ : ∀ X : C, Simple X → IsSimpleObject k X) (D : k)
      (_ : D ^ 2 = TensorCat.premodularDim k (TensorCat.pivotalTwist C
        pivotalIso pivotalIso_naturality))
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o o' : Manifold.Orientation (𝓡∂ 3) M)
      (_ : o.Reverses o' id),
      ∃ r r' : k,
        (∀ z : k, ReshetikhinTuraev.IsInvariant k (TensorCat.pivotalTwist C
          pivotalIso pivotalIso_naturality) D M o z ↔ z = r) ∧
        (∀ z : k,
          ReshetikhinTuraev.IsInvariant k (TensorCat.pivotalTwist C
            pivotalIso pivotalIso_naturality) D M o' z ↔ z = r') ∧
        ∀ z : k, IsManifoldInvariant k C M o z ↔ z = r * r') ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
      [PivotalCategoryB C] [TensorCat.IsFusion ℂ C] [TensorCat.DaggerCategory C]
      [TensorCat.IsUnitaryBraidedFusion C]
      (_ : TensorCat.IsModular ℂ (TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality))
      (_ : TensorCat.IsPositiveSpherical maxCyclotomicReal.toReal C) (D : ℂ)
      (_ : D ^ 2 = TensorCat.premodularDim ℂ (TensorCat.pivotalTwist C
        pivotalIso pivotalIso_naturality))
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o o' : Manifold.Orientation (𝓡∂ 3) M)
      (_ : o.Reverses o' id),
      ∃ r : ℂ,
        (∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.pivotalTwist C
          pivotalIso pivotalIso_naturality) D M o z ↔ z = r) ∧
        (∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.pivotalTwist C
          pivotalIso pivotalIso_naturality) D M o' z ↔
          z = starRingEnd ℂ r) ∧
        ∀ z : ℂ, IsManifoldInvariant ℂ C M o z ↔ z = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k _ C _ _ _ _ _ _ _ _ _ h hsplit D hD M _ _ _ _ _ _ _ _ o o' ho
    obtain rfl := Manifold.Orientation.eq_neg_of_reverses_id ho
    have hfus : TensorCat.IsFusion k C := h.1.1
    obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
    let _ := PivotalCategoryB.rigidCategory C
    have : Canon.IsFusionCategory k C := TensorCat.IsFusion.toOtherFusionCategory k C
    have : Finite (Canon.SimpleClass C) :=
      Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
    have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
    have : Canon.HasScalarEnd_o k (𝟙_ C) :=
      TensorCat.hasScalarEnd_other k TensorCat.IsFusion.unit_end
    have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
      TensorCat.hasScalarEnd_other k (hsplit s.rep inferInstance)
    let R := TensorCat.toOtherRibbonCategory _ h.1.2
    have hM := h.toOtherModular
    obtain ⟨x, x', hx, hx', hiff⟩ := exists_otherValues_isManifoldInvariant_iff o h hsplit hD
    refine ⟨x, x', fun z => ?_, fun z => ?_, hiff⟩
    · exact ReshetikhinTuraev.isInvariant_iff_eq_of_otherValue (C := C) hsplit o
        (.of_isValue hx) z
    · exact ReshetikhinTuraev.isInvariant_iff_eq_of_otherValue (C := C) hsplit (-o)
        (.of_isValue (by
          simpa only [Manifold.OverEuclidean.orientation, Manifold.ModelChange.orientation_neg,
            Manifold.Orientation.toOther_neg] using hx')) z
  · intro C _ _ _ _ _ _ _ _ _ _ _ _ h hpos D hD M _ _ _ _ _ _ _ _ o o' ho
    obtain rfl := Manifold.Orientation.eq_neg_of_reverses_id ho
    have hsplit : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X hX =>
      (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
    obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := ℂ) (C := C)
    let _ := PivotalCategoryB.rigidCategory C
    have : Canon.IsFusionCategory ℂ C := TensorCat.IsFusion.toOtherFusionCategory ℂ C
    have : Finite (Canon.SimpleClass C) :=
      Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
    have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
    have : Canon.HasScalarEnd_o ℂ (𝟙_ C) :=
      TensorCat.hasScalarEnd_other ℂ TensorCat.IsFusion.unit_end
    have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o ℂ s.rep := fun s =>
      TensorCat.hasScalarEnd_other ℂ (hsplit s.rep inferInstance)
    let R := TensorCat.toOtherRibbonCategory _ h.1.2
    have hM := h.toOtherModular
    obtain ⟨x, hx, hx', hiff⟩ := exists_otherValues_isManifoldInvariant_iff_norm o h hpos hD
    refine ⟨x, fun z => ?_, fun z => ?_, hiff⟩
    · exact ReshetikhinTuraev.isInvariant_iff_eq_of_otherValue (C := C) hsplit o
        (.of_isValue hx) z
    · exact ReshetikhinTuraev.isInvariant_iff_eq_of_otherValue (C := C) hsplit (-o)
        (.of_isValue (by
          simpa only [Manifold.OverEuclidean.orientation, Manifold.ModelChange.orientation_neg,
            Manifold.Orientation.toOther_neg] using hx')) z

end StateSum
