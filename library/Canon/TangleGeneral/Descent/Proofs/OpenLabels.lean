import Canon.TangleGeneral.Descent.Proofs.ConstantSimplices
import Canon.TangleGeneral.Descent.Proofs.LabelsDescent
import Canon.TangleGeneral.Descent.Proofs.ReadingInvariance
import Canon.TangleGeneral.Descent.Proofs.SectionsExcisive
import Canon.TangleGeneral.Labels.Proofs.LabelTheories.Opens
import Canon.TangleGeneral.Local.Proofs.Replacement

/-!
# Theories with labels in an open set of a vector space are sections

The convex open sets in an open subset of a vector space form a cover that is closed under
intersection.  So the theories on the tangles with labels in such a set are the sections of their
values.

## Main results

* `TangleGeneral.Descent.isWeakEquivalence_reading_of_isOpen`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat TopologicalSpace
open HigherTangle TangleGeneral.Labels TangleGeneral.Local

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {e n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  {Y : Set E} {C : NUpleSimplicialSpace.{0} (e + n)}

/-- **Theories with labels in an open set of a vector space are sections**: reading is a weak
equivalence for every target. -/
theorem isWeakEquivalence_reading_of_isOpen (hY : IsOpen Y) (π : C(Y, Planes 0 e n))
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C) (x : C.Obj) :
    HigherCat.IsWeakEquivalence (reading (baseMap C x) π) := by
  have hZ := isTarget_replacement hS hC
  have : Nonempty {U : Opens Y // Convex ℝ (Subtype.val '' (U : Set Y))} :=
    ⟨⟨⊥, by simp [convex_empty]⟩⟩
  refine isWeakEquivalence_reading_of_cover _
    (W := fun U : {U : Opens Y // Convex ℝ (Subtype.val '' (U : Set Y))} ↦ U.1)
    (isExcisive_theoriesPresheaf x π hC (isExcisive_labelTheories_opens π hC hS x))
    (isExcisive_valueSections_of_isTarget _ _ hZ) (fun z ↦ ?_) (fun U V ↦ ?_) fun U ↦ ?_
  · obtain ⟨R, hR, hRY⟩ := Metric.isOpen_iff.1 hY z.1 z.2
    refine ⟨⟨⟨Subtype.val ⁻¹' Metric.ball z.1 R, Metric.isOpen_ball.preimage
      continuous_subtype_val⟩, ?_⟩, Metric.mem_ball_self hR⟩
    simpa [Subtype.image_preimage_val, Set.inter_eq_left.2 hRY, Set.inter_eq_right.2 hRY]
      using convex_ball z.1 R
  · exact ⟨⟨U.1 ⊓ V.1, by simpa [Set.image_inter Subtype.val_injective] using U.2.inter V.2⟩,
      rfl⟩
  · rcases (U.1 : Set Y).eq_empty_or_nonempty with h | h
    · have : IsEmpty ((U.1 : Set Y) : Type) := Set.isEmpty_coe_sort.2 h
      exact isWeakEquivalence_reading_of_isEmpty _ _
    · have : ContractibleSpace (Subtype.val '' (U.1 : Set Y) : Set E) :=
        U.2.contractibleSpace (h.image _)
      have : ContractibleSpace ((U.1 : Set Y) : Type) :=
        ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).toHomotopyEquiv).contractibleSpace
      have := fibration_proj 0 (baseMap C x) hZ
      exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
        (isWeakEquivalence_reading_of_contractible _ hZ.fibrant _ fun _ ↦
          isWeakEquivalence_reading_point _ _ hZ)

end TangleGeneral.Descent
