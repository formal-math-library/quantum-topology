import Canon.TangleGeneral.Continuous.Proofs.Deformations
import Canon.TangleGeneral.Continuous.Proofs.Model
import Canon.TangleGeneral.FramedFunctions.Proofs.Family

/-!
# Labelled tangles with labels in a class of framed functions

Let the labels of tangles be read as frames and labels of functions, so that a class of labels
matches a condition on critical data into which families deform by tracked deformations.  Then
the continuous families of labelled tangles with all labels in the class include by a weak
equivalence into all of them.

## Main definitions

* `TangleGeneral.FramedFunctions.IsGoodMember Good μ`: all labels of a member are in a class.
* `TangleGeneral.FramedFunctions.IsLabelPlane π W z`: labels admissible for a tangent space.

## Main results

* `TangleGeneral.FramedFunctions.exists_deformed_tangFamily`
* `TangleGeneral.FramedFunctions.isWeakEquivalence_goodMembers_ι`
-/

open Set Canon Canon.Bordism HigherBord HigherTangle CobordismGeneral
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {k n : ℕ} {X L : Type} [TopologicalSpace X] [TopologicalSpace L]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}

/-- A label is admissible for a tangent space without heights when its path begins at its normal
plane. -/
def IsLabelPlane (π : C(X, Plane k (n + 1)))
    (W : Submodule ℝ (Canon.Bordism.Ambient (k + (n + 1)))) (z : PathSpace π) : Prop :=
  IsPlanePath W z.1.2 ∧ ∀ w ∈ W, w.1 = 0

variable {Good : Set (Canon.Bordism.Ambient (k + (n + 1))) → Canon.Bordism.Ambient (k + (n + 1)) →
    PathSpace π → Prop}

/-- All labels of a member are in a class. -/
def IsGoodMember (Good : Set (Canon.Bordism.Ambient (k + (n + 1))) →
    Canon.Bordism.Ambient (k + (n + 1)) → PathSpace π → Prop) (μ : TangMember π K) : Prop :=
  ∀ p ∈ μ.base.union, ∀ z, μ.label p = some z → Good μ.base.union p z

variable {Q : CriticalData (n + 1) L → Prop}

/-- **Deforming labelled tangles into a class.** A family over a simplex with labels in the class
over the boundary extends to a family over the simplex times the interval which starts at it and
has its labels in the class at the end and over the boundary. -/
theorem exists_deformed_tangFamily
    (R : FramedReading k n L (PathSpace π) (IsLabelPlane π) Good Q)
    (hQ : HasTrackedDeformations k Q) {l : ℕ} {v : TopologicalSimplex l → TangMember π K}
    (hv : IsTangFamily v)
    (hbd : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → IsGoodMember Good (v s)) :
    ∃ W : TopologicalSimplex l × I → TangMember π K, IsTangFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      (∀ s, IsGoodMember Good (W (s, 1))) ∧
      ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → ∀ r, IsGoodMember Good (W (s, r)) := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  obtain ⟨B, w', hB, hB0, hw', hadm', hst, hst', hgood⟩ := exists_deformed_family
    (b := SimplexCategory.mk l) R hQ hv.isMemberFamily hv.fst_eq_zero hw
    (fun p ↦ ⟨(hwv p).2, fun u hu ↦ fst_eq_zero_of_mem_span_tangentConeAt (hv.fst_eq_zero _) hu⟩)
    fun p hp ↦ hbd _ hp _ p.2 _ (hwv p).1
  have hval : ∀ q, ∀ p ∈ (withLabel B w' q).base.union, ∀ z,
      (withLabel B w' q).label p = some z → ∀ h : (p, q) ∈ totalSet B, z = w' ⟨(p, q), h⟩ :=
    fun q p _ z hz h ↦ Option.some_injective _ (hz.symm.trans (dif_pos h))
  refine ⟨withLabel B w', isTangFamily_withLabel hB hB0 hw' fun p ↦ (hadm' p).1, fun s ↦ ?_,
    fun s p hp z hz ↦ ?_, fun s hs r p hp z hz ↦ ?_⟩
  · refine TangMember.ext (hst s) (funext fun p ↦ ?_)
    by_cases hp : p ∈ (B (s, 0)).union
    · have hp' : p ∈ (v s).base.union := hst s ▸ hp
      exact (dif_pos hp).trans ((congrArg some (hst' ⟨(p, (s, 0)), hp⟩ rfl hp')).trans
        (hwv ⟨(p, s), hp'⟩).1.symm)
    · exact (dif_neg hp).trans (hv.label_eq_none s p (hst s ▸ hp)).symm
  · rw [hval _ p hp z hz hp]
    exact hgood ⟨(p, (s, 1)), hp⟩ (Or.inl rfl)
  · rw [hval _ p hp z hz hp]
    exact hgood ⟨(p, (s, r)), hp⟩ (Or.inr hs)

/-- **The export**: continuous families of labelled tangles with all labels in the class include
by a weak equivalence. -/
theorem isWeakEquivalence_goodMembers_ι
    (R : FramedReading k n L (PathSpace π) (IsLabelPlane π) Good Q)
    (hQ : HasTrackedDeformations k Q) :
    Canon.IsWeakEquivalence
      (pointwiseSub (tangModel π K) fun μ : TangMember π K ↦ IsGoodMember Good μ).ι :=
  isWeakEquivalence_pointwiseSub_ι _ _ fun v hv ↦ by
    obtain ⟨W, hW, h0, h1, hbd⟩ := exists_deformed_tangFamily R hQ v.2 hv
    exact ⟨W, fun w ↦ hW.comp w, h0, h1, hbd⟩

end TangleGeneral.FramedFunctions
