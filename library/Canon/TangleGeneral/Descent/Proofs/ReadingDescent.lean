import Canon.TangleGeneral.Descent.Proofs.Comparison
import Canon.TangleGeneral.Descent.Proofs.ValueSections

/-!
# Theories are sections: descent along a cover

Reading is a map from the theories on the open sets of a space over the planes to the sections of
their values.  When both presheaves are excisive and reading is a weak equivalence on the members
of an open cover closed under intersection of a Lindelöf space, it is one on the whole space.

## Main definitions

* `TangleGeneral.Descent.readingPresheaf c π`: reading, as a map of presheaves.

## Main results

* `TangleGeneral.Descent.isWeakEquivalence_reading_of_homeomorph`: invariance.
* `TangleGeneral.Descent.isWeakEquivalence_reading_of_cover`: the descent.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat TopologicalSpace
open HigherTangle TangleGeneral.Labels TangleGeneral.Local

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : C(X, Planes r e n)}
  {π' : C(Y, Planes r e n)}

/-- Restriction of theories along a homeomorphism over the planes is an isomorphism. -/
theorem isIso_restrictTheories (φ : X ≃ₜ Y) (hφ : ∀ z, π' (φ z) = π z) :
    IsIso (restrictTheories c (φ : C(X, Y)) hφ) := by
  have hψ : ∀ z, π ((φ.symm : C(Y, X)) z) = π' z := fun z ↦
    (hφ (φ.symm z)).symm.trans (congrArg π' (φ.apply_symm_apply z))
  refine ⟨restrictTheories c (φ.symm : C(Y, X)) hψ, ?_, ?_⟩
  · refine (restrictTheories_comp π' c _ _ _ _).trans (Eq.trans ?_ (restrictTheories_id π' c))
    congr 1
    exact ContinuousMap.ext φ.apply_symm_apply
  · refine (restrictTheories_comp π c _ _ _ _).trans (Eq.trans ?_ (restrictTheories_id π c))
    congr 1
    exact ContinuousMap.ext φ.symm_apply_apply

/-- Restriction of sections along a homeomorphism over the planes is an isomorphism. -/
theorem isIso_restrictSections (φ : X ≃ₜ Y) (hφ : ∀ z, π' (φ z) = π z) :
    IsIso (restrictSections c (φ : C(X, Y)) hφ) := by
  have hψ : ∀ z, π ((φ.symm : C(Y, X)) z) = π' z := fun z ↦
    (hφ (φ.symm z)).symm.trans (congrArg π' (φ.apply_symm_apply z))
  exact ⟨restrictSections c (φ.symm : C(Y, X)) hψ,
    (restrictSections_comp c _ _ _ _).trans
      (restrictSections_id c _ _ (ContinuousMap.ext φ.apply_symm_apply)),
    (restrictSections_comp c _ _ _ _).trans
      (restrictSections_id c _ _ (ContinuousMap.ext φ.symm_apply_apply))⟩

/-- **Reading does not see homeomorphisms over the planes.** -/
theorem isWeakEquivalence_reading_of_homeomorph (φ : X ≃ₜ Y) (hφ : ∀ z, π' (φ z) = π z)
    (h : HigherCat.IsWeakEquivalence (reading c π')) :
    HigherCat.IsWeakEquivalence (reading c π) := by
  have := isIso_restrictTheories c φ hφ
  have := isIso_restrictSections c φ hφ
  refine
    (HigherCat.isWeakEquivalence_of_isIso (restrictTheories c (φ : C(X, Y)) hφ)).of_comp_left ?_
  rw [reading_restrictSections]
  exact h.comp (HigherCat.isWeakEquivalence_of_isIso _)

variable (π) in
/-- **Reading, as a map of presheaves** on the open sets of a space over the planes. -/
def readingPresheaf : theoriesPresheaf π c ⟶ valueSections c π where
  app U := reading c (π.restrict (U.unop : Set X))
  naturality _ _ _ := reading_restrictSections c _ _

/-- **Descent.** For a Lindelöf space, reading is a weak equivalence when both presheaves are
excisive and it is one on the members of an open cover closed under intersection. -/
theorem isWeakEquivalence_reading_of_cover [LindelofSpace X] {ι : Type*} [Nonempty ι]
    {W : ι → Opens X} (hT : IsExcisive (theoriesPresheaf π c))
    (hS : IsExcisive (valueSections c π)) (hcover : ∀ z, ∃ i, z ∈ W i)
    (hinter : ∀ i j, ∃ k, W i ⊓ W j = W k)
    (hW : ∀ i, HigherCat.IsWeakEquivalence (reading c (π.restrict (W i : Set X)))) :
    HigherCat.IsWeakEquivalence (reading c π) :=
  isWeakEquivalence_reading_of_homeomorph c (π' := π.restrict ((⊤ : Opens X) : Set X))
    (Homeomorph.Set.univ X).symm (fun _ ↦ rfl)
    (isWeakEquivalence_app_top_of_cover (readingPresheaf c π) hT hS hcover hinter hW)

end TangleGeneral.Descent
