/-
The classes computed in two positive structures of finite volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugator
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.MovedClass

/-!
# Independence of the structure

The data of one positive structure of finite volume are moved to data of any other with the same
class, so the invariant needs the independence of gauge and domain for one structure only.

## Main results

* `VolumeConjecture.Expansion.exists_data_chernSimonsClass_eq`
* `VolumeConjecture.Expansion.isChernSimonsInvariant_of_structure`
-/

noncomputable section

open MeasureTheory
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A gauge of one structure is a gauge of every structure with the same group. -/
theorem isGauge_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : CompleteStructure X} {S' : CompleteStructure Y} (h : S'.Γ = S.Γ)
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) : S'.IsGauge g := by
  unfold CompleteStructure.IsGauge at hg ⊢
  rw [h]
  exact hg

/-- The group of a structure has a measurable set that every orbit meets exactly once. -/
theorem exists_measurableSet_existsUnique {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧ ∀ p, ∃! γ : S.Γ, γ • p ∈ F := by
  obtain ⟨E, hEm, hE⟩ := S.isUniformizingGroup.exists_measurableSet_existsUnique
  refine ⟨toOther ⁻¹' E, toOther.continuous.measurable hEm, fun p => ?_⟩
  obtain ⟨δ, hδ, huniq⟩ := hE (toOther p)
  refine ⟨(otherGroupEquiv S.Γ).symm δ, ?_, fun γ hγ => ?_⟩
  · show toOther (((otherGroupEquiv S.Γ).symm δ).1 p) ∈ E
    rwa [← otherGroupEquiv_smul, MulEquiv.apply_symm_apply]
  · rw [← huniq (otherGroupEquiv S.Γ γ) (by beta_reduce; rw [otherGroupEquiv_smul]; exact hγ),
      MulEquiv.symm_apply_apply]

/-- The group of a structure has a fundamental domain. -/
theorem exists_isFundamentalDomain {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    ∃ F : Set UpperHalfSpace, IsFundamentalDomain S.Γ F := by
  obtain ⟨F, hF, huniq⟩ := exists_measurableSet_existsUnique S
  exact ⟨F, IsFundamentalDomain.mk' hF.nullMeasurableSet huniq⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **Every other positive structure of finite volume has data with the same class.** -/
theorem exists_data_chernSimonsClass_eq {S S' : CompleteStructure M} (hS : S.IsPositive o)
    (hS' : S'.IsPositive o) (hv : S.volume ≠ ⊤) (hv' : S'.volume ≠ ⊤)
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) {F : Set UpperHalfSpace}
    (hF : IsFundamentalDomain S.Γ F) :
    ∃ (g' : UpperHalfSpace → SL(2, ℂ)) (F' : Set UpperHalfSpace),
      S'.IsGauge g' ∧ IsFundamentalDomain S'.Γ F' ∧
        chernSimonsClass g' F' = chernSimonsClass g F := by
  obtain ⟨B, hB⟩ := exists_moebius_map_conj_eq hS hS' hv hv'
  refine ⟨fun p => B * g (moebius B⁻¹ p), moebius B '' F,
    isGauge_congr (S := S.moved (moebius B)) hB (isGauge_moved hg B), ?_,
    chernSimonsClass_moved hg.1 B hF.nullMeasurableSet⟩
  rw [hB]
  exact isFundamentalDomain_moved S (moebius B) hF

/-- **One positive structure of finite volume determines the invariant**: a number congruent to
the class of all gauges and fundamental domains of one structure is the invariant. -/
theorem isChernSimonsInvariant_of_structure {S : CompleteStructure M} (hS : S.IsPositive o)
    (hv : S.volume ≠ ⊤) {g₀ : UpperHalfSpace → SL(2, ℂ)} (hg₀ : S.IsGauge g₀) {c : ℝ}
    (hc : ∀ g F, S.IsGauge g → IsFundamentalDomain S.Γ F →
      (c : AddCircle (Real.pi ^ 2)) = chernSimonsClass g F) :
    IsChernSimonsInvariant o c := by
  obtain ⟨F₀, hF₀⟩ := exists_isFundamentalDomain S
  refine ⟨⟨S, g₀, F₀, hS, hv, hg₀, hF₀⟩, fun S' g' F' hS' hv' hg' hF' => ?_⟩
  obtain ⟨g, F, hg, hF, hgF⟩ := exists_data_chernSimonsClass_eq hS' hS hv' hv hg' hF'
  exact (hc g F hg hF).trans hgF

end VolumeConjecture.Expansion

end
