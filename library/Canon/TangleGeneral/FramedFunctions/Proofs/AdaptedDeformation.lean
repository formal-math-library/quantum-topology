import Canon.CobordismGeneral.FramedFunctions.Proofs.Globalisation
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Core
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Deformation
import Canon.TangleGeneral.FramedFunctions.Proofs.Reading

/-!
# Deforming into adapted data by tracked moves

Let labels map linearly and with a right inverse to covectors.  A family in the first coordinates
inside an open set, with adapted data over the boundary, deforms by moves inside the set, keeping
adapted data over the boundary, to one with adapted data at all critical points.  No list of
covectors is selected: in one variable adapted data are those of framed functions.

## Main results

* `TangleGeneral.FramedFunctions.isOpenCondition_isAdaptedData`
* `TangleGeneral.FramedFunctions.exists_deformation_isAdaptedData_tracked`
* `TangleGeneral.FramedFunctions.hasTrackedDeformations_isAdaptedData`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Generic (atParam IsChartBound)
open CobordismGeneral CobordismGeneral.FramedFunctions
open scoped unitInterval

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type}
  [NormedAddCommGroup L] [NormedSpace ℝ L]

set_option maxSynthPendingDepth 3 in
/-- **Adapted data form an open condition.** -/
theorem isOpenCondition_isAdaptedData (κ : L →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    IsOpenCondition (IsAdaptedData κ) :=
  isOpenCondition_isAdaptedWith (W := fun _ _ ↦ True) <| by
    simp only [and_true]
    exact isOpen_setOf_isAdapted.preimage
      (f := fun z : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) ×
        ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) × L ↦
          (z.1, z.2.1, κ z.2.2))
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (κ.continuous.comp (continuous_snd.comp continuous_snd))))

/-- **Deforming into adapted data, tracked.** A family with adapted data over the boundary, in the
first `N` coordinates inside an open set, deforms, keeping adapted data over the boundary and
tracked by moves inside the set, to one with adapted data at all its critical points. -/
theorem exists_deformation_isAdaptedData_tracked
    {κ : L →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ} {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L}
    (hι : ∀ a, κ (ι a) = a) {U : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (hN : IsChartBound x.family N) (hU : IsOpen U)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U)
    (hx : ∀ s : Canon.TopologicalSimplex b.len, (∃ i, s i = 0) →
      HasCriticalPointsIn (IsAdaptedData κ) (atParam x s)) :
    ∃ (z : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (K : CobordismLow.Tower.Deformation x z), IsTracked K N U ∧
      K.KeepsOver (HasCriticalPointsIn (IsAdaptedData κ)) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn (IsAdaptedData κ) z := by
  obtain ⟨y, G, W, ξ, hG, hGt, hξ, hbd, hsep⟩ := exists_deformation_positioned
    κ.continuous x hN hU hxU (isOpenCondition_isAdaptedData κ)
    (fun _ hJ ↦ (isAdaptedData_ofJet_iff _).1 hJ) hx
  obtain ⟨Φ, hΦ⟩ := hGt
  obtain ⟨z, G', hG', hGt', hz⟩ := exists_deformation_adapted_of_coordinates
    (Euclidean.core (n + 1)) hι hξ hbd hsep hU hΦ.mem_last
  have hG₁ : ∀ s : Canon.TopologicalSimplex b.len, (∃ i, s i = 0) →
      HasCriticalPointsIn (IsAdaptedData κ) (atParam y s) :=
    fun s hs ↦ by rw [← G.member_one]; exact hG s hs 1
  obtain ⟨K, hKt, hK, -⟩ := exists_concatenation_tracked G G' ⟨Φ, hΦ⟩ hGt'
  exact ⟨z, K, hKt, hK _ _ hG (hG'.keepsOver hG₁), hz⟩

/-- **Tangles deform into adapted data.** -/
theorem hasTrackedDeformations_isAdaptedData
    {κ : L →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ} {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L}
    (hι : ∀ a, κ (ι a) = a) (e : ℕ) : HasTrackedDeformations e (IsAdaptedData κ) := by
  intro k b x U hN hU hxU hx
  obtain ⟨z, K, hKt, hK, hz⟩ := exists_deformation_isAdaptedData_tracked hι x hN hU hxU hx
  exact ⟨z, K, hK, hKt, hz⟩

end TangleGeneral.FramedFunctions
