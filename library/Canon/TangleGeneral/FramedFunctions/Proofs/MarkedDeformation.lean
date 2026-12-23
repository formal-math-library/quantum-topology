import Canon.TangleGeneral.FramedFunctions.Proofs.AdaptedDeformation
import Canon.TangleGeneral.FramedFunctions.Proofs.MarkDictionary
import Canon.TangleGeneral.Smoothing.Proofs.FramedModels

/-!
# Curves with framed heights are local in marked curves

In one dimension a label is a number, the value of a mark on the vector of the frame, and the
framed heights are the adapted data.  The tracked deformations into adapted data and the reading
of marks deform continuous families of marked curves into families of curves with framed heights,
so the curves with framed heights are local in all marked curves.

## Main definitions

* `TangleGeneral.FramedFunctions.lineCovector`: the covector with a given value at one.

## Main results

* `TangleGeneral.FramedFunctions.hasTrackedDeformations_lineCovector`
* `TangleGeneral.FramedFunctions.exists_deformed_markedFamily`
* `TangleGeneral.FramedFunctions.isLocal_framedCurves_ι`
-/

open Set Canon Canon.Bordism HigherBord HigherTangle
open CobordismGeneral.FramedFunctions (IsAdaptedData)
open TangleGeneral.Continuous (TangMember IsTangFamily IsMarkedAt framedCondition)
open TangleGeneral.Generation (markPlane framedCurves)
open scoped unitInterval Matrix

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {k : ℕ}

/-- The covector of one variable with a given value at one. -/
def lineCovector : ℝ →L[ℝ] (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj 0)

/-- Its value at one. -/
theorem lineCovector_one (a : ℝ) : lineCovector a 1 = a := by
  simp [lineCovector]

/-- Families with adapted data over the boundary deform, tracked in the first coordinates and in
any open set round them, to families with adapted data. -/
theorem hasTrackedDeformations_lineCovector (k : ℕ) :
    HasTrackedDeformations k (IsAdaptedData (n := 0) lineCovector) :=
  hasTrackedDeformations_isAdaptedData (ι := ContinuousLinearMap.apply ℝ ℝ (1 : Fin 1 → ℝ))
    (κ := lineCovector) (fun A ↦ ContinuousLinearMap.ext fun u ↦ by
      have hu : u = u 0 • (1 : Fin 1 → ℝ) := funext fun i ↦ by simp [Fin.fin_one_eq_zero i]
      conv_rhs => rw [hu, map_smul]
      simp [lineCovector, mul_comm]) k

/-- The reading of marks of framed height as adapted data. -/
def framedMarkReading (k : ℕ) :
    FramedReading k 0 ℝ (Labels.PathSpace (markPlane k)) (IsLabelPlane (markPlane k))
      (fun U p z ↦ (framedCondition k).Good U p z.1.1.2) (IsAdaptedData lineCovector) :=
  markReading (π := Labels.baseMap 0 k 1) (fun _ ↦ Submodule.range_starProjection _)
    fun _ hμ h0 hp hv hspan ↦
      hasDataAt_isAdaptedData_iff hμ h0 hp hv hspan (lineCovector_one _)

/-- **Deforming marked curves into framed heights.** A continuous family with framed height over
the boundary extends to one over the simplex times the interval which starts at it and has framed
height at the end and over the boundary. -/
theorem exists_deformed_markedFamily {K : Fin (k + 1) → ℕ} {l : ℕ}
    {v : TopologicalSimplex l → TangMember (markPlane k) K} (hv : IsTangFamily v)
    (hbd : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → IsMarkedAt (framedCondition k) (v s)) :
    ∃ W : TopologicalSimplex l × I → TangMember (markPlane k) K, IsTangFamily W ∧
      (∀ s, W (s, 0) = v s) ∧ (∀ s, IsMarkedAt (framedCondition k) (W (s, 1))) ∧
      ∀ s : TopologicalSimplex l, (∃ i, s i = 0) →
        ∀ r, IsMarkedAt (framedCondition k) (W (s, r)) := by
  obtain ⟨W, hW, h₀, h₁, h₂⟩ := exists_deformed_tangFamily (framedMarkReading k)
    (hasTrackedDeformations_lineCovector k) hv fun s hs p _ z hz ↦ hbd s hs p z hz
  exact ⟨W, hW, h₀, fun s p z hz ↦ h₁ s p (hW.mem_union hz) z hz,
    fun s hs r p z hz ↦ h₂ s hs r p (hW.mem_union hz) z hz⟩

/-- **Curves with framed heights are local in marked curves.** -/
theorem isLocal_framedCurves_ι (k : ℕ) : Local.IsLocal (framedCurves k).ι :=
  Generation.isLocal_framedCurves_ι_of_deformation fun _ _ v hv ↦ by
    obtain ⟨W, hW, h₀, h₁, h₂⟩ := exists_deformed_markedFamily v.2 hv
    exact ⟨W, fun w ↦ hW.comp w, h₀, h₁, h₂⟩

end TangleGeneral.FramedFunctions
