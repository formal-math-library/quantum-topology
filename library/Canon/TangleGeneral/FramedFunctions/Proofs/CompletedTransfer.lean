import Canon.TangleGeneral.FramedFunctions.Proofs.FrameMarks
import Canon.TangleGeneral.FramedFunctions.Proofs.OrthogonalFrames

/-!
# Completed data are framed functions for the inner product of their frame

At a point where the data in a frame are completed, the data in every frame of the same span
which is orthonormal for the inner product of the frame are those of a framed function, with the
values of the covectors of the frame as labels.

## Main results

* `TangleGeneral.FramedFunctions.hasDataAt_isInFiltration_of_isCompletedData`.
-/

open Set Canon.Bordism CobordismGeneral
open CobordismGeneral.FramedFunctions (IsCompletedData PairLabel)
open TangleGeneral.Higher (coordVector)
open scoped Matrix

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {k n : ℕ} {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
  {v f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} {l : PairLabel n}

/-- Completed data, with the covector forgotten, are those of framed functions. -/
theorem HasDataAt.forget_covector (h : HasDataAt IsCompletedData S x (v, l)) :
    HasDataAt (CriticalData.IsInFiltration (n + 2)) S x (v, l.2) :=
  fun c hc hcrit ↦ (h c hc hcrit).isInFiltration

/-- **Completed data are framed functions for the inner product of the frame.** -/
theorem hasDataAt_isInFiltration_of_isCompletedData (hv : IsFrameIn k v)
    (h : HasDataAt IsCompletedData S x (v, l))
    (hf : ∀ i, f i ∈ Submodule.span ℝ (range v))
    (ho : ∀ i j, coordVector (k := k) (f i) ⬝ᵥ
      TangleGeneral.frameMetric (coordMatrix k v) *ᵥ coordVector (f j) = if i = j then 1 else 0) :
    HasDataAt (CriticalData.IsInFiltration (n + 2)) S x
      (f, fun a i ↦ markCovectors k v l.2 a ⬝ᵥ coordVector (f i)) := by
  obtain ⟨a, rfl, ha⟩ := exists_orthogonal_of_orthonormal hv hf ho
  have hM : (Matrix.of a) * (Matrix.of a)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply', Matrix.one_apply, ← ha i j]
    rfl
  have hl : (fun r i ↦ markCovectors k v l.2 r ⬝ᵥ coordVector (combineFrame v a i)) =
      fun r ↦ Matrix.of a *ᵥ l.2 r := funext fun r ↦ funext fun i ↦
    (markCovectors_dotProduct hv l.2 a r i).trans (dotProduct_comm _ _)
  rw [hl]
  exact h.forget_covector.orthogonal hM

end TangleGeneral.FramedFunctions
