import Canon.TangleGeneral.Higher.Proofs.Meets.ReadingFrames
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignValue

/-!
# Marks of the top index in a meet

At the top index a mark fits a tangent frame in a meet when its covectors are independent on the
plane and, on the hyperplane where the covector without a time vanishes, the other ones pair
positively with every slope after scaling by the weights.  This depends on the plane and the mark
alone, not on the second derivative, and then the scaled frame is a frame of the meet.

## Main definitions

* `TangleGeneral.Higher.covectorValues w D`: the values of the covectors on a frame.
* `TangleGeneral.Higher.IsTopMark g w D`: **the marks of the top index in a meet.**

## Main results

* `TangleGeneral.Higher.isTopMark_comp_iff`: it only sees the plane.
* `TangleGeneral.Higher.IsTopMark.mem_meetFrames`: **the scaled frame is in the meet.**
-/

open Matrix Set HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The values of the covectors of a mark on a frame. -/
def covectorValues (w : Mark k n) (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a i ↦ w.1 a ⬝ᵥ D (Pi.single i 1)

/-- They are the values on the vectors of the plane. -/
theorem covectorValues_mulVec (w : Mark k n) (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (u : Fin (n + 1) → ℝ) (a : Fin (n + 1)) : (covectorValues w D *ᵥ u) a = w.1 a ⬝ᵥ D u := by
  have hu : D u = ∑ i, u i • D (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [hu, dotProduct_sum]
  show ∑ i, covectorValues w D a i * u i = _
  refine Finset.sum_congr rfl fun i _ ↦
    Eq.trans ?_ (dotProduct_smul (u i) (w.1 a) (D (Pi.single i 1))).symm
  exact mul_comm _ _

/-- The horizontal part of a frame scaled by the weights of a mark. -/
def markFrame (w : Mark k n) (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  (horizontal k n).comp ((weightScale 1 w.2.2).comp D)

variable {ι : Type*} (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)

/-- **A mark of the top index in a meet** on a frame. -/
structure IsTopMark (w : Mark k (n + 1))
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) : Prop where
  /-- The covectors are independent on the plane. -/
  det_ne_zero : (covectorValues w D).det ≠ 0
  /-- Where the first one vanishes the others pair positively with the slopes. -/
  pairing_pos : ∀ i u, u ≠ 0 → (covectorValues w D *ᵥ u) 0 = 0 →
    0 < ∑ a : Fin (n + 1),
      (g i *ᵥ markFrame w D u) (Fin.natAdd k a) * (covectorValues w D *ᵥ u) a.succ

variable {g} {w : Mark k (n + 1)} {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}

/-- It holds on a frame with the same plane. -/
theorem IsTopMark.comp (h : IsTopMark g w D)
    {C : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} (hC : Function.Injective C) :
    IsTopMark g w (D.comp C) := by
  have e : ∀ u, covectorValues w (D.comp C) *ᵥ u = covectorValues w D *ᵥ C u := fun u ↦ funext fun a ↦ by
    rw [covectorValues_mulVec, covectorValues_mulVec, ContinuousLinearMap.comp_apply]
  refine ⟨fun hd ↦ ?_, fun i u hu hu₀ ↦ ?_⟩
  · obtain ⟨u, hu, hu'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    rw [e] at hu'
    exact h.det_ne_zero (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨C u, fun h0 ↦ hu (hC (h0.trans (map_zero C).symm)), hu'⟩)
  · rw [e] at hu₀
    refine (h.pairing_pos i (C u) (fun h0 ↦ hu (hC (h0.trans (map_zero C).symm))) hu₀).trans_eq
      (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [e]
    rfl

/-- **It only sees the plane.** -/
theorem isTopMark_comp_iff {C : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    (hC : Function.Injective C) : IsTopMark g w (D.comp C) ↔ IsTopMark g w D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hC⟩
  obtain ⟨u, hu⟩ : IsUnit C := ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hC, (LinearMap.injective_iff_surjective (f := C.toLinearMap)).1 hC⟩
  have e : C.comp (↑u⁻¹ : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) = 1 := by
    rw [← hu]
    exact u.mul_inv
  have h' := h.comp (C := (↑u⁻¹ : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)))
    (fun a b hab ↦ by
      have := congrArg (↑u : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) hab
      simpa [← mul_apply_eq_comp] using this)
  rwa [ContinuousLinearMap.comp_assoc, e,
    show D.comp (1 : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) = D from
      ContinuousLinearMap.ext fun _ ↦ rfl] at h'

/-- Coordinates of the rows, with none at the first. -/
def topLift : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun z := Fin.cons 0 fun a : Fin (n + 1) ↦ z (Fin.cast (by simp [rowCount]) a)
  map_add' z z' := funext fun a ↦ by cases a using Fin.cases <;> simp
  map_smul' c z := funext fun a ↦ by cases a using Fin.cases <;> simp

/-- The dual framing of such a mark, in the coordinates of the rows. -/
def markDual (w : Mark k (n + 1)) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)) :
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  LinearMap.toContinuousLinearMap ((Matrix.toLin' (covectorValues w D)⁻¹).comp topLift)

/-- The covectors read it as the coordinates. -/
theorem covectorValues_mulVec_markDual (h : (covectorValues w D).det ≠ 0)
    (z : Fin (rowCount (Fin.last (n + 1))) → ℝ) :
    covectorValues w D *ᵥ markDual w D z = topLift z := by
  show covectorValues w D *ᵥ ((covectorValues w D)⁻¹ *ᵥ topLift z) = _
  rw [mulVec_mulVec, mul_nonsing_inv _ h.isUnit, one_mulVec]

/-- **The dual framing is one of the meet at the scaled frame.** -/
theorem IsTopMark.isMeetDual (h : IsTopMark g w D) :
    IsMeetDual (Fin.last (n + 1)) g (markFrame w D) (markDual w D) := fun i z hz ↦ by
  have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
  have hrows := covectorValues_mulVec_markDual h.det_ne_zero z
  have hne : markDual w D z ≠ 0 := fun h0 ↦ hz <| funext fun a ↦ by
    have e := congrFun hrows (Fin.cast hq a).succ
    rw [h0, mulVec_zero] at e
    exact e.symm.trans rfl
  refine (h.pairing_pos i _ hne (congrFun hrows 0)).trans_eq ?_
  refine Fintype.sum_equiv (finCongr hq.symm) _ _ fun a ↦ congrArg₂ (· * ·)
    (congrArg _ (Fin.ext ?_)) (congrFun hrows a.succ)
  simp [slopeRow, rowCount]

/-- **The scaled frame is a frame of the meet.** -/
theorem IsTopMark.mem_meetFrames (hone : ∃ i, g i = 1) (h : IsTopMark g w D) :
    markFrame w D ∈ meetFrames (Fin.last (n + 1)) g :=
  ⟨isOntoRows_of_isMeetDual hone h.isMeetDual, _, h.isMeetDual⟩

end TangleGeneral.Higher

end
