import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.RowFrame

/-!
# The tangent planes sheared back onto the planes of the rows

The projection of a tangent vector onto the companion through the axes of the rows is orthogonal
to the companion, so it is the vector of the chosen frame with the coordinates of the tangent
vector.  So a shear taking off the displacement of the tangent vectors from the companion carries
the tangent frame onto a frame of the companion which is near the chosen one.

## Main results

* `TangleGeneral.Higher.SaddleSource.rowPlaneProj_frame`: the projected tangent frame.
* `TangleGeneral.Higher.SaddleSource.norm_sheared_comp_rowFrame_sub_one`: **the sheared tangent
  frame is near the chosen one**, with the same image.
-/

open CategoryTheory Opposite Set Function HigherBord

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ}

namespace IsRowPlane

variable {P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (h : IsRowPlane j P)
include h

/-- **A vector of the plane leaves the companion orthogonally.** -/
theorem sum_rowPlaneProj_mul_sub {u : Fin (k + (n + 1)) → ℝ} (hu : P u = u)
    (w : Fin (k + (n + 1)) → ℝ) :
    ∑ i, rowPlaneProj j P w i * (u - rowPlaneProj j P u) i = 0 := by
  set R := rowProj k n j
  set a := Ring.inverse (rowGram j P) (R (P u))
  have hd : u - rowPlaneProj j P u = P (R a) - R u := by
    show u - (R u + (P u - P (R a))) = _
    rw [hu]
    abel
  have hRd : R (u - rowPlaneProj j P u) = 0 := by
    rw [map_sub, h.rowProj_rowPlaneProj, sub_self]
  set z := zeroRowProj j P w
  show ∑ i, (R w + z) i * (u - rowPlaneProj j P u) i = 0
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [sum_rowProj_mul, hRd, hd]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  rw [← h.symmetric, h.apply_zeroRowProj w, ← sum_rowProj_mul, ← sum_rowProj_mul,
    h.rowProj_zeroRowProj w]
  simp

/-- So it has the coordinates of its projection in frames of the companion. -/
theorem leftInverse_rowPlaneProj (G : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    {u : Fin (k + (n + 1)) → ℝ} (hu : P u = u) :
    leftInverse ((rowPlaneProj j P).comp G) (rowPlaneProj j P u) =
      leftInverse ((rowPlaneProj j P).comp G) u := by
  have hp : pairing ((rowPlaneProj j P).comp G) (u - rowPlaneProj j P u) = 0 := funext fun i ↦ by
    simpa [pairing] using h.sum_rowPlaneProj_mul_sub hu (G (Pi.single i 1))
  have h0 : leftInverse ((rowPlaneProj j P).comp G) (u - rowPlaneProj j P u) = 0 := by
    simp [leftInverse, hp]
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

end IsRowPlane

namespace SaddleSource

variable {X : SSet.{0}} {K : Fin (k + (n + 1)) → ℕ} (D : SaddleSource X k n j K)
  {L : SimplexCategoryᵒᵖ} (w : D.frameMargins.marked.obj L) (s : ExtSimplex L.unop.len)

/-- **The projection of the tangent frame is read in the chosen frame.** -/
theorem rowPlaneProj_frame (v : Fin (n + 1) → ℝ) :
    rowPlaneProj j (D.tangentProj w.1.1 s) (D.frame w.1.1 s v) =
      D.rowFrame s w (leftInverse (D.rowFrame s w) (D.frame w.1.1 s v)) := by
  obtain ⟨u, hu⟩ := D.exists_rowFrame_eq s w (D.frame w.1.1 s v)
  have h : leftInverse (D.rowFrame s w) (D.frame w.1.1 s v) =
      leftInverse (D.rowFrame s w) (rowPlaneProj j (D.tangentProj w.1.1 s) (D.frame w.1.1 s v)) :=
    ((D.isRowPlane w.1.1 s).leftInverse_rowPlaneProj (w.1.2 s)
      (D.tangentProj_frame w.1.1 s v)).symm
  rw [h, ← hu, leftInverse_apply (D.injective_rowFrame s w)]

variable {N : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  (hN : ∀ v, N (D.frame w.1.1 s v) =
    D.frame w.1.1 s v - D.rowFrame s w (leftInverse (D.rowFrame s w) (D.frame w.1.1 s v)))
include hN

/-- The shear carries the tangent frame to its projection. -/
theorem one_sub_comp_frame :
    (1 - N).comp (D.frame w.1.1 s) =
      (rowPlaneProj j (D.tangentProj w.1.1 s)).comp (D.frame w.1.1 s) :=
  ContinuousLinearMap.ext fun v ↦ by
    simp [hN, D.rowPlaneProj_frame w s v]

/-- **The sheared tangent frame is near the chosen one.** -/
theorem norm_sheared_comp_rowFrame_sub_one :
    ‖(leftInverse ((1 - N).comp (D.frame w.1.1 s))).comp (D.rowFrame s w) - 1‖ < 1 := by
  rw [D.one_sub_comp_frame w s hN]
  exact w.2.2 s

/-- It has the same image. -/
theorem exists_sheared_eq_rowFrame (v : Fin (n + 1) → ℝ) :
    ∃ u, D.frame w.1.1 s u - N (D.frame w.1.1 s u) = D.rowFrame s w v := by
  obtain ⟨x, hx, hxv⟩ := (D.isRowPlane w.1.1 s).exists_rowPlaneProj_eq (w.1.2 s v)
  obtain ⟨u, rfl⟩ := D.exists_frame_eq w.1.1 s hx
  refine ⟨u, ?_⟩
  rw [hN, sub_sub_cancel, ← D.rowPlaneProj_frame w s u]
  exact hxv

end SaddleSource

end TangleGeneral.Higher

end
