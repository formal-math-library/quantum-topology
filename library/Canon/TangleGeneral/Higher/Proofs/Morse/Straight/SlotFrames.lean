import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.CentreFrame
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.RowFrameTilt
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotSaddles
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedLabel
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TiltedFrames

/-!
# The frames at the centres of the saddle graphs over a slot

The frames at the starts of the turns of a family of a slot span its tangent planes at the
centres, so the tilt of its saddle graph shears them back near the frames of the graph.  The
planes of these paths of frames are the paths of the labels at the centres.

## Main results

* `TangleGeneral.Higher.SaddleGraph.IsLift.centreTilt_eq`: the tilt on a tangent vector.
* `TangleGeneral.Higher.isCentreFrames_slotSaddles`: the paths of frames of the tangent planes.
* `TangleGeneral.Higher.path_label_slotTurn`: their planes are the paths of the labels.
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Labels (baseMap LabelledSimplex PathSpace pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- **The shear of the tilt takes off the displacement of a tangent vector** from the plane. -/
theorem SaddleGraph.IsLift.centreTilt_eq {l : ℕ} {V : Type} [TopologicalSpace V] {X : Type}
    [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
    {Γ : SaddleGraph k n j l}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    {ρ : ExtSimplex l → ℝ} {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
    (h : Γ.IsLift σ.toPBordSimplex ρ near) {s : ExtSimplex l} {u : Fin (k + (n + 1)) → ℝ}
    (hu : ((0 : Fin 0 → ℝ), u) ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), Γ.centre s, s)) :
    Γ.centreTilt s u = u - Γ.frame s (leftInverse (Γ.frame s) u) := by
  have h0 : Γ.point 0 s = Γ.centre s := by simp [SaddleGraph.point, Γ.rest_zero]
  have e := h.tangentSpace_point (s := s) (v := 0) (by simpa using h.radius_pos s)
  rw [h0, ← euclid_zero_eq_euclidVectorL,
    Bridge.tangentSpace_fibre_bord σ.toPBordSimplex
      (x := ((0 : Fin 0 → ℝ), Γ.centre s, s)) (h.centre_mem Γ s)] at e
  obtain ⟨w, hw⟩ : euclidVectorL _ u ∈
      ((euclidVectorL (k + (n + 1))).comp (Γ.frame s + Γ.restSlope 0 s)).range := by
    rw [← e, mem_verticalPlane_iff, ← euclid_zero_eq_euclidVectorL,
      ContinuousLinearEquiv.symm_apply_apply]
    exact hu
  obtain rfl : Γ.frame s w + Γ.restSlope 0 s w = u := euclidVectorL_injective _ hw
  simp [SaddleGraph.centreTilt, leftInverse_apply (Γ.injective_frame s), Γ.leftInverse_restSlope]

/-- Paths which start at the tangent frames are paths of frames at the centres of the saddle
graphs, when the tilts take off the displacements of these frames. -/
theorem SaddleSource.isCentreFrames_saddleGraph {X : SSet.{0}} {K : Fin (k + (n + 1)) → ℕ}
    {D : SaddleSource X k n j K} (hD : D.HasPatches) {L : SimplexCategoryᵒᵖ}
    (z : (SaddleSource.graphs hD).obj L) {x : C(ExtSimplex L.unop.len, CapFrames k n)}
    (hx : ∀ s, (x s).1 0 = D.frame ((SaddleSource.graphsProj hD).app L z) s)
    (hN : ∀ s v, let Γ := SaddleSource.saddleGraph hD z
      Γ.centreTilt s ((x s).1 0 v) =
        (x s).1 0 v - Γ.frame s (leftInverse (Γ.frame s) ((x s).1 0 v))) :
    (SaddleSource.saddleGraph hD z).IsCentreFrames x := by
  intro s
  have h := hN s
  simp only [hx s] at h ⊢
  exact ⟨D.norm_sheared_comp_rowFrame_sub_one z.1.1.1.1 s h,
    D.exists_sheared_eq_rowFrame z.1.1.1.1 s h⟩

variable {G G₀ : MarkCondition k (n + 1) (Mark k n)}
  (h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (hj : j ≤ n + 1)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- **The paths of frames of the turns are paths of frames at the centres of the saddles.** -/
theorem isCentreFrames_slotSaddles {L : SimplexCategoryᵒᵖ}
    (y : (SaddleSource.graphs (hasPatches_morseSlotSource @h₀ @hle hj t)).obj L) :
    ((slotSaddles @h₀ @hle hj t).graph y).IsCentreFrames
      (CapTurn.frames.comp (slotTurn h₀ hle t
        ((SaddleSource.graphsProj (hasPatches_morseSlotSource @h₀ @hle hj t)).app L y))) :=
  SaddleSource.isCentreFrames_saddleGraph (hasPatches_morseSlotSource @h₀ @hle hj t) y
    (fun _ ↦ rfl) fun s v ↦ ((slotSaddles @h₀ @hle hj t).isLift y).centreTilt_eq (s := s)
      (frames_zero_mem_verticalSpace h₀ hle t
        ((SaddleSource.graphsProj (hasPatches_morseSlotSource @h₀ @hle hj t)).app L y) s v)

/-- **The planes of the frames of the turns are the paths of the labels at the centres.** -/
theorem path_label_slotTurn {L : SimplexCategoryᵒᵖ} (z : (morseSlot h₀ hle j t).obj L)
    (s : ExtSimplex L.unop.len)
    (hs : euclidVectorL _ (morseCentre h₀ hle j z.1 s) ∈
      fibre (morseStepFamily h₀ hle j z.1).M s) (τ : unitInterval) :
    ((morseStepFamily h₀ hle j z.1).label
        ⟨(euclidVectorL _ (morseCentre h₀ hle j z.1 s), s), hs⟩).1.2 τ =
      (CapFrames.plane (CapTurn.frames (slotTurn h₀ hle t z s))).1 τ := by
  rw [CapTurn.plane_frames]
  have hs' : euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), morseCentre h₀ hle j z.1 s) ∈
      fibre (morseStepFamily h₀ hle j z.1).M s := euclid_mem_fibre
    ((isCentredStep_morseChartSub h₀ hle j).isPoint_centre z.1 s).1.1
  exact congrArg (fun p : PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n)) ↦ p.1.2 τ)
    ((morseStepFamily h₀ hle j z.1).label_congr
      (q := ⟨_, hs⟩) (q' := ⟨(_, s), hs'⟩)
      (Prod.ext (euclid_zero_eq_euclidVectorL _).symm rfl))

end TangleGeneral.Higher

end
