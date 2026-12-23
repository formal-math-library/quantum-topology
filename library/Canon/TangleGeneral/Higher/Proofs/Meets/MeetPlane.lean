import Canon.TangleGeneral.Higher.Proofs.Birth.DualStage
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.EndForm
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadingFrames

/-!
# Planes of a meet

A plane which holds a framing on which the slopes of a meet pair positively is spanned by a frame
of the meet: the framing is dual in any frame of the plane.  So the planes of the moves of framings
along these slopes are those of a meet, and these moves end in it.

## Main results

* `TangleGeneral.Higher.exists_mem_meetFrames_of_pairing`: **planes holding such framings.**
* `TangleGeneral.Higher.IsDualEnds.exists_mem_meetFrames`: the planes of moves of framings.
* `TangleGeneral.Higher.DualChoice.endsInMeet`: **moves of framings end in the meet.**
* `TangleGeneral.Higher.plane_meetEndFraming`: such planes hold the framings of the chosen maps.
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {ι : Type}
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hp : (p : ℕ) ≤ m)
  (hone : ∃ a, g a = 1)

include hp hone in
/-- **A plane with a framing on which the slopes of a meet pair positively is that of a frame of
the meet.** -/
theorem exists_mem_meetFrames_of_pairing
    {P : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = m + 2)
    {L : Matrix (Fin (k + (m + 1))) (Fin ((p : ℕ) + 1)) ℝ} (hL : ∀ z, P (L *ᵥ z) = L *ᵥ z)
    (hpair : ∀ a z, z ≠ 0 → 0 < slopeMatrix p (g a) *ᵥ (L *ᵥ z) ⬝ᵥ z) :
    ∃ E ∈ meetFrames p g, LinearMap.range E.toLinearMap = LinearMap.range P.toLinearMap := by
  let e : (Fin (m + 2) → ℝ) ≃ₗ[ℝ] LinearMap.range P.toLinearMap :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrank, Module.finrank_fin_fun])
  let E : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ) :=
    ((Submodule.subtype _).comp e.toLinearMap).toContinuousLinearMap
  let M : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (m + 2) → ℝ) :=
    (e.symm.toLinearMap.comp (LinearMap.codRestrict _
      (L.mulVecLin.comp (LinearMap.funLeft ℝ ℝ (rowAt p)))
      fun w ↦ ⟨_, hL (w ∘ rowAt p)⟩)).toContinuousLinearMap
  have hM : ∀ w, E (M w) = L *ᵥ (w ∘ rowAt p) := fun w ↦ by simp [E, M, LinearMap.funLeft]
  have hdual : IsMeetDual p g E M := fun a w hw ↦ by
    have hw' : w ∘ rowAt p ≠ 0 := fun h ↦ hw (funext fun b ↦ by
      obtain ⟨b, rfl⟩ := (bijective_rowAt hp).surjective b
      exact congrFun h b)
    refine (hpair a _ hw').trans_eq ?_
    rw [slopeMatrix_mulVec, dotProduct_comp_rowAt hp, ← hM]
    rfl
  refine ⟨E, ⟨isOntoRows_of_isMeetDual hone hdual, M, hdual⟩, ?_⟩
  exact (LinearMap.range_comp _ _).trans (by simp)

include hp hone in
/-- **The planes of moves of framings along the slopes of a meet are planes of the meet.** -/
theorem IsDualEnds.exists_mem_meetFrames [Fintype ι] {a₀ : ι} {l : ℕ}
    {D : DualEnds k (m + 1) (p : ℕ) l} (h : IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ D)
    (s : ExtSimplex l) :
    ∃ E ∈ meetFrames p g,
      LinearMap.range E.toLinearMap = LinearMap.range (D.plane s.1).toLinearMap :=
  exists_mem_meetFrames_of_pairing hp hone (h.isPlaneField.finrank_range s) (h.plane_start s)
    (h.pairing_start s.1)

/-- **A plane holds the framings of the chosen maps** at the frames which span it. -/
theorem plane_meetEndFraming {P : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    (hidem : ∀ u, P (P u) = P u) {D : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    (hrange : LinearMap.range D.toLinearMap = LinearMap.range P.toLinearMap)
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (m + 2) → ℝ)) (hp : (p : ℕ) ≤ m)
    (z : Fin ((p : ℕ) + 1) → ℝ) :
    P (meetEndFraming D L *ᵥ z) = meetEndFraming D L *ᵥ z := by
  obtain ⟨w, rfl⟩ := (bijective_rowAt hp).injective.surjective_comp_right z
  obtain ⟨u, hu⟩ := hrange.le (LinearMap.mem_range_self D.toLinearMap (L w))
  rw [show meetEndFraming D L *ᵥ (w ∘ rowAt p) = P u from
    (meetEndFraming_mulVec D L hp w).trans hu.symm, hidem]

include hp hone in
/-- **Moves of framings along the slopes of a meet end in the meet.** -/
theorem DualChoice.endsInMeet [Fintype ι] {a₀ : ι}
    {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
    {r : Fin (k + (m + 1))} {S : SimplexData (Z : SSet.{0})}
    (C : DualChoice S r (fun a ↦ slopeMatrix p (g a)) a₀) :
    C.toGraphChoice.EndsInMeet p g :=
  fun D s ↦ (C.isDualEnds D).exists_mem_meetFrames hp hone s

end TangleGeneral.Higher

end
