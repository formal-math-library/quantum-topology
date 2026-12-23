/-
A marking with standard seams in one pair of pants only.
-/
import Canon.Surface.LegoGraph
import Canon.Surface.LegoGraph.Witnesses.FusionMove
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.BordismPresentation.Markings.Reseam
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# A marking with standard seams in one of two pairs of pants

The circle `|z + 1| = 2` cuts the standard four-holed sphere into two pairs of pants.  The seams
may be taken standard in the inner one and around both holes in the outer one.  Such a marking has
a standard chart but is no vertex of the graph of elementary moves: every piece must be
parametrised.

* `Surface.PartlyStandardWitness.exists_partlyStandard`: the marking.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar BordismPresentation BordismPresentation.Markings

noncomputable section

namespace Surface.PartlyStandardWitness

open Surface.FusionWitness (Sphere4 lift sphere4 eSurface)

/-- A point inside the curve and one outside it lie in different pieces. -/
theorem exists_two_pants {M : Marking eSurface} (hM : M.curves = {lift '' fusionCurve}) :
    ∃ P Q, IsPants M P ∧ IsPants M Q ∧ P ≠ Q := by
  have hin : ∀ z : ℂ, z ∈ sphere4.inner → ‖z + 1‖ ≠ 2 → ∀ h : z ∈ sphere4.carrier,
      (⟨z, h⟩ : Sphere4) ∈ ((𝓡∂ 2).boundary Sphere4 ∪ ⋃₀ M.curves)ᶜ := fun z hz hne h => by
    rw [hM, FusionWitness.cut_complement
      (fusionCurve_subset_inner : fusionCurve ⊆ sphere4.inner)]
    exact ⟨hz, by simpa [fusionCurve, dist_eq_norm] using hne⟩
  have h1 : (-1 : ℂ) ∈ sphere4.inner := by
    rw [FusionWitness.inner_eq, FusionWitness.mem_openHoledDisc_iff]
    norm_num
  have h3 : (3 : ℂ) ∈ sphere4.inner := by
    rw [FusionWitness.inner_eq, FusionWitness.mem_openHoledDisc_iff]
    norm_num
  let p : Sphere4 := ⟨-1, sphere4.inner_subset_carrier h1⟩
  let q : Sphere4 := ⟨3, sphere4.inner_subset_carrier h3⟩
  set O := ((𝓡∂ 2).boundary Sphere4 ∪ ⋃₀ M.curves)ᶜ with hO
  have hp : p ∈ O := hin _ h1 (by norm_num) _
  have hq : q ∈ O := hin _ h3 (by norm_num) _
  refine ⟨_, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, fun e => ?_⟩
  change connectedComponentIn O p = connectedComponentIn O q at e
  have hc : IsPreconnected ((fun x : Sphere4 => ‖(x : ℂ) + 1‖) '' connectedComponentIn O p) :=
    isPreconnected_connectedComponentIn.image _
      (continuous_subtype_val.add continuous_const).norm.continuousOn
  have hmem : (2 : ℝ) ∈ (fun x : Sphere4 => ‖(x : ℂ) + 1‖) '' connectedComponentIn O p := by
    refine hc.Icc_subset (mem_image_of_mem _ (mem_connectedComponentIn hp))
      (mem_image_of_mem _ (e ▸ mem_connectedComponentIn hq)) ⟨?_, ?_⟩ <;> norm_num [p, q]
  obtain ⟨x, hx, hx2⟩ := hmem
  have hx' := connectedComponentIn_subset _ _ hx
  rw [hO, hM, FusionWitness.cut_complement
    (fusionCurve_subset_inner : fusionCurve ⊆ sphere4.inner)] at hx'
  exact hx'.2 (by simpa [fusionCurve, dist_eq_norm] using hx2)
where
  /-- The curve lies in the open four-holed sphere. -/
  fusionCurve_subset_inner : fusionCurve ⊆ sphere4.inner := by
    intro z hz
    rw [fusionCurve, mem_sphere, dist_eq_norm, sub_neg_eq_add] at hz
    have h0 := norm_sub_le (z + 1) (1 : ℂ)
    have h1 := norm_sub_norm_le (z + 1) (-1 : ℂ)
    have h2 := norm_sub_norm_le (z + 1) (1 : ℂ)
    have h3 := norm_sub_norm_le (3 : ℂ) (z + 1)
    simp [sub_neg_eq_add] at h0 h1 h2 h3
    rw [FusionWitness.inner_eq]
    simp [openHoledDisc, fourHoles, dist_eq_norm]
    ring_nf at *
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [show -2 + z = -(2 - z) by ring, norm_neg]
    linarith

/-- On the four-holed sphere some marking has a standard chart without having the class of a
standard marking. -/
theorem exists_partlyStandard :
    ∃ M : Marking eSurface, (∃ φ, M.IsStandardChart φ) ∧
      ∀ a : StandardMarkingClass eSurface, a.toMarkingClass ≠ M.toClass := by
  classical
  obtain ⟨M, M', -, hc, -⟩ : ∃ M M' : Marking eSurface, M.IsFusionMove M' ∧
      M.curves = {lift '' fusionCurve} ∧ M'.curves = {lift '' (mirror '' fusionCurve)} :=
    ⟨_, _, FusionWitness.isFusionMove, rfl, rfl⟩
  obtain ⟨P, Q, hP, hQ, hne⟩ := exists_two_pants hc
  obtain ⟨N, hNc, hNp, hN⟩ := exists_reseam M
    (fun R => if R = P then standardSeams else encirclingSeams) fun R _ => by
      split_ifs
      · exact isPantsSeams_standardSeams
      · exact isPantsSeams_encirclingSeams
  obtain ⟨φ, hφ, hφP, hs⟩ := hN P hP
  obtain ⟨ψ, hψ, hψQ, hsQ⟩ := hN Q hQ
  rw [if_pos rfl] at hs
  rw [if_neg hne.symm] at hsQ
  refine ⟨N, ⟨φ, hNc.symm ▸ hNp.symm ▸ hφ, by rw [hφP]; exact hs⟩, fun a ha => ?_⟩
  obtain ⟨L, hL, hLs⟩ := a.2
  obtain ⟨g, -, hg⟩ := exists_imageMarking_eq (hL.trans ha)
  have hNs : N.IsStandard := hg ▸ isStandard_imageMarking g hLs
  obtain ⟨y, hy, hyQ⟩ := hQ
  obtain ⟨χ, hχ, hyχ⟩ := hNs y (by rwa [hNc])
  refine not_isStandardPants_of_encircling (hNc.symm ▸ hNp.symm ▸ hψ) hψQ hsQ ⟨χ, hχ, ?_⟩
  rw [hyQ, eq_connectedComponentIn_of_mem hχ.1.2.2.1 hyχ, hNc]
  rfl

end Surface.PartlyStandardWitness
