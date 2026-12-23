import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.SubWindow
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatShadow
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ProductWindow

/-!
# Links at the middle height over a window of a thickened surface

In a window over a chart of the surface, or any window that frames its flat points as the unit
vertical vectors at the middle height, the lift of a set of the surface at that height is flat
along the preimage of the set.

## Main results

* `Canon.Skein.BoxAlgebra.framed_flatPt_eq_liftPoint`
* `Canon.Skein.BoxAlgebra.isFlatOver_of_support_eq`
* `Canon.Skein.BoxAlgebra.support_eq_of_outsideBox_eq`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {W : FibreWindow I o (Prod.fst : F × openUnitInterval → F)}
  {L L₀ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {S : Set F} {T : Set (ℝ × ℝ)}

/-- In a window over a chart the vertically framed flat point is the lift at the middle height. -/
lemma framed_flatPt_eq_liftPoint (hW : W.space = productChart W.base) (z : ℝ × ℝ) :
    framed (I.prod 𝓘(ℝ)) W.space (flatPt z, vertical) =
      liftPoint I (W.base z) middleHeight 1 := by
  rw [hW, framed_productChart_eq_liftPoint W.isSurfaceWindow.1 (by simp [flatPt, graphPt])
    (by simp [planeProj, vertical]) (by simp [vertical]), planeProj_flatPt]

variable (hW : ∀ z, framed (I.prod 𝓘(ℝ)) W.space (flatPt z, vertical) =
  liftPoint I (W.base z) middleHeight 1)
include hW

/-- The lift of a set of the plane is the lift of its image at the middle height. -/
lemma framed_image_planarLift (S : Set (ℝ × ℝ)) :
    framed (I.prod 𝓘(ℝ)) W.space '' planarLift S =
      (fun x => liftPoint I x middleHeight 1) '' (W.base '' S) := by
  ext u
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_planarLift_iff.1 hq
    exact ⟨_, mem_image_of_mem _ hz, (hW z).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, mem_planarLift_iff.2 ⟨z, hz, rfl⟩, hW z⟩

/-- The lift of a set is flat over the window along its preimage. -/
lemma isFlatOver_of_support_eq (h : L.support = (fun x => liftPoint I x middleHeight 1) '' S) :
    IsFlatOver W L (W.base ⁻¹' S) := by
  refine ⟨fun _ =>
    (FramedLink.isFlat_of_support_eq one_pos h).1.isVerticallyFramed.differential_fst_eq_zero,
    ?_⟩
  rw [framed_image_planarLift hW, image_preimage_eq_inter_range]
  ext u
  constructor
  · rintro ⟨hu, hr⟩
    obtain ⟨x, hx, rfl⟩ := h.subset hu
    exact ⟨x, ⟨hx, hr⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
    exact ⟨h.symm.subset (mem_image_of_mem _ hx), hr⟩

/-- A point at the middle height is in the box just over the square. -/
lemma mem_image_modelBox_iff {x : F} :
    (x, middleHeight) ∈ W.space '' modelBox ↔ x ∈ W.base '' square := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, e⟩
    exact ⟨Canon.planeProj q, ⟨hq 0, hq 1⟩, by rw [← W.proj_space q, e]⟩
  · rintro ⟨z, hz, rfl⟩
    have e := congrArg TotalSpace.proj (hW z)
    exact ⟨flatPt z, flatPt_mem_modelBox.2 hz, e⟩

/-- Outside the box the lift of a set is the lift of its points outside the square. -/
lemma outsideBox_of_support_eq (h : L.support = (fun x => liftPoint I x middleHeight 1) '' S) :
    outsideBox W L = (fun x => liftPoint I x middleHeight 1) '' (S \ W.base '' square) := by
  ext u
  constructor
  · rintro ⟨hu, hn⟩
    obtain ⟨x, hx, rfl⟩ := h.subset hu
    exact ⟨x, ⟨hx, fun hb => hn ((mem_image_modelBox_iff hW).2 hb)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨h.symm.subset (mem_image_of_mem _ hx), fun hb => hn ((mem_image_modelBox_iff hW).1 hb)⟩

/-- A link flat over the window that agrees outside its box with the lift of a set is the lift of
that set changed over the window. -/
lemma support_eq_of_outsideBox_eq (h₀ : L₀.support = (fun x => liftPoint I x middleHeight 1) '' S)
    (h : IsFlatOver W L T) (hout : outsideBox W L = outsideBox W L₀) :
    L.support = (fun x => liftPoint I x middleHeight 1) '' (S \ range W.base ∪ W.base '' T) := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · by_cases hr : z.proj.1 ∈ range W.base
    · rw [image_union]
      exact .inr ((framed_image_planarLift hW T).subset (h.over.subset ⟨hz, hr⟩))
    · have hz' : z ∈ outsideBox W L := ⟨hz, fun ⟨q, _, e⟩ => hr (e ▸ ⟨_, (W.proj_space q).symm⟩)⟩
      rw [hout, outsideBox_of_support_eq hW h₀] at hz'
      obtain ⟨x, hx, rfl⟩ := hz'
      exact ⟨x, .inl ⟨hx.1, hr⟩, rfl⟩
  · rw [image_union, ← framed_image_planarLift hW, ← h.over]
    rintro z (⟨x, ⟨hx, hr⟩, rfl⟩ | hz)
    · refine (hout.symm.subset ((outsideBox_of_support_eq hW h₀).symm.subset
        ⟨x, ⟨hx, fun hb => hr (image_subset_range _ _ hb)⟩, rfl⟩)).1
    · exact hz.1

end Canon.Skein.BoxAlgebra

end
