/-
Two special spines of the punctured 3-sphere that differ by a move.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Models.SpineMoveInManifold
import Canon.Models.SpineMoveInverse
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.PuncturedSphere

/-!
# Spines of the punctured 3-sphere

Three facets of the 4-simplex fill a bipyramid.  The polyhedron dual to the five facets is a spine
of the punctured sphere, and so is the one that arises when the part in the bipyramid is exchanged
for the dual spine of two tetrahedra.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex BipyramidSpines HandleCalculus

namespace SpineModels

/-- The map of the flags to the bipyramid. -/
def chart : (Fin 52 → ℝ) →ₗ[ℝ] Fin 3 → ℝ := (Fintype.linearCombination ℝ pts).comp place

theorem chart_apply (x : Fin 52 → ℝ) : chart x = combine (place x) := rfl

/-- The flags of some facets are a triangulation of the bipyramid. -/
theorem chart_solidPart (c : Chart) {J : List (Fin 5)}
    (hJ : ∀ w, c.dom w ↔ IsWeight w ∧ ∃ e ∈ J, w e = 0) :
    (∀ x ∈ (solidPart J).space, c.coord (chart x) = place x) ∧
      IsPLEmbeddingOn (solidPart J).space chart ∧ chart '' (solidPart J).space = model.solid := by
  have hdom : ∀ x ∈ (solidPart J).space, c.dom (place x) := fun x hx =>
    (hJ _).2 (image_place_solidPart.subset ⟨x, hx, rfl⟩)
  have hcoord : ∀ x ∈ (solidPart J).space, c.coord (chart x) = place x := fun x hx =>
    c.coord_combine _ (hdom x hx)
  refine ⟨hcoord, isPLEmbeddingOn_affine ⟨_, finite_faces_realise _, rfl⟩ chart.toAffineMap
    fun x hx y hy h => injOn_place hx hy ?_, Subset.antisymm ?_ fun v hv => ?_⟩
  · rw [← hcoord x hx, ← hcoord y hy]
    exact congrArg c.coord h
  · rintro _ ⟨x, hx, rfl⟩
    exact combine_mem_solid (c.isWeight _ (hdom x hx))
  · obtain ⟨h, h'⟩ := c.spec v hv
    obtain ⟨x, hx, hxv⟩ := image_place_solidPart.symm.subset ((hJ _).1 h)
    exact ⟨x, hx, by rw [chart_apply, hxv, h']⟩

theorem chart_three : (∀ x ∈ (solidPart [0, 1, 2]).space, threeCoords (chart x) = place x) ∧
    IsPLEmbeddingOn (solidPart [0, 1, 2]).space chart ∧
      chart '' (solidPart [0, 1, 2]).space = model.solid :=
  chart_solidPart threeChart fun w => by simp [threeChart, InThree]

theorem chart_two : (∀ x ∈ (solidPart [3, 4]).space, twoCoords (chart x) = place x) ∧
    IsPLEmbeddingOn (solidPart [3, 4]).space chart ∧
      chart '' (solidPart [3, 4]).space = model.solid :=
  chart_solidPart twoChart fun w => by simp [twoChart, InTwo]

/-- The dual part of two facets is the dual spine of two tetrahedra. -/
theorem image_chart_dualPart : chart '' (dualPart [3, 4]).space = model.dualTwo := by
  obtain ⟨hc, -, himg⟩ := chart_two
  have key : ∀ x ∈ (solidPart [3, 4]).space, x ∈ (dualPart [3, 4]).space ↔
      chart x ∈ model.dualTwo :=
    fun x hx => by
      rw [mem_dualPart_iff, and_iff_right hx, mem_dualTwo_iff (himg.subset ⟨x, hx, rfl⟩), hc x hx]
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x (mem_dualPart_iff.1 hx).1).1 hx
  · obtain ⟨x, hx, rfl⟩ := himg.symm.subset (duals_subset_solid.1 hv)
    exact ⟨x, (key x hx).2 hv, rfl⟩

/-- The bipyramid collapses onto the dual spine of two tetrahedra. -/
theorem polyhedronCollapses_solid : PolyhedronCollapses model.solid model.dualTwo := by
  have h := polyhedronCollapses_image chart_two.2.1 subset_rfl polyhedronCollapses_facets
  rw [chart_two.2.2, image_chart_dualPart] at h
  exact h

/-- The bipyramid in the punctured sphere. -/
def inclusion : (Fin 3 → ℝ) → Fin 52 → ℝ := Function.invFunOn chart (solidPart [0, 1, 2]).space

theorem isPLEmbeddingOn_inclusion : IsPLEmbeddingOn model.solid inclusion :=
  chart_three.2.2 ▸ SpineMoveInverse.isPLEmbeddingOn_invFunOn chart_three.2.1

theorem inclusion_chart {x : Fin 52 → ℝ} (hx : x ∈ (solidPart [0, 1, 2]).space) :
    inclusion (chart x) = x :=
  chart_three.2.1.1.leftInvOn_invFunOn hx

/-- The part of the bipyramid where a condition holds. -/
theorem image_inclusion {Q : Set (Fin 3 → ℝ)} (hQ : Q ⊆ model.solid) :
    inclusion '' Q = {x ∈ (solidPart [0, 1, 2]).space | chart x ∈ Q} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := chart_three.2.2.symm.subset (hQ hv)
    rw [inclusion_chart hx]
    exact ⟨hx, hv⟩
  · exact fun h => ⟨_, h.2, inclusion_chart h.1⟩

theorem image_inclusion_solid : inclusion '' model.solid = (solidPart [0, 1, 2]).space := by
  rw [image_inclusion subset_rfl, sep_eq_self_iff_mem_true.2]
  exact fun x hx => chart_three.2.2.subset ⟨x, hx, rfl⟩

theorem image_inclusion_dualThree : inclusion '' model.dualThree = (dualPart [0, 1, 2]).space := by
  rw [image_inclusion duals_subset_solid.2]
  ext x
  rw [mem_dualPart_iff]
  refine and_congr_right fun hx => ?_
  rw [mem_dualThree_iff (chart_three.2.2.subset ⟨x, hx, rfl⟩), chart_three.1 x hx]

/-- The bipyramid meets the dual part on the other side in the graph on its boundary. -/
theorem mem_dualPart_other_iff {x : Fin 52 → ℝ} (hx : x ∈ (solidPart [0, 1, 2]).space) :
    x ∈ (dualPart [3, 4]).space ↔ chart x ∈ model.dualTwo ∩ frontier model.solid := by
  have hw : InThree (place x) := by
    simpa [InThree] using image_place_solidPart.subset ⟨x, hx, rfl⟩
  have hv := chart_three.2.2.subset ⟨x, hx, rfl⟩
  have hin : x ∈ (solidPart [3, 4]).space ↔ InTwo (place x) := by
    have := image_place_solidPart (J := [3, 4])
    constructor
    · intro h
      simpa [InTwo] using this.subset ⟨x, h, rfl⟩
    · intro h
      obtain ⟨y, hy, hyx⟩ := this.symm.subset (show place x ∈ _ by simpa [InTwo] using h)
      exact injOn_place hy hx hyx ▸ hy
  rw [mem_dualPart_iff, hin, mem_inter_iff, mem_dualTwo_iff hv, mem_frontier_solid, chart_apply,
    gauge_combine_of_inThree hw, and_comm]
  exact and_congr_left fun h => by rw [twoCoords_combine h]

/-- The facets without a corner of a longer list are more. -/
theorem solidPart_mono {J J' : List (Fin 5)} (h : J ⊆ J') :
    (solidPart J).space ⊆ (solidPart J').space := fun x hx => by
  obtain ⟨a, b, c, d, e, p, hn, he, hp⟩ := mem_solidPart_iff.1 hx
  exact mem_solidPart_iff.2 ⟨a, b, c, d, e, p, hn, h he, hp⟩

/-- The dual polyhedron of the five facets. -/
def fiveSpine : SimplicialComplex ℝ (Fin 52 → ℝ) := dualPart (List.finRange 5)

theorem space_fiveSpine :
    fiveSpine.space = inclusion '' model.dualThree ∪ (dualPart [3, 4]).space := by
  rw [image_inclusion_dualThree]
  ext x
  simp only [fiveSpine, mem_union, mem_dualPart_iff, ← or_and_right]
  refine and_congr_left fun _ => ⟨fun hx => ?_, fun hx => hx.elim
    (fun h => solidPart_mono (by decide) h) fun h => solidPart_mono (by decide) h⟩
  obtain ⟨a, b, c, d, e, p, hn, -, hp⟩ := mem_solidPart_iff.1 hx
  have : ∀ e : Fin 5, e ∈ [0, 1, 2] ∨ e ∈ [3, 4] := by decide
  exact (this e).imp (fun he => mem_solidPart_iff.2 ⟨a, b, c, d, e, p, hn, he, hp⟩)
    fun he => mem_solidPart_iff.2 ⟨a, b, c, d, e, p, hn, he, hp⟩

theorem isSpine_fiveSpine : puncturedSphere.IsSpine fiveSpine.space :=
  isSpine_puncturedSphere polyhedronCollapses_dualPart fun _ hx => (mem_dualPart_iff.1 hx).1

/-- The punctured sphere collapses onto the polyhedron with the dual spine of two tetrahedra. -/
theorem polyhedronCollapses_four : PolyhedronCollapses puncturedSphere.space
    (inclusion '' model.dualTwo ∪ (dualPart [3, 4]).space) := by
  have h := polyhedronCollapses_image isPLEmbeddingOn_inclusion subset_rfl polyhedronCollapses_solid
  rw [image_inclusion_solid] at h
  refine polyhedronCollapses_trans polyhedronCollapses_side
    (polyhedronCollapses_union h _ (finite_faces_realise _) fun x hx => ?_)
  rw [image_inclusion duals_subset_solid.1]
  exact ⟨hx.1, ((mem_dualPart_other_iff hx.1).1 hx.2).1⟩

/-- The polyhedron with the dual spine of two tetrahedra in the bipyramid. -/
def fourSpine : SimplicialComplex ℝ (Fin 52 → ℝ) :=
  (exists_triangulation_of_polyhedronCollapses polyhedronCollapses_four).choose

theorem finite_faces_fourSpine : fourSpine.faces.Finite :=
  (exists_triangulation_of_polyhedronCollapses polyhedronCollapses_four).choose_spec.1

theorem space_fourSpine : fourSpine.space = inclusion '' model.dualTwo ∪ (dualPart [3, 4]).space :=
  (exists_triangulation_of_polyhedronCollapses polyhedronCollapses_four).choose_spec.2

theorem fourSpine_subset : fourSpine.space ⊆ (solidPart (List.finRange 5)).space := by
  rw [space_fourSpine, image_inclusion duals_subset_solid.1]
  exact union_subset (fun x hx => solidPart_mono (by decide) hx.1) fun x hx =>
    solidPart_mono (by decide) (mem_dualPart_iff.1 hx).1

theorem isSpine_fourSpine : puncturedSphere.IsSpine fourSpine.space :=
  isSpine_puncturedSphere (space_fourSpine ▸ polyhedronCollapses_four) fourSpine_subset

/-- A PL embedding restricted to a smaller polyhedron. -/
theorem isPLEmbeddingOn_mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X Y : Set E} {f : E → F} (hf : IsPLEmbeddingOn X f)
    (hY : IsPLEmbeddingOn Y id) (h : Y ⊆ X) : IsPLEmbeddingOn Y f := by
  obtain ⟨hi, S, rfl, hS, hfS⟩ := hf
  obtain ⟨-, T, rfl, hT, hfT⟩ := hY
  exact ⟨hi.mono h, T, rfl, hT, exists_subdivision_comp (K := T) (L := S) (fun x => ⟨x, h x.2⟩)
    (fun y => f y) hfT hfS⟩

/-- **A move between two spines of the punctured sphere.** -/
theorem isSpineMoveTwoThree_fourSpine : IsSpineMoveTwoThree fourSpine fiveSpine := by
  have hrim : model.dualTwo ∩ frontier model.solid = model.dualThree ∩ frontier model.solid := by
    rw [dualTwo_inter_frontier, dualThree_inter_frontier]
  have hR : fourSpine.space \ inclusion '' (model.dualTwo \ frontier model.solid) =
      (dualPart [3, 4]).space := by
    rw [space_fourSpine, image_inclusion duals_subset_solid.1,
      image_inclusion (sdiff_subset.trans duals_subset_solid.1)]
    ext x
    constructor
    · rintro ⟨⟨hx, h⟩ | hx, hn⟩
      · exact (mem_dualPart_other_iff hx).2 ⟨h, by_contra fun h' => hn ⟨hx, h, h'⟩⟩
      · exact hx
    · exact fun hx => ⟨.inr hx, fun h => h.2.2 ((mem_dualPart_other_iff h.1).1 hx).2⟩
  have hsub : inclusion '' model.dualTwo ⊆ fourSpine.space := space_fourSpine ▸ subset_union_left
  refine ⟨model, inclusion, inclusion, id, isPLEmbeddingOn_mono isPLEmbeddingOn_inclusion
      (space_two ▸ isPLEmbeddingOn_id injOn_twoFs) duals_subset_solid.1, hsub, ?_,
    isPLEmbeddingOn_mono isPLEmbeddingOn_inclusion
      (space_three ▸ isPLEmbeddingOn_id injOn_threeFs) duals_subset_solid.2, ?_, ?_, ?_,
    fun _ _ => rfl⟩
  · have hc : IsClosed (dualPart [3, 4]).space :=
      (isCompact_space_of_finite_faces (finite_faces_realise _)).isClosed
    convert hc.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ fourSpine.space))) using 1
    ext x
    simp only [← hR, mem_preimage, mem_compl_iff, mem_sdiff, not_and, not_not]
    exact ⟨fun h _ => h, fun h => h x.2⟩
  · rw [hR]
    exact isPLEmbeddingOn_id_space _ (finite_faces_realise _)
  · rw [hR, image_id, space_fiveSpine]
  · rw [hR, image_id, image_inclusion duals_subset_solid.2, ← hrim,
      image_inclusion (inter_subset_left.trans duals_subset_solid.1)]
    ext x
    constructor
    · exact fun h => ⟨h.1.1, (mem_dualPart_other_iff h.1.1).1 h.2⟩
    · exact fun h => ⟨⟨h.1, (hrim.subset h.2).1⟩, (mem_dualPart_other_iff h.1).2 h.2⟩

end SpineModels

end
