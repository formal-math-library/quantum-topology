import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.AlongComp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandCobordism

/-!
# What the graph of a surgered identity cylinder covers

The graph of the surgered identity cylinder covers the framed new core and what the vertical arcs
cover along the gluing map.

## Main results

* `Canon.DecoratedSurface.BandSurgery.strandsAlong_graph`
* `Canon.DecoratedSurface.BandSurgery.strandsAlong_graph_comp`
* `Canon.DecoratedSurface.BandSurgery.couponsAlong_graph`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)
  (U : UnrolledWeightModule r)

/-- The framed new core as a link. -/
abbrev coreFramedLink : FramedLink (collarModel 2) B.manifold.carrier where
  numComponents := 1
  band _ := B.manifold.straightCore B.coreTube
  isFramedLinkBand := (B.graph U).isFramedLinkBand

/-- The velocity of a carried arc is the image of that of the arc. -/
private theorem velocity_edge (i : Fin S.numPoints) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (B.graph U).velocity (Sum.inr i) t = mfderiv (collarModel 2) (collarModel 2) B.glue
      (S.strandBand i t).proj (S.verticalGraph.velocity (Sum.inr i) t) := by
  show mfderivWithin 𝓘(ℝ) (collarModel 2) (B.glue ∘ fun u => (S.strandBand i u).proj)
    (Icc 0 1) t (1 : ℝ) = _
  rw [mfderiv_comp_mfderivWithin t
    ((B.isLocalDiffeomorphAt_glue (B.strandBand_mem_exterior i t)).mdifferentiableAt (by simp))
    (S.verticalGraph.mdifferentiableWithinAt_edge i ht)
    (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt]
  rfl

/-- The graph covers the framed core and the vertical arcs carried by the gluing map. -/
theorem strandsAlong_graph :
    (B.graph U).strandsAlong (collarModel 2) id univ =
      ((B.coreFramedLink U).toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
        fun _ => U).1.strandsAlong (collarModel 2) id univ ∪
        S.verticalGraph.strandsAlong (collarModel 2) B.glue univ := by
  have key : ∀ i : Fin S.numPoints, ∀ t ∈ Icc (0 : ℝ) 1,
      ((S.colour i,
        ⟨id ((B.graph U).curve (Sum.inr i) t), differential (collarModel 2) (collarModel 2) id
          ((B.graph U).curve (Sum.inr i) t) ((B.graph U).band (Sum.inr i) t).2⟩,
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) id
          ((B.graph U).curve (Sum.inr i) t) ((B.graph U).velocity (Sum.inr i) t)) '' Ioi 0) :
        UnrolledWeightModule r × TangentBundle (collarModel 2) B.manifold.carrier ×
          Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) =
      (S.colour i,
        ⟨B.glue (S.strandBand i t).proj, differential (collarModel 2) (collarModel 2) B.glue
          (S.strandBand i t).proj (S.strandBand i t).2⟩,
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) B.glue
          (S.strandBand i t).proj (S.verticalGraph.velocity (Sum.inr i) t)) '' Ioi 0) :=
    fun i t ht => by
      simp only [differential, mfderiv_id, B.velocity_edge U i ht]
      rfl
  ext q
  constructor
  · rintro ⟨e | i, t, ht, -, rfl⟩
    · exact .inl ⟨.inl e, t, ht, mem_univ _, rfl⟩
    · exact .inr ⟨.inr i, t, ht, mem_univ _, key i t ht⟩
  · rintro (⟨e | i, t, ht, -, rfl⟩ | ⟨e | i, t, ht, -, rfl⟩)
    · exact ⟨.inl e, t, ht, mem_univ _, rfl⟩
    · exact Fin.elim0 i
    · exact Fin.elim0 e
    · exact ⟨.inr i, t, ht, mem_univ _, (key i t ht).symm⟩

/-- Along a map, the graph covers what the framed core covers along it and what the vertical arcs
cover along its composite with the gluing map. -/
theorem strandsAlong_graph_comp {N : Type} [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
    {g : B.manifold.carrier → N} (hg : MDifferentiable (collarModel 2) (collarModel 2) g) :
    (B.graph U).strandsAlong (collarModel 2) g univ =
      ((B.coreFramedLink U).toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
        fun _ => U).1.strandsAlong (collarModel 2) g univ ∪
      S.verticalGraph.strandsAlong (collarModel 2) (g ∘ B.glue) univ := by
  have hglue : ∀ e, ∀ t ∈ S.verticalGraph.domain e,
      MDifferentiableAt (collarModel 2) (collarModel 2) B.glue (S.verticalGraph.curve e t) :=
    fun e t ht => (B.isLocalDiffeomorphAt_glue (B.mem_exterior_of_mem_points
      (S.mem_image_verticalGraph.1 (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))))).mdifferentiableAt
        (by simp)
  refine (EmbeddedRibbonGraph.strandsAlong_comp_eq_image (T := B.graph U) (h := id) (g := g)
    fun _ _ _ _ => ⟨mdifferentiableAt_id, hg _⟩).trans ?_
  rw [B.strandsAlong_graph U, Set.image_union, ← EmbeddedRibbonGraph.strandsAlong_comp_eq_image
    (T := S.verticalGraph) fun e t ht _ => ⟨hglue e t ht, hg _⟩,
    ← EmbeddedRibbonGraph.strandsAlong_comp_eq_image fun _ _ _ _ =>
      ⟨mdifferentiableAt_id, hg _⟩]
  rfl

/-- The graph has no coupons. -/
theorem couponsAlong_graph {X : Type*} (f : B.manifold.carrier → X) :
    (B.graph U).couponsAlong f = ∅ := range_eq_empty _

end Canon.DecoratedSurface.BandSurgery

end
