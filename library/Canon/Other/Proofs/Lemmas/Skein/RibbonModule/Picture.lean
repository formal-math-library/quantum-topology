import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Pictures of unions of ribbon graphs

The image of pictures commutes with unions and compositions, and the picture of a union of
graphs is the union of the pictures.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonPicture

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The points of two pictures together. -/
lemma points_union (P Q : RibbonPicture κ Coupon I M) :
    (P.union Q).points = P.points ∪ Q.points := by
  simp only [points, ribbonSet, RibbonPicture.union, ribbons, coupons, image_union, biUnion_union]
  ac_rfl

/-- The points of the image of a picture. -/
lemma points_map (f : M → N) (P : RibbonPicture κ Coupon I M) :
    (P.map f : RibbonPicture κ Coupon J N).points = f '' P.points := by
  simp only [points, ribbonSet, map, ribbons, coupons, image_union, image_image, biUnion_image,
    image_iUnion, range_comp]
  rfl

/-- The image of a union of pictures. -/
lemma map_union (f : M → N) (P Q : RibbonPicture κ Coupon I M) :
    ((P.union Q).map f : RibbonPicture κ Coupon J N) = (P.map f).union (Q.map f) :=
  Prod.ext (image_union ..) (image_union ..)

/-- The image under a composition. -/
lemma map_map {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
    [ChartedSpace H'' L] {g : L → M} {f : M → N} (P : RibbonPicture κ Coupon K L)
    (hg : MDifferentiable K I g) (hf : MDifferentiable I J f) :
    ((P.map g : RibbonPicture κ Coupon I M).map f : RibbonPicture κ Coupon J N) =
      P.map (f ∘ g) := by
  refine Prod.ext ?_ ?_
  · simp only [map, ribbons, image_image, tangentMap_comp hf hg]
    rfl
  · simp only [map, coupons, image_image]
    rfl

/-- The points of the picture of a graph are the points that it covers. -/
lemma points_ofGraph [IsManifold I ∞ M] (T : EmbeddedRibbonGraph κ Coupon I M) :
    (ofGraph T).points = T.image := by
  refine congrArg₂ (· ∪ ·) (Set.ext fun x => ?_) ?_
  · simp only [ribbonSet, ofGraph, ribbons, mem_image, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨d, ⟨e, t, ht, r, -, rfl⟩, rfl⟩
      exact ⟨e, t, ht, rfl⟩
    · rintro ⟨e, t, ht, rfl⟩
      exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩
  · simp only [coupons, ofGraph, biUnion_range]
    exact iUnion_congr fun c => (image_eq_range _ _).symm

variable [IsManifold I ∞ M]

/-- The ribbons of the picture of a graph, strand by strand. -/
lemma ribbons_ofGraph (T : EmbeddedRibbonGraph κ Coupon I M) :
    (ofGraph T).ribbons = ⋃ e, strandRibbon (T.band e) (T.domain e) (T.strandColour e) :=
  Set.ext fun _ => (mem_iUnion (s := fun e =>
    strandRibbon (T.band e) (T.domain e) (T.strandColour e))).symm

/-- The picture of a union is the union of the pictures. -/
lemma ofGraph_union (T S : EmbeddedRibbonGraph κ Coupon I M) (h : Disjoint T.image S.image) :
    ofGraph (T.union S h) = (ofGraph T).union (ofGraph S) := by
  refine Prod.ext ?_ ?_
  · refine ((ribbons_ofGraph _).trans ?_).trans
      (congrArg₂ (· ∪ ·) (ribbons_ofGraph T).symm (ribbons_ofGraph S).symm)
    simp only [EmbeddedRibbonGraph.band, EmbeddedRibbonGraph.domain,
      EmbeddedRibbonGraph.strandColour, iUnion_sum, Sum.elim_inl, Sum.elim_inr]
    dsimp only [EmbeddedRibbonGraph.union]
    simp only [← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.append_left, Fin.append_right]
    ac_rfl
  · simp only [ofGraph, RibbonPicture.union, coupons]
    dsimp only [EmbeddedRibbonGraph.union]
    rw [← finSumFinEquiv.surjective.range_comp]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    ext x
    simp only [mem_range, mem_union, Sum.exists, Sum.elim_inl, Sum.elim_inr]

end Canon.Skein.RibbonPicture

end
