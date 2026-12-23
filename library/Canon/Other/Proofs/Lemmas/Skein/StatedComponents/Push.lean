import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# Tangles of an open part of a surface

Let `U` be an open part of a surface with boundary in which two points lie on one boundary edge as
soon as they do so in the surface: for instance a part that contains every boundary edge it meets,
like a union of components, or one that meets each edge in an interval. A tangle over `U` is a tangle over the surface, and
families of framed points over `U` form a tangle when they do so over the surface.

## Main definitions

* `Canon.Skein.IsEdgeSaturated`: the part contains every boundary edge it meets;
* `Canon.Skein.IsEdgeReflecting`: two points of the part on one edge of the surface are on one
  edge of the part;
* `Canon.Skein.opensFramed`: framed points of `U × ℝ` as framed points of `F × ℝ`;
* `Canon.Skein.StatedTangle.pushOpens`: a stated tangle over `U` as one over `F`.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {U : Opens F}

variable (U) in
/-- A framed point over an open part of a surface as a framed point over the surface. -/
def opensFramed (q : FramedPoint U) : FramedPoint F :=
  ⟨((q.proj.1 : F), q.proj.2), q.vector⟩

lemma opensFramed_injective : Injective (opensFramed U) := fun _ _ h =>
  framedPoint_ext
    (Prod.ext (Subtype.ext (congrArg (fun z : FramedPoint F => z.proj.1) h))
      (congrArg (fun z : FramedPoint F => z.proj.2) h :))
    (congrArg (fun z : FramedPoint F => z.vector) h :)

/-- A framed point over the part is one of the surface over it. -/
lemma mem_range_opensFramed_iff {z : FramedPoint F} :
    z ∈ range (opensFramed U) ↔ z.proj.1 ∈ U :=
  ⟨by rintro ⟨q, rfl⟩; exact q.proj.1.2,
    fun h => ⟨⟨(⟨z.proj.1, h⟩, z.proj.2), z.vector⟩, rfl⟩⟩

lemma opensFramed_heightMap (a b : ℝ) (q : FramedPoint U) :
    opensFramed U (heightMap a b q) = heightMap a b (opensFramed U q) := rfl

lemma mfderiv_opensThick (x : U × ℝ) :
    mfderiv thickeningModel thickeningModel (Prod.map (Subtype.val : U → F) id) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by
  rw [mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    mdifferentiableAt_id, mfderiv_id, mfderiv_subtypeVal_opens]
  rfl

lemma tangentMap_opensThick :
    tangentMap thickeningModel thickeningModel (Prod.map (Subtype.val : U → F) id) =
      opensFramed U := funext fun q =>
  framedPoint_ext rfl (DFunLike.congr_fun (mfderiv_opensThick q.proj) q.2)

lemma arcVelocity_opensThick {γ : ℝ → U × ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t) (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => (((γ u).1 : F), (γ u).2)) t = arcVelocity γ t := by
  show mfderivWithin 𝓘(ℝ) thickeningModel (Prod.map (Subtype.val : U → F) id ∘ γ) (Icc 0 1) t
    (1 : ℝ) = _
  rw [mfderiv_comp_mfderivWithin t
    (((contMDiff_subtype_val (n := ∞)).prodMap contMDiff_id).mdifferentiableAt (by simp)) hγ
    ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
  exact DFunLike.congr_fun (mfderiv_opensThick (γ t))
      (mfderivWithin 𝓘(ℝ) thickeningModel γ (Icc 0 1) t (1 : ℝ))

/-- Points of the part on one boundary edge of the part are on one boundary edge of the surface. -/
lemma SameBoundaryEdge.val {x y : U} (h : SameBoundaryEdge x y) :
    SameBoundaryEdge (x : F) (y : F) :=
  (isPreconnected_connectedComponentIn.image Subtype.val
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)))
    (F := (𝓡∂ 2).boundary F) (image_subset_iff.2 fun z hz =>
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        (connectedComponentIn_subset ((𝓡∂ 2).boundary U) x hz : z ∈ (𝓡∂ 2).boundary U))
    (mem_image_of_mem _ h)

/-- A boundary edge that meets a closed and open part lies in it. -/
lemma SameBoundaryEdge.mem_of_mem (hU : IsClosed (U : Set F)) {x y : F}
    (h : SameBoundaryEdge x y) (hx : x ∈ U) : y ∈ U :=
  isPreconnected_connectedComponentIn.subset_isClopen (t := (U : Set F)) ⟨hU, U.isOpen⟩
    ⟨x, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩), hx⟩ h

variable (U) in
/-- An open part of a surface contains every boundary edge that it meets. -/
def IsEdgeSaturated : Prop := ∀ ⦃x y : F⦄, SameBoundaryEdge x y → x ∈ U → y ∈ U

variable (U) in
/-- Points of an open part that are on one boundary edge of the surface are on one boundary edge
of the part. -/
def IsEdgeReflecting : Prop := ∀ ⦃x y : U⦄, SameBoundaryEdge (x : F) y → SameBoundaryEdge x y

/-- A part that contains the edges it meets reflects boundary edges. -/
lemma IsEdgeSaturated.isEdgeReflecting (hU : IsEdgeSaturated U) : IsEdgeReflecting U := by
  intro x y h
  have hsub : connectedComponentIn ((𝓡∂ 2).boundary F) (x : F) ⊆ range (Subtype.val : U → F) :=
    fun z hz => ⟨⟨z, hU hz x.2⟩, rfl⟩
  have hpre : IsPreconnected
      ((Subtype.val : U → F) ⁻¹' connectedComponentIn ((𝓡∂ 2).boundary F) (x : F)) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    refine Eq.mpr (congrArg IsPreconnected (image_preimage_eq_of_subset hsub)) ?_
    exact isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponentIn (F := (𝓡∂ 2).boundary U)
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩))
    (fun z hz => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
      (connectedComponentIn_subset ((𝓡∂ 2).boundary F) (x : F) hz : (z : F) ∈ (𝓡∂ 2).boundary F)) h

/-- A closed and open part reflects boundary edges. -/
lemma isEdgeReflecting_of_isClosed (hU : IsClosed (U : Set F)) : IsEdgeReflecting U :=
  IsEdgeSaturated.isEdgeReflecting fun _ _ h hx => h.mem_of_mem hU hx

/-- In a part that reflects boundary edges, two points are on one edge exactly when they are on
one edge of the surface. -/
lemma sameBoundaryEdge_val_iff (hU : IsEdgeReflecting U) {x y : U} :
    SameBoundaryEdge (x : F) (y : F) ↔ SameBoundaryEdge x y :=
  ⟨@hU x y, SameBoundaryEdge.val⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

lemma contMDiff_opensFramed :
    ContMDiff thickeningModel.tangent thickeningModel.tangent ∞ (opensFramed U) :=
  tangentMap_opensThick (U := U) ▸
    ((contMDiff_subtype_val (n := ∞)).prodMap contMDiff_id).contMDiff_tangentMap (by simp)

section Band

variable {n m : ℕ} {loop : Fin n → ℝ → FramedPoint U} {arc : Fin m → ℝ → FramedPoint U}

/-- Families of framed points over a part that reflects boundary edges form a tangle band
exactly when they are smooth and their images over the surface form one. -/
theorem isTangleBand_opensFramed_iff (hU : IsEdgeReflecting U)
    (hl : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i))
    (ha : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1)) :
    IsTangleBand (fun i t => opensFramed U (loop i t)) (fun i t => opensFramed U (arc i t)) ↔
      IsTangleBand loop arc := by
  have hinj : Injective (Prod.map (Subtype.val : U → F) (id : ℝ → ℝ)) :=
    Subtype.val_injective.prodMap injective_id
  have himm : ∀ x : U × ℝ, Injective (mfderiv thickeningModel thickeningModel
      (Prod.map (Subtype.val : U → F) (id : ℝ → ℝ)) x) := fun x => by
    rw [mfderiv_opensThick]
    exact injective_id
  have hsm : ContMDiff thickeningModel thickeningModel ∞
      (Prod.map (Subtype.val : U → F) (id : ℝ → ℝ)) :=
    (contMDiff_subtype_val (n := ∞)).prodMap (contMDiff_id (I := 𝓘(ℝ, ℝ)))
  have hmem : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (opensFramed U (arc i u)).proj) t =
        arcVelocity (fun u => (arc i u).proj) t := fun i t ht =>
    arcVelocity_opensThick (((Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : U × ℝ → Type _)).comp_contMDiffOn (ha i) t
        ht).mdifferentiableWithinAt (by simp)) ht
  constructor
  · intro h
    refine ⟨?_, ha, fun i j s hs t ht e => h.injective i j s hs t ht
        (congrArg (Prod.map (Subtype.val : U → F) id) e :),
      fun i j s t ht e => h.disjoint i j s t ht
        (congrArg (Prod.map (Subtype.val : U → F) id) e :),
      h.loop_height, h.arc_height,
      fun i t => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 (h.loop_interior i t),
      fun i t ht => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 (h.arc_interior i t ht),
      fun i b => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (h.end_boundary i b),
      fun i b => hvel i _ (hmem b) ▸ h.transverse i b,
      fun i t ht => hvel i t ht ▸ h.independent i t ht, h.vertical,
      fun p q hpq he => h.heights_ne p q hpq ((sameBoundaryEdge_val_iff hU).2 he)⟩
    refine IsFramedLinkBand.of_map hl hsm hinj himm ?_
    rw [tangentMap_opensThick]
    exact h.loops
  · intro h
    refine ⟨?_, fun i => contMDiff_opensFramed.comp_contMDiffOn (ha i),
      fun i j s hs t ht e => h.injective i j s hs t ht (hinj e),
      fun i j s t ht e => h.disjoint i j s t ht (hinj e),
      h.loop_height, h.arc_height,
      fun i t => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (h.loop_interior i t),
      fun i t ht => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (h.arc_interior i t ht),
      fun i b => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (h.end_boundary i b),
      fun i b => (hvel i _ (hmem b)).symm ▸ h.transverse i b,
      fun i t ht => (hvel i t ht).symm ▸ h.independent i t ht, h.vertical,
      fun p q hpq he => h.heights_ne p q hpq ((sameBoundaryEdge_val_iff hU).1 he)⟩
    simpa only [tangentMap_opensThick] using h.loops.map hsm hinj himm

end Band

/-- A tangle over a part that reflects boundary edges, as a tangle over the surface. -/
@[reducible] def Tangle.pushOpens (hU : IsEdgeReflecting U) (T : Tangle U) : Tangle F where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop i t := opensFramed U (T.loop i t)
  arc i t := opensFramed U (T.arc i t)
  isTangleBand := (isTangleBand_opensFramed_iff hU T.isTangleBand.loops.smooth
    T.isTangleBand.smooth).2 T.isTangleBand

lemma Tangle.support_pushOpens (hU : IsEdgeReflecting U) (T : Tangle U) :
    (T.pushOpens hU).support = opensFramed U '' T.support := by
  simp only [Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
  rfl

/-- A stated tangle over a part that reflects boundary edges, as a stated tangle over the
surface. -/
@[reducible] def StatedTangle.pushOpens (hU : IsEdgeReflecting U) (α : StatedTangle U) :
    StatedTangle F :=
  ⟨α.toTangle.pushOpens hU, α.state⟩

variable (U) in
/-- A signed point over an open part as one over the surface. -/
def opensEnd (q : (U × ℝ) × ℤˣ) : (F × ℝ) × ℤˣ := (((q.1.1 : F), q.1.2), q.2)

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma opensEnd_injective : Injective (opensEnd U) :=
  (Subtype.val_injective.prodMap injective_id).prodMap injective_id

lemma StatedTangle.statedEnds_pushOpens (hU : IsEdgeReflecting U) (α : StatedTangle U) :
    (α.pushOpens hU).statedEnds = opensEnd U '' α.statedEnds :=
  range_comp (opensEnd U) fun p : α.End => ((α.endPoint p).proj, α.state p)

/-- Isotopic tangles over a part that reflects boundary edges are isotopic over the surface. -/
lemma StatedTangle.IsIsotopic.pushOpens (hU : IsEdgeReflecting U) {α β : StatedTangle U}
    (h : α.IsIsotopic β) : (α.pushOpens hU).IsIsotopic (β.pushOpens hU) := by
  induction h with
  | rel x y h =>
    obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hs⟩ := h
    exact .rel _ _ ⟨e, r, ⟨e', r', fun i p => opensFramed U (Φ i p),
      fun i p => opensFramed U (Ψ i p), fun i => contMDiff_opensFramed.comp (hΦ i),
      fun i => contMDiff_opensFramed.comp_contMDiffOn (hΨ i),
      fun s => (isTangleBand_opensFramed_iff hU (hb s).loops.smooth (hb s).smooth).2 (hb s),
      fun i t => congrArg _ (h0 i t), fun i t ht => congrArg _ (h0' i t ht),
      fun i t => congrArg _ (h1 i t), fun i t ht => congrArg _ (h1' i t ht)⟩, hs⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

lemma StatedTangle.pushOpens_stack (hU : IsEdgeReflecting U) (α β : StatedTangle U) :
    (α.stack β).pushOpens hU = (α.pushOpens hU).stack (β.pushOpens hU) := by
  have h : ∀ {n m : ℕ} (f : Fin n → ℝ → FramedPoint U) (g : Fin m → ℝ → FramedPoint U),
      (fun i t => opensFramed U (Fin.append (fun i t => heightMap (1/2) (1/2) (f i t))
        (fun i t => heightMap (1/2) 0 (g i t)) i t)) =
      Fin.append (fun i t => heightMap (1/2) (1/2) (opensFramed U (f i t)))
        fun i t => heightMap (1/2) 0 (opensFramed U (g i t)) := by
    intro n m f g
    funext i t
    induction i using Fin.addCases <;> simp [opensFramed_heightMap]
  simp only [StatedTangle.pushOpens, StatedTangle.stack, Tangle.pushOpens]
  congr 2
  · exact h _ _
  · exact h _ _

lemma StatedTangle.pushOpens_empty (hU : IsEdgeReflecting U) :
    (StatedTangle.empty U).pushOpens hU = StatedTangle.empty F := by
  simp only [StatedTangle.pushOpens, StatedTangle.empty, Tangle.pushOpens, Tangle.empty]
  congr 2 <;> exact funext fun i => i.elim0

end Canon.Skein

end
