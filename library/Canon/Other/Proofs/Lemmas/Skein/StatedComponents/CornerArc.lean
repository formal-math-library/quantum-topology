import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.MarkedPart
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# Corner arcs and Müller diagrams on a closed and open part

Corner arcs lie on one side of a decomposition of a marked surface into closed and open parts,
and so do the homotopies between arcs. So bad arcs, the arcs parallel to corner arcs and Müller's
diagrams are read off the parts.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} {W : Opens S.carrier} {hW : IsClosed (W : Set S.carrier)}

/-- A point of a thickened part, with a vector, in the thickened surface. -/
private def partFramedPoint (w : (W × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (S.carrier × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (((w.1.1 : S.carrier), w.1.2), w.2)

/-- A signed point of a thickened part in the thickened surface. -/
private def partSignedPoint (w : (W × ℝ) × ℤˣ) : (S.carrier × ℝ) × ℤˣ :=
  (((w.1.1 : S.carrier), w.1.2), w.2)

private lemma partFramedPoint_injective : Injective (partFramedPoint (W := W)) := fun _ _ e =>
  Prod.ext (Prod.ext (Subtype.ext (congrArg (fun v => v.1.1) e)) (congrArg (fun v => v.1.2) e :))
    (congrArg Prod.snd e :)

private lemma partSignedPoint_injective : Injective (partSignedPoint (W := W)) := fun _ _ e =>
  Prod.ext (Prod.ext (Subtype.ext (congrArg (fun v => v.1.1) e)) (congrArg (fun v => v.1.2) e :))
    (congrArg Prod.snd e :)

private lemma image_framedPointInSurface_pushPart
    (A : StatedTangle (S.restrictClopen W hW).punctured) :
    framedPointInSurface S '' (A.pushPart hW).support =
      partFramedPoint '' (framedPointInSurface (S.restrictClopen W hW) '' A.support) := by
  rw [Tangle.support_pushOpens (isEdgeReflecting_of_isClosed
      (MarkedSurface.isClosed_puncturedPart hW)), StatedTangle.support_map,
    image_image, image_image, image_image]
  refine image_congr fun q _ => Prod.ext rfl ?_
  exact vector_framedMap_puncturedPart hW q

private lemma image_statedEnds_pushPart (A : StatedTangle (S.restrictClopen W hW).punctured) :
    (fun e : (S.punctured × ℝ) × ℤˣ => (((e.1.1 : S.carrier), e.1.2), e.2)) ''
        (A.pushPart hW).statedEnds =
      partSignedPoint '' ((fun e : ((S.restrictClopen W hW).punctured × ℝ) × ℤˣ =>
        (((e.1.1 : W), e.1.2), e.2)) '' A.statedEnds) := by
  rw [StatedTangle.statedEnds_pushOpens
      (isEdgeReflecting_of_isClosed (MarkedSurface.isClosed_puncturedPart hW)),
    StatedTangle.statedEnds_map, image_image, image_image, image_image]
  rfl

/-- A corner arc of a part is one of the surface. -/
theorem IsCornerArc.pushPart {p : W} {ε ε' : ℤˣ}
    {A : StatedTangle (S.restrictClopen W hW).punctured}
    (h : IsCornerArc (S.restrictClopen W hW) p ε ε' A) :
    IsCornerArc S (p : S.carrier) ε ε' (A.pushPart hW) := by
  obtain ⟨hp, ψ, hψ, h0, hone, hs, he⟩ := h
  refine ⟨(MarkedSurface.mem_marked_restrictClopen hW).1 hp, Subtype.val ∘ ψ, hψ.pushOpens,
    congrArg Subtype.val h0,
    fun x hx => congrArg Subtype.val (hone x ((MarkedSurface.mem_marked_restrictClopen hW).2 hx)),
    ?_, ?_⟩
  · rw [image_framedPointInSurface_pushPart, hs, image_image]
    rfl
  · rw [image_statedEnds_pushPart, he, image_insert_eq, image_singleton]
    rfl

/-- A corner arc lies on the side of its marked point. -/
theorem IsCornerArc.mem_iff (hW : IsClosed (W : Set S.carrier)) {p : S.carrier} {ε ε' : ℤˣ}
    {α : StatedTangle S.punctured} (h : IsCornerArc S p ε ε' α) {z : FramedPoint S.punctured}
    (hz : z ∈ α.support) : (z.proj.1 : S.carrier) ∈ W ↔ p ∈ W := by
  obtain ⟨-, ψ, hψ, h0, -, hs, -⟩ := h
  obtain ⟨q, -, hq⟩ := hs ▸ mem_image_of_mem (framedPointInSurface S) hz
  have hq' : ψ (halfPlanePoint q) = (z.proj.1 : S.carrier) := congrArg (fun v => v.1.1) hq
  have hc := isPreconnected_range hψ.1.continuous
  rw [← hq', ← h0]
  exact ⟨fun h => hc.subset_isClopen ⟨hW, W.isOpen⟩ ⟨_, mem_range_self _, h⟩ (mem_range_self _),
    fun h => hc.subset_isClopen ⟨hW, W.isOpen⟩ ⟨_, mem_range_self _, h⟩ (mem_range_self _)⟩

/-- The part of a corner arc at a point of a part is a corner arc of the part. -/
theorem IsCornerArc.part {p : S.carrier} {ε ε' : ℤˣ} {α : StatedTangle S.punctured}
    (h : IsCornerArc S p ε ε' α) (hp : p ∈ W)
    {A : StatedTangle (S.restrictClopen W hW).punctured}
    (hA : IsOpensPart α (A.map (S.puncturedPartDiffeomorph W hW))) :
    IsCornerArc (S.restrictClopen W hW) ⟨p, hp⟩ ε ε' A := by
  have hall : ∀ z ∈ α.support, z.proj.1 ∈ S.puncturedPart W := fun z hz =>
    (h.mem_iff hW hz).2 hp
  have hsupp : (A.pushPart hW).support = α.support := by
    rw [Tangle.support_pushOpens
        (isEdgeReflecting_of_isClosed (MarkedSurface.isClosed_puncturedPart hW)), hA.1]
    exact image_preimage_eq_of_subset fun z hz => mem_range_opensFramed_iff.2 (hall z hz)
  have hends : (A.pushPart hW).statedEnds = α.statedEnds := by
    rw [StatedTangle.statedEnds_pushOpens
        (isEdgeReflecting_of_isClosed (MarkedSurface.isClosed_puncturedPart hW)), hA.2]
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨((⟨(α.endPoint q).proj.1, hall _ (α.endPoint_mem_support q)⟩,
      (α.endPoint q).proj.2), α.state q), rfl⟩
  obtain ⟨hm, ψ, hψ, h0, hone, hs, he⟩ := h
  rcases hψ.part hW with ⟨ψ', rfl, hψ'⟩ | hno
  · refine ⟨(MarkedSurface.mem_marked_restrictClopen hW).2 hm, ψ', hψ', Subtype.ext h0,
      fun x hx => Subtype.ext (hone x ((MarkedSurface.mem_marked_restrictClopen hW).1 hx)),
      partFramedPoint_injective.image_injective ?_, partSignedPoint_injective.image_injective ?_⟩
    · rw [← image_framedPointInSurface_pushPart, hsupp, hs]
      simp only [image_image]
      rfl
    · rw [← image_statedEnds_pushPart, hends, he, image_insert_eq, image_singleton]
      rfl
  · exact absurd (h0 ▸ hp) (hno _)

/-- A bad arc of a part is one of the surface. -/
theorem IsBadArc.pushPart {A : StatedTangle (S.restrictClopen W hW).punctured}
    (h : IsBadArc (S.restrictClopen W hW) A) : IsBadArc S (A.pushPart hW) := by
  obtain ⟨⟨p, hp⟩, hn⟩ := h
  exact ⟨⟨_, hp.pushPart⟩, fun i hi => hn i (((isMarkedPart_pushPart A).isTrivialArc_iff i).1 hi)⟩

/-- The part of a bad arc at a point of a part is a bad arc of the part. -/
theorem IsBadArc.part {α : StatedTangle S.punctured}
    {A : StatedTangle (S.restrictClopen W hW).punctured} {σ : Fin A.numLoops → Fin α.numLoops}
    {τ : Fin A.numArcs → Fin α.numArcs} (hA : IsMarkedPart hW α A σ τ)
    (hA' : IsOpensPart α (A.map (S.puncturedPartDiffeomorph W hW))) {p : S.carrier}
    (hc : IsCornerArc S p (-1) 1 α) (hn : ∀ i, ¬α.toTangle.IsTrivialArc i) (hp : p ∈ W) :
    IsBadArc (S.restrictClopen W hW) A :=
  ⟨⟨_, hc.part hp hA'⟩, fun k hk => hn _ ((hA.isTrivialArc_iff k).2 hk)⟩

/-- An arc parallel to a corner arc lies on the side of the corner. -/
theorem Tangle.IsParallelToCorner.mem_iff (hW : IsClosed (W : Set S.carrier))
    {T : Tangle S.punctured} {i : Fin T.numArcs} {p : S.carrier}
    (h : T.IsParallelToCorner i p) : ((T.arc i 0).proj.1 : S.carrier) ∈ W ↔ p ∈ W := by
  obtain ⟨ε, ε', β, j, hβ, r, H, hH, h0, h1, -⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu : (if r then 1 - (0 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases r <;> simp
  rw [← hβ.mem_iff hW (z := β.arc j (if r then 1 - (0 : ℝ) else 0))
    (.inr (mem_iUnion.2 ⟨j, _, hu, rfl⟩)), ← h0 0 h01, ← h1 0 h01]
  have hc := ((((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image H hH).image
    Subtype.val continuous_subtype_val.continuousOn)
  exact ⟨fun h => hc.subset_isClopen ⟨hW, W.isOpen⟩
      ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (mk_mem_prod h01 h01)), h⟩
      (mem_image_of_mem _ (mem_image_of_mem _ (mk_mem_prod h11 h01))),
    fun h => hc.subset_isClopen ⟨hW, W.isOpen⟩
      ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (mk_mem_prod h11 h01)), h⟩
      (mem_image_of_mem _ (mem_image_of_mem _ (mk_mem_prod h01 h01)))⟩

namespace IsMarkedPart

variable {α β : StatedTangle S.punctured} {A B : StatedTangle (S.restrictClopen W hW).punctured}
  {σ : Fin A.numLoops → Fin α.numLoops} {τ : Fin A.numArcs → Fin α.numArcs}
  {σ' : Fin B.numLoops → Fin β.numLoops} {τ' : Fin B.numArcs → Fin β.numArcs}
  (h : IsMarkedPart hW α A σ τ)
include h

/-- Arcs over a part are homotopic in the part exactly when they are in the surface. -/
lemma areHomotopicArcs_iff (h' : IsMarkedPart hW β B σ' τ') (k : Fin A.numArcs)
    (l : Fin B.numArcs) :
    α.toTangle.AreHomotopicArcs (τ k) β.toTangle (τ' l) ↔
      A.toTangle.AreHomotopicArcs k B.toTangle l := by
  have hinj := (MarkedSurface.isEmbedding_partPoint hW (S := S)).injective
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu : ∀ (r : Bool), ∀ t ∈ Icc (0 : ℝ) 1, (if r then 1 - t else t) ∈ Icc (0 : ℝ) 1 :=
    fun r t ht => by cases r <;> simp [ht.1, ht.2]
  constructor
  · rintro ⟨r, H, hH, h0, h1, hb⟩
    obtain ⟨H', hH', hl⟩ := MarkedSurface.exists_partPoint_lift hW
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected hH
      (mk_mem_prod h01 h01) (by rw [h0 0 h01]; exact h.arc_mem k h01)
    refine ⟨r, H', hH', fun t ht => hinj ?_, fun t ht => hinj ?_, fun b s hs =>
      (MarkedSurface.isBoundaryPoint_partPoint_iff hW _).1 ?_⟩
    · rw [hl _ (mk_mem_prod h01 ht), h0 t ht, h.arc_point k t ht]
    · rw [hl _ (mk_mem_prod h11 ht), h1 t ht, h'.arc_point l _ (hu r t ht)]
    · rw [hl _ (mk_mem_prod hs (endTime_mem b))]
      exact hb b s hs
  · rintro ⟨r, H, hH, h0, h1, hb⟩
    exact ⟨r, fun q => S.partPoint W hW (H q),
      (MarkedSurface.isEmbedding_partPoint hW).continuous.comp_continuousOn hH,
      fun t ht => (congrArg _ (h0 t ht)).trans (h.arc_point k t ht).symm,
      fun t ht => (congrArg _ (h1 t ht)).trans (h'.arc_point l _ (hu r t ht)).symm,
      fun b s hs => (MarkedSurface.isBoundaryPoint_partPoint_iff hW _).2 (hb b s hs)⟩

/-- An arc of the part is parallel to a corner exactly when the arc it comes from is. -/
lemma isParallelToCorner_iff (k : Fin A.numArcs) (p : S.carrier) :
    α.toTangle.IsParallelToCorner (τ k) p ↔
      ∃ hp : p ∈ W, A.toTangle.IsParallelToCorner k (⟨p, hp⟩ : W) := by
  constructor
  · intro hk
    have hp : p ∈ W := (hk.mem_iff hW).1 (h.arc_mem k (left_mem_Icc.2 zero_le_one))
    obtain ⟨ε, ε', γ, j, hγ, hj⟩ := hk
    obtain ⟨C, σ', τ', hC, hC'⟩ := exists_isMarkedPart hW γ
    obtain ⟨l, rfl⟩ := hC.mem_range_arc j 0 (left_mem_Icc.2 zero_le_one)
      ((hγ.mem_iff hW (z := γ.arc j 0)
        (.inr (mem_iUnion.2 ⟨j, 0, left_mem_Icc.2 zero_le_one, rfl⟩))).2 hp)
    exact ⟨hp, ε, ε', C, l, hγ.part hp hC', (h.areHomotopicArcs_iff hC k l).1 hj⟩
  · rintro ⟨hp, ε, ε', C, l, hC, hl⟩
    exact ⟨ε, ε', C.pushPart hW, l, hC.pushPart,
      (h.areHomotopicArcs_iff (isMarkedPart_pushPart C) k l).2 hl⟩

/-- The part of a Müller diagram is one. -/
theorem isMullerDiagram (hα : α.IsMullerDiagram) : A.IsMullerDiagram := by
  obtain ⟨hs, ho, hplus, hcorner⟩ := hα
  refine ⟨h.isSimple hs, h.isPositivelyOrdered ho, fun k hk b => ?_, fun p => ?_⟩
  · rw [h.state_eq]
    refine hplus _ (fun q hq => ?_) b
    obtain ⟨hq', hq⟩ := (h.isParallelToCorner_iff k q).1 hq
    exact hk _ hq
  · obtain ⟨ε, hε⟩ := hcorner (p : S.carrier)
    refine ⟨ε, fun k hk b => ?_⟩
    rw [h.state_eq]
    exact hε _ ((h.isParallelToCorner_iff k _).2 ⟨p.2, hk⟩) b

end IsMarkedPart

/-- A tangle whose parts are Müller diagrams is one. -/
theorem isMullerDiagram_union {W' : Opens S.carrier} {hW' : IsClosed (W' : Set S.carrier)}
    (hWW' : IsCompl (W : Set S.carrier) W') {α : StatedTangle S.punctured}
    {A : StatedTangle (S.restrictClopen W hW).punctured}
    {σ : Fin A.numLoops → Fin α.numLoops} {τ : Fin A.numArcs → Fin α.numArcs}
    {B : StatedTangle (S.restrictClopen W' hW').punctured}
    {σ' : Fin B.numLoops → Fin α.numLoops} {τ' : Fin B.numArcs → Fin α.numArcs}
    (h : IsMarkedPart hW α A σ τ) (h' : IsMarkedPart hW' α B σ' τ')
    (hA : A.IsMullerDiagram) (hB : B.IsMullerDiagram) : α.IsMullerDiagram := by
  obtain ⟨hAs, hAo, hAp, hAc⟩ := hA
  obtain ⟨hBs, hBo, hBp, hBc⟩ := hB
  refine ⟨isSimple_union hWW' h h' hAs hBs, isPositivelyOrdered_union hWW' h h' hAo hBo,
    fun i hi b => ?_, fun p => ?_⟩
  · rcases mem_range_arc_union hWW' h h' i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← h.state_eq]
      exact hAp k (fun q hq => hi _ ((h.isParallelToCorner_iff k _).2 ⟨q.2, hq⟩)) b
    · rw [← h'.state_eq]
      exact hBp k (fun q hq => hi _ ((h'.isParallelToCorner_iff k _).2 ⟨q.2, hq⟩)) b
  · rcases hWW'.sup_eq_top.ge (mem_univ p) with hp | hp
    · obtain ⟨ε, hε⟩ := hAc ⟨p, hp⟩
      refine ⟨ε, fun i hi b => ?_⟩
      obtain ⟨k, rfl⟩ := h.mem_range_arc i 0 (left_mem_Icc.2 zero_le_one) ((hi.mem_iff hW).2 hp)
      rw [← h.state_eq]
      exact hε k ((h.isParallelToCorner_iff k p).1 hi).2 b
    · obtain ⟨ε, hε⟩ := hBc ⟨p, hp⟩
      refine ⟨ε, fun i hi b => ?_⟩
      obtain ⟨k, rfl⟩ := h'.mem_range_arc i 0 (left_mem_Icc.2 zero_le_one) ((hi.mem_iff hW').2 hp)
      rw [← h'.state_eq]
      exact hε k ((h'.isParallelToCorner_iff k p).1 hi).2 b

end Canon.Skein

end
