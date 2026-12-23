import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.Spots
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FanArcs
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FacePieces
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.NormalSystem

/-!
# The spots along the strands of a normal diagram

In side coordinates each spot of the colouring of a normal diagram is an end of a segment, lying
over a point of the shadow on the edge of its side. The spots over one strand of the diagram are
those met by walking along segments and across edges from any of them, so a loop is one closed
strand of the colouring and each arc reaches a boundary side; on each side the strand has as many
spots as its shadow has points on the edge.

## Main definitions

* `Canon.SurfaceGluing.SideCoordinates.spotPoint`

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_strandLabel`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

open Skein TriangleGluing

variable {S : MarkedSurface}

/-- The shadow of a strand. -/
private abbrev strandSet (α : Tangle S.punctured) (s : Fin α.numLoops ⊕ Fin α.numArcs) :
    Set S.punctured :=
  strandPos α s '' times s

/-- The shadow of a strand is closed. -/
private lemma isClosed_strandSet (α : Tangle S.punctured)
    (s : Fin α.numLoops ⊕ Fin α.numArcs) : IsClosed (strandSet α s) := by
  rcases s with i | i
  · have hp : Function.Periodic (strandPos α (.inl i)) 1 := fun t =>
      congrArg (fun z : FramedPoint S.punctured => z.proj.1) (α.isTangleBand.loops.periodic i t)
    rw [strandSet, show times (Sum.inl i : Fin α.numLoops ⊕ Fin α.numArcs) = univ from rfl,
      image_univ, ← hp.image_Icc one_pos 0]
    exact (isCompact_Icc.image_of_continuousOn
      ((contMDiffOn_strandPos (T := α) (.inl i)).continuousOn.mono (subset_univ _))).isClosed
  · exact (isCompact_Icc.image_of_continuousOn
        (contMDiffOn_strandPos (T := α) (.inr i)).continuousOn).isClosed

/-- A connected part of the shadow of an embedded diagram lies on one strand. -/
lemma Skein.Tangle.IsEmbeddedDiagram.subset_strandPos_image {α : Tangle S.punctured}
    (hd : α.IsEmbeddedDiagram) {K : Set S.punctured} (hK : IsPreconnected K)
    (hsub : K ⊆ Prod.fst '' α.image) {s : Fin α.numLoops ⊕ Fin α.numArcs} {x : S.punctured}
    (hx : x ∈ K) (hxs : x ∈ strandPos α s '' times s) : K ⊆ strandPos α s '' times s := by
  intro y hy
  by_contra hys
  obtain ⟨r, t, ht, hr⟩ := Tangle.mem_fst_image_iff.1 (hsub hy)
  set C := ⋃ r ∈ ({s}ᶜ : Set (Fin α.numLoops ⊕ Fin α.numArcs)), strandSet α r
  have hcov : K ⊆ strandSet α s ∪ C := fun z hz => by
    obtain ⟨r, t, ht, hr⟩ := Tangle.mem_fst_image_iff.1 (hsub hz)
    by_cases hrs : r = s
    · exact .inl (hrs ▸ ⟨t, ht, hr⟩)
    · exact .inr (mem_iUnion₂.2 ⟨r, hrs, t, ht, hr⟩)
  obtain ⟨z, -, ⟨a, ha, rfl⟩, hz⟩ := isPreconnected_closed_iff.1 hK _ C (isClosed_strandSet α s)
    ((toFinite _).isClosed_biUnion fun r _ => isClosed_strandSet α r) hcov ⟨x, hx, hxs⟩
    ⟨y, hy, mem_iUnion₂.2 ⟨r, fun e => hys (e ▸ ⟨t, ht, hr⟩), t, ht, hr⟩⟩
  obtain ⟨r', hr', b, hb, e⟩ := mem_iUnion₂.1 hz
  exact hr' (hd.eq_of_strandPos_eq hb ha e).1

namespace SurfaceGluing

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

namespace SideCoordinates

variable (P : SideCoordinates G T Tp π β c)

/-- Places with one side and one number hold one end. -/
lemma endAt_congr {l l' : Fin T.numFaces × Fin 3} (h : l = l') {p : Fin (sideCount c l)}
    {p' : Fin (sideCount c l')} (hp : (p : ℕ) = p') : P.endAt l p = P.endAt l' p' := by
  subst h
  rw [Fin.ext hp]

/-- The end at a spot, spots being counted from the other end of the side. -/
def spotEnd (q : Spot c) : Σ k, (β k).End :=
  P.endAt q.1 ⟨sideCount c q.1 - 1 - q.2, by have := q.2.2; simp only [sideCount]; omega⟩

/-- The point of the surface under an end of a segment. -/
def shadowOfEnd (e : Σ k, (β k).End) : S.punctured := G.proj e.1 ((β e.1).endPoint e.2).proj.1

/-- The shadow of the segment of an end. -/
private def shadowOfSegment (e : Σ k, (β k).End) : Set S.punctured :=
  (fun u => G.proj e.1 ((β e.1).arc e.2.1 u).proj.1) '' Icc 0 1

/-- The point of the surface under a spot. -/
def spotPoint (q : Spot c) : S.punctured := shadowOfEnd (P.spotEnd q)

lemma spotEnd_injective : Injective P.spotEnd := fun q r h => by
  obtain ⟨h₁, h₂⟩ := P.endAt_inj h
  refine Spot.ext h₁ ?_
  have := q.2.2
  have := r.2.2
  have : c q.1 + c (prevSide q.1) = c r.1 + c (prevSide r.1) := by rw [h₁]
  simp only [sideCount] at h₂
  omega

/-- The segment of a spot leads to the spot at its other end. -/
lemma spotEnd_otherEnd (q : Spot c) : P.spotEnd (otherEnd c q) = flipEnd (P.spotEnd q) := by
  obtain ⟨⟨⟨k, j⟩, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  have hj := j.2
  have hs := sideCount_nextSide (c := c) k
  have h₀ : P.spotEnd (strandEnd c (⟨k, j⟩, false)) = P.lowEnd k hj :=
    P.endAt_congr rfl (by simp only [strandEnd, cond_false, sideCount]; omega)
  have h₁ : P.spotEnd (strandEnd c (⟨k, j⟩, true)) = flipEnd (P.lowEnd k hj) :=
    (P.endAt_congr (l' := nextSide k) (p' := ⟨sideCount c (nextSide k) - 1 - j, by omega⟩) rfl
        (by simp only [strandEnd, cond_true])).trans
      (P.flipEnd_lowEnd hj _ (by simp only; omega)).symm
  rw [otherEnd_strandEnd]
  cases b
  · rw [Bool.not_false, h₀, h₁]
  · rw [Bool.not_true, h₀, h₁, flipEnd_flipEnd]

lemma spotEnd_surjective : Surjective P.spotEnd := fun e => by
  obtain ⟨k, p, hp, h | h⟩ := P.exists_lowEnd e
  all_goals
    have h₀ : P.spotEnd (strandEnd c (⟨k, ⟨p, hp⟩⟩, false)) = P.lowEnd k hp :=
      P.endAt_congr rfl (by simp only [strandEnd, cond_false, sideCount]; omega)
  · exact ⟨_, h₀.trans h.symm⟩
  · exact ⟨otherEnd c (strandEnd c (⟨k, ⟨p, hp⟩⟩, false)),
      by rw [P.spotEnd_otherEnd, h₀, ← h, flipEnd_flipEnd]⟩

variable (hG : G.IsCompatible T Tp π)

include hG in
/-- The point of a spot is on the edge of its side. -/
lemma spotPoint_mem_edge (q : Spot c) :
    (P.spotPoint q : S.carrier) ∈ (T.edge (T.side q.1.1 q.1.2)).inner := by
  rw [← P.endEdge_endAt q.1 ⟨sideCount c q.1 - 1 - q.2, by
    have := q.2.2; simp only [sideCount]; omega⟩]
  exact (hG.1 _ _).subset ⟨_, (Tp _).endEdge_eq_iff.1 rfl, rfl⟩

variable (hcd : T.gluing.IsCornerData fun l => (c l : ℤ))

/-- Glued spots lie over one point. -/
lemma spotPoint_glueSpot (q : Spot c) : P.spotPoint (glueSpot hcd q) = P.spotPoint q := by
  by_cases h : T.gluing.glueSide q.1 = q.1
  · rw [glueSpot, if_pos h]
  set d := prevSide (T.gluing.glueSide q.1) with hd
  have hnext : T.gluing.NextCorner q.1 d := T.gluing.nextCorner_prevSide (side_glueSide q.1) h
  have hrow : sideCount c (nextSide d) = sideCount c q.1 := by
    rw [hd, nextSide_prevSide]
    exact card_spot_glueSide hcd q.1
  have := q.2.2
  have hlt : (q.2 : ℕ) < sideCount c (nextSide d) := by
    rw [hrow]
    simp only [sideCount]
    omega
  have e := P.glue q.1 d hnext ⟨sideCount c q.1 - 1 - q.2, by simp only [sideCount]; omega⟩
    ⟨q.2, hlt⟩ (by simp only [sideCount]; omega)
  have hend : P.spotEnd (glueSpot hcd q) = P.endAt (nextSide d) ⟨q.2, hlt⟩ := by
    refine P.endAt_congr (by rw [glueSpot_fst, hd, nextSide_prevSide]) ?_
    simp only [glueSpot_val hcd h, glueSpot_fst]
    rw [show sideCount c (T.gluing.glueSide q.1) = sideCount c q.1 from
      card_spot_glueSide hcd q.1]
    simp only [sideCount]
    omega
  rw [spotPoint, hend]
  exact e.symm

variable (hn : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
include hn htri hG

/-- Spots of one side lie over different points. -/
lemma eq_of_spotPoint_eq_of_fst_eq {q r : Spot c} (h : r.1 = q.1)
    (e : P.spotPoint r = P.spotPoint q) : r = q := by
  obtain ⟨l, i⟩ := q
  obtain ⟨l', i'⟩ := r
  obtain rfl : l' = l := h
  set p := P.place l' ⟨sideCount c l' - 1 - i, by have := i.2; simp only [sideCount]; omega⟩
  set p' := P.place l' ⟨sideCount c l' - 1 - i', by have := i'.2; simp only [sideCount]; omega⟩
  have hz : ∀ x : {p : (β (P.piece l'.1)).End //
      (Tp (P.piece l'.1)).endEdge (β (P.piece l'.1)) p = P.edge l'.1 l'.2},
      (((β (P.piece l'.1)).endPoint x.1).proj.1 : (G.piece (P.piece l'.1)).carrier) ∈
        ((Tp _).edge (P.edge l'.1 l'.2)).inner := fun x => (Tp _).endEdge_eq_iff.1 x.2
  have e' : ((β (P.piece l'.1)).endPoint p'.1).proj.1 = ((β (P.piece l'.1)).endPoint p.1).proj.1 :=
    injOn_proj_edge (edge_isBoundary htri) hG (P.edge l'.1 l'.2) (hz p') (hz p)
      (congrArg Subtype.val e)
  have h₁ := (hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram (P.piece l'.1)).2.2.2.2
    p'.1.1 p.1.1 _ (endTime_mem _) _ (endTime_mem _) e'
  have hb : p'.1.2 = p.1.2 := by
    have := h₁.2
    revert this
    cases p'.1.2 <;> cases p.1.2 <;> simp [endTime]
  exact P.spotEnd_injective (congrArg (Sigma.mk _) (Prod.ext h₁.1 hb))

/-- Two spots lie over one point only if they are glued. -/
lemma eq_or_eq_glueSpot_of_spotPoint_eq {q r : Spot c} (e : P.spotPoint r = P.spotPoint q) :
    r = q ∨ r = glueSpot hcd q := by
  have hedge : T.gluing.side r.1.1 r.1.2 = T.gluing.side q.1.1 q.1.2 := by
    by_contra hne
    exact Set.disjoint_left.1 (T.edge_disjoint hne) (e ▸ P.spotPoint_mem_edge hG r)
      (P.spotPoint_mem_edge hG q)
  rcases eq_or_ne r.1 q.1 with h | h
  · exact .inl (P.eq_of_spotPoint_eq_of_fst_eq hG hn htri h e)
  · refine .inr (P.eq_of_spotPoint_eq_of_fst_eq hG hn htri ?_
      (e.trans (P.spotPoint_glueSpot hcd q).symm))
    rw [glueSpot_fst, glueSide_eq_of_side_eq h hedge]

/-- A point of the shadow on an edge is the point of a spot. -/
lemma exists_spotPoint_eq {x : S.punctured} {e : Fin T.numEdges}
    (hx : (x : S.carrier) ∈ (T.edge e).inner) (hX : x ∈ Prod.fst '' α.image) :
    ∃ q, P.spotPoint q = x := by
  obtain ⟨k, i, b, rfl⟩ := hn.exists_end_over_inner htri hG hx hX
  obtain ⟨q, hq⟩ := P.spotEnd_surjective ⟨k, (i, b)⟩
  exact ⟨q, by rw [spotPoint, hq]; rfl⟩

/-- The shadow of the segment at a spot. -/
private def segmentSet (q : Spot c) : Set S.punctured := shadowOfSegment (P.spotEnd q)

omit hG hn htri in
private lemma isCompact_segmentSet (q : Spot c) : IsCompact (P.segmentSet q) :=
  isCompact_Icc.image_of_continuousOn ((G.proj_contMDiff _).continuous.comp_continuousOn
    (contMDiffOn_strandPos (T := β _) (.inr _)).continuousOn)

omit hG hn htri in
private lemma spotPoint_mem_segmentSet (q : Spot c) : P.spotPoint q ∈ P.segmentSet q :=
  ⟨_, endTime_mem _, rfl⟩

omit hG hn htri in
private lemma segmentSet_otherEnd (q : Spot c) :
    P.segmentSet (otherEnd c q) = P.segmentSet q := by
  rw [segmentSet, P.spotEnd_otherEnd]
  rfl

omit hG htri in
private lemma segmentSet_subset (q : Spot c) : P.segmentSet q ⊆ Prod.fst '' α.image := by
  rintro _ ⟨u, hu, rfl⟩
  exact (hn.isPreimage.shadow_eq _).subset (Tangle.mem_fst_image_iff.2 ⟨.inr _, u, hu, rfl⟩)

omit hG htri in
private lemma exists_mem_segmentSet {x : S.punctured} (hx : x ∈ Prod.fst '' α.image) :
    ∃ q, x ∈ P.segmentSet q := by
  obtain ⟨⟨k, y⟩, rfl⟩ := G.isQuotientMap.surjective x
  obtain ⟨s, t, ht, rfl⟩ := Tangle.mem_fst_image_iff.1 ((hn.isPreimage.shadow_eq k).superset hx)
  rcases s with i | i
  · exact (Fin.cast (hn.numLoops_eq k) i).elim0
  obtain ⟨q, hq⟩ := P.spotEnd_surjective ⟨k, (i, false)⟩
  refine ⟨q, ?_⟩
  rw [segmentSet, hq]
  exact ⟨t, ht, rfl⟩

include hcd in
/-- Segments with a common point are in the same invariant sets of spots. -/
private lemma iff_of_mem_segmentSet {A : Spot c → Prop} (hA : ∀ q, A (otherEnd c q) ↔ A q)
    (hA' : ∀ q, A (glueSpot hcd q) ↔ A q) {q r : Spot c} {x : S.punctured}
    (hq : x ∈ P.segmentSet q) (hr : x ∈ P.segmentSet r) : A q ↔ A r := by
  obtain ⟨u, hu, rfl⟩ := hq
  obtain ⟨v, hv, hvu⟩ := hr
  -- segments with one arc
  have harc : ∀ {q r : Spot c},
      (⟨(P.spotEnd r).1, (P.spotEnd r).2.1⟩ : Σ k, Fin (β k).numArcs) =
        ⟨(P.spotEnd q).1, (P.spotEnd q).2.1⟩ → r = q ∨ r = otherEnd c q := fun {q r} h => by
    have he : P.spotEnd r = P.spotEnd q ∨ P.spotEnd r = flipEnd (P.spotEnd q) := by
      revert h
      generalize P.spotEnd r = a
      generalize P.spotEnd q = b
      obtain ⟨k, i, d⟩ := a
      obtain ⟨k', i', d'⟩ := b
      intro h
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq h'
      cases d <;> cases d' <;> simp [flipEnd]
    exact he.imp (fun e => P.spotEnd_injective e)
      fun e => P.spotEnd_injective (e.trans (P.spotEnd_otherEnd q).symm)
  rcases Tangle.exists_endTime_eq hu with hu' | ⟨b, rfl⟩
  · rcases harc (hn.eq_of_proj_eq_of_mem_Ioo hu' hv hvu.symm).1.symm with rfl | rfl
    exacts [Iff.rfl, (hA q).symm]
  rcases Tangle.exists_endTime_eq hv with hv' | ⟨d, rfl⟩
  · rcases harc (hn.eq_of_proj_eq_of_mem_Ioo hv' hu hvu).1.symm with rfl | rfl
    exacts [Iff.rfl, hA r]
  -- two ends over one point
  have hend : ∀ (q : Spot c) (b : Bool), ∃ q', (A q' ↔ A q) ∧
      P.spotPoint q' = G.proj (P.spotEnd q).1 ((β _).arc (P.spotEnd q).2.1 (endTime b)).proj.1 :=
    fun q b => by
      rcases eq_or_ne b (P.spotEnd q).2.2 with rfl | hb
      · exact ⟨q, Iff.rfl, rfl⟩
      · refine ⟨otherEnd c q, hA q, ?_⟩
        rw [spotPoint, P.spotEnd_otherEnd]
        obtain rfl : b = !(P.spotEnd q).2.2 := Bool.eq_not.2 hb
        rfl
  obtain ⟨q', hq', eq'⟩ := hend q b
  obtain ⟨r', hr', er'⟩ := hend r d
  rw [← hq', ← hr']
  rcases P.eq_or_eq_glueSpot_of_spotPoint_eq hG hcd hn htri
    (er'.trans (hvu.trans eq'.symm)) with rfl | rfl
  exacts [Iff.rfl, (hA' q').symm]

end SideCoordinates

open scoped Classical in
/-- **The spots along the strands.** In side coordinates of a normal diagram the spots are
labelled by the strands they lie over: glued spots and the two ends of a segment alike, so that a
set of spots invariant under both that contains a spot of a strand contains all of them. Boundary
sides meet only arcs, and each arc one of them; every strand has a spot, and on each side as many
as its shadow has points on the edge. -/
theorem IsNormal.exists_strandLabel (hn : G.IsNormal Tp α β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hc : T.IsNormalWithColour α c) :
    ∃ lab : Spot c → Fin α.numLoops ⊕ Fin α.numArcs,
      (∀ q, lab (glueSpot hc.isCornerData q) = lab q) ∧ (∀ q, lab (otherEnd c q) = lab q) ∧
      (∀ A : Spot c → Prop, (∀ q, A (otherEnd c q) ↔ A q) →
        (∀ q, A (glueSpot hc.isCornerData q) ↔ A q) → ∀ q r, lab r = lab q → A q → A r) ∧
      (∀ q, T.gluing.IsBoundarySide q.1 → (lab q).isRight) ∧
      (∀ i, ∃ q, lab q = .inr i ∧ T.gluing.IsBoundarySide q.1) ∧
      (∀ s, ∃ q, lab q = s) ∧
      ∀ h s, ((Finset.univ : Finset (Spot c)).filter fun q => q.1 = h ∧ lab q = s).card =
        (α.strandShadow s '' times s ∩ (T.edge (T.side h.1 h.2)).inner).ncard := by
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates htri hG hc
  have hd := hn.isEmbeddedDiagram
  have hpt : ∀ q, ∃ s, P.spotPoint q ∈ strandSet α s := fun q => by
    obtain ⟨s, t, ht, e⟩ :=
      Tangle.mem_fst_image_iff.1 (P.segmentSet_subset hn q (P.spotPoint_mem_segmentSet q))
    exact ⟨s, t, ht, e⟩
  choose lab hlab using hpt
  have hchar : ∀ {q s}, P.spotPoint q ∈ strandSet α s → lab q = s := fun {q s} h => by
    obtain ⟨t, ht, e⟩ := hlab q
    obtain ⟨t', ht', e'⟩ := h
    exact (hd.eq_of_strandPos_eq ht ht' (e.trans e'.symm)).1
  have hseg : ∀ q, P.segmentSet q ⊆ strandSet α (lab q) := fun q =>
    hd.subset_strandPos_image (isPreconnected_Icc.image _
      ((G.proj_contMDiff _).continuous.comp_continuousOn
        (contMDiffOn_strandPos (T := β _) (.inr _)).continuousOn))
      (P.segmentSet_subset hn q) (P.spotPoint_mem_segmentSet q) (hlab q)
  have hboundary : ∀ {h : Fin T.numFaces × Fin 3},
      T.gluing.IsBoundarySide h ↔ (T.edge (T.side h.1 h.2)).IsBoundary := fun {h} => by
    refine ⟨fun hb => (T.edge _).isInterior_or_isBoundary.resolve_left fun hi => ?_,
      T.ncard_boundary _⟩
    exact absurd (hb.symm.trans (T.ncard_interior _ hi)) (by norm_num)
  refine ⟨lab, fun q => hchar ?_, fun q => hchar ?_, fun A hA hA' q r hrq hq => ?_,
    fun q hb => ?_, fun i => ?_, fun s => ?_, fun h s => ?_⟩
  · rw [P.spotPoint_glueSpot hc.isCornerData q]
    exact hlab q
  · refine hseg q ?_
    rw [← P.segmentSet_otherEnd]
    exact P.spotPoint_mem_segmentSet _
  · -- the strand is connected
    by_contra hr
    obtain ⟨z, hzs, hz, hz'⟩ := isPreconnected_closed_iff.1
      ((IdealTriangulation.isPreconnected_times (lab q)).image _
        (contMDiffOn_strandPos (T := α) (lab q)).continuousOn)
      (⋃ p ∈ {p | A p}, P.segmentSet p) (⋃ p ∈ {p | ¬A p}, P.segmentSet p)
      ((toFinite _).isClosed_biUnion fun p _ => (P.isCompact_segmentSet p).isClosed)
      ((toFinite _).isClosed_biUnion fun p _ => (P.isCompact_segmentSet p).isClosed)
      (fun z ⟨t, ht, hz⟩ => by
        obtain ⟨p, hp⟩ :=
          P.exists_mem_segmentSet hn (Tangle.mem_fst_image_iff.2 ⟨_, t, ht, hz⟩)
        by_cases hpA : A p
        exacts [.inl (mem_iUnion₂.2 ⟨p, hpA, hp⟩), .inr (mem_iUnion₂.2 ⟨p, hpA, hp⟩)])
      ⟨_, hlab q, mem_iUnion₂.2 ⟨q, hq, P.spotPoint_mem_segmentSet q⟩⟩
      ⟨_, hrq ▸ hlab r, mem_iUnion₂.2 ⟨r, hr, P.spotPoint_mem_segmentSet r⟩⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
    obtain ⟨p', hp', hzp'⟩ := mem_iUnion₂.1 hz'
    exact hp' ((P.iff_of_mem_segmentSet hG hc.isCornerData hn htri hA hA' hzp hzp').1 hp)
  · obtain ⟨t, ht, e⟩ := hlab q
    refine (IdealTriangulation.eq_endTime_of_isBoundary ht (hboundary.1 hb) ?_).1
    show (strandPos α (lab q) t : S.carrier) ∈ _
    rw [e]
    exact P.spotPoint_mem_edge hG q
  · have hb := α.isTangleBand.end_boundary i false
    obtain ⟨e, he⟩ := T.exists_edge_of_isBoundaryPoint hb
    have hmem : (α.arc i (endTime false)).proj.1 ∈ strandSet α (.inr i) :=
      ⟨_, endTime_mem false, rfl⟩
    obtain ⟨q, hq⟩ := P.exists_spotPoint_eq hG hn htri he
      (Tangle.mem_fst_image_iff.2 ⟨.inr i, _, endTime_mem false, rfl⟩)
    refine ⟨q, hchar (hq ▸ hmem), hboundary.2 ?_⟩
    have hedge : T.side q.1.1 q.1.2 = e := by
      by_contra hne
      exact Set.disjoint_left.1 (T.edge_disjoint hne) (P.spotPoint_mem_edge hG q) (hq ▸ he)
    rw [hedge]
    exact (T.edge e).isInterior_or_isBoundary.resolve_left fun hi =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hi he)
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hb)
  · obtain ⟨t, ht⟩ : (times s).Nonempty := by
      rcases s with i | i
      exacts [⟨0, mem_univ _⟩, ⟨0, by simp [times]⟩]
    obtain ⟨q, hq⟩ :=
      P.exists_mem_segmentSet hn (Tangle.mem_fst_image_iff.2 ⟨s, t, ht, rfl⟩)
    obtain ⟨t', ht', e⟩ := hseg q hq
    exact ⟨q, (hd.eq_of_strandPos_eq ht' ht e).1⟩
  · rw [show α.strandShadow s '' times s = Subtype.val '' strandSet α s from
        (image_image Subtype.val (strandPos α s) (times s)).symm,
      show Subtype.val '' strandSet α s ∩ (T.edge (T.side h.1 h.2)).inner =
        (fun q => (P.spotPoint q : S.carrier)) '' {q | q.1 = h ∧ lab q = s} from
      Set.ext fun x => ⟨?_, ?_⟩,
      InjOn.ncard_image fun q hq r hr e => P.eq_of_spotPoint_eq_of_fst_eq hG hn htri
        (hq.1.trans hr.1.symm) (Subtype.ext e), ncard_eq_toFinset_card', toFinset_ofPred]
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      obtain ⟨t, ht, hty⟩ := id hy
      obtain ⟨q, hq⟩ :=
        P.exists_spotPoint_eq hG hn htri hx (Tangle.mem_fst_image_iff.2 ⟨s, t, ht, hty⟩)
      have hedge : T.gluing.side q.1.1 q.1.2 = T.gluing.side h.1 h.2 := by
        by_contra hne
        exact Set.disjoint_left.1 (T.edge_disjoint hne) (P.spotPoint_mem_edge hG q) (hq ▸ hx)
      rcases eq_or_ne q.1 h with hqh | hqh
      · exact ⟨q, ⟨hqh, hchar (hq ▸ hy)⟩, congrArg Subtype.val hq⟩
      · refine ⟨glueSpot hc.isCornerData q,
          ⟨by rw [glueSpot_fst, glueSide_eq_of_side_eq hqh.symm hedge.symm], hchar ?_⟩, ?_⟩
        · rw [P.spotPoint_glueSpot hc.isCornerData q, hq]
          exact hy
        · show (P.spotPoint _ : S.carrier) = y
          rw [P.spotPoint_glueSpot hc.isCornerData q, hq]
    · rintro ⟨q, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem _ (hlab q), P.spotPoint_mem_edge hG q⟩

end SurfaceGluing

end Canon

end
