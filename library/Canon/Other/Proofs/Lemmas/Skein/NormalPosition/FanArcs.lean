import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.StatedColouring
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SegmentTimes
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SidePlaces

/-!
# Arcs that run through a fan

In a diagram in normal position the segments of one place at all corners of a fan form one arc,
which turns one way. Conversely an arc that turns one way consists of the segments of one place at
the corners of one fan, all of which have so many segments.

## Main definitions

* `Canon.SurfaceGluing.TurnsOneWay`: the segments of an arc all turn one way.
* `Canon.SurfaceGluing.SideCoordinates`: the ends on the sides of the faces in their places.

## Main results

* `Canon.SurfaceGluing.SideCoordinates.exists_isChain`
* `Canon.SurfaceGluing.SideCoordinates.turnsOneWay_of_isChain`
* `Canon.SurfaceGluing.SideCoordinates.isSegmentAt_iff`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

open Skein TriangleGluing

/-- A side that is not on the boundary follows a corner. -/
lemma TriangleGluing.exists_prevCorner {E F : Type*} (G : TriangleGluing E F) {k : F × Fin 3}
    (hk : ¬G.IsBoundarySide (nextSide k)) : ∃ a, G.NextCorner a k := by
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1
    ((G.ncard_incidences (G.side (nextSide k).1 (nextSide k).2)).resolve_left hk)
  have ha : G.side a.1 a.2 = G.side (nextSide k).1 (nextSide k).2 :=
    hset.superset (Set.mem_insert a {b})
  have hb : G.side b.1 b.2 = G.side (nextSide k).1 (nextSide k).2 :=
    hset.superset (Set.mem_insert_of_mem a (Set.mem_singleton b))
  rcases eq_or_ne a (nextSide k) with rfl | h
  exacts [⟨b, hb.symm, hab⟩, ⟨a, ha.symm, h.symm⟩]

/-- A fan that is not a cycle has a first corner. -/
lemma TriangleGluing.exists_first_corner {E F : Type*} [Finite F] (G : TriangleGluing E F)
    {k : F × Fin 3} (hk : ¬Relation.TransGen G.NextCorner k k) :
    ∃ a, (Quot.mk _ a : G.Fan) = Quot.mk _ k ∧ ∀ b, ¬G.NextCorner b a := by
  by_contra h
  push Not at h
  choose! g hg using h
  have hfan : ∀ n, (Quot.mk _ (g^[n] k) : G.Fan) = Quot.mk _ k := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (Quot.sound (hg _ ih)).trans ih
  have hrun : ∀ m n, Relation.TransGen G.NextCorner (g^[m + (n + 1)] k) (g^[m] k) := fun m n => by
    induction n with
    | zero =>
      rw [zero_add, Function.iterate_succ_apply']
      exact .single (hg _ (hfan m))
    | succ n ih =>
      rw [show m + (n + 1 + 1) = (m + (n + 1)) + 1 from rfl, Function.iterate_succ_apply']
      exact .head (hg _ (hfan _)) ih
  obtain ⟨m, n, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n => g^[n] k
  wlog hlt : m < n generalizing m n
  · exact this n m hne.symm e.symm (hne.lt_or_gt.resolve_left hlt)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have := hrun m d
  rw [← show g^[m] k = g^[m + (d + 1)] k from e] at this
  exact hk ((TriangleGluing.cycle_iff_of_fan_eq (hfan m)).1 this)

namespace SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

/-- The segments of the arc all turn one way: the flag says whether the later end of each is on
the side after that of the earlier one. -/
def TurnsOneWay (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
    (α : Tangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) (i : Fin α.numArcs) : Prop :=
  ∃ d : Bool, ∀ k (j : Fin (β k).numArcs) (c : Bool) (t t' : ℝ),
    t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
    (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
    (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 → t' < t →
    ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (j, if d then c else !c) ∧
      (Tp k).side f n = (Tp k).endEdge (β k) (j, if d then !c else c)

/-- The other end of a segment. -/
def flipEnd (e : Σ k, (β k).End) : Σ k, (β k).End := ⟨e.1, (e.2.1, !e.2.2)⟩

@[simp] lemma flipEnd_flipEnd (e : Σ k, (β k).End) : flipEnd (flipEnd e) = e := by
  simp [flipEnd]

/-- The end lies over the point of the arc at the time. -/
def IsTimeAt (G : SurfaceGluing S) (α : Tangle S.punctured) (i : Fin α.numArcs)
    {β : ∀ k, Tangle (G.piece k).punctured} (e : Σ k, (β k).End) (t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ (α.arc i t).proj.1 = G.proj e.1 ((β e.1).endPoint e.2).proj.1

namespace IsNormal

variable {i : Fin α.numArcs} {e e' : Σ k, (β k).End} {t t' t₁ t₂ : ℝ}

lemma time_unique (hn : G.IsNormal Tp α β) (h : G.IsTimeAt α i e t) (h' : G.IsTimeAt α i e t') :
    t = t' :=
  (hn.isEmbeddedDiagram.2.2.2.2 i i t h.1 t' h'.1 (h.2.trans h'.2.symm)).2

lemma exists_time_flip (hn : G.IsNormal Tp α β) (h : G.IsTimeAt α i e t) :
    ∃ t', G.IsTimeAt α i (flipEnd e) t' := by
  obtain ⟨k, j, b⟩ := e
  obtain ⟨ρ, -, hρ, -⟩ := hn.exists_segmentTimes (endTime_mem b) (j := j) ⟨t, h.1, h.2⟩
  exact ⟨ρ (endTime !b), hρ _ (endTime_mem _)⟩

lemma time_flip_ne (hn : G.IsNormal Tp α β) (h : G.IsTimeAt α i e t)
    (h' : G.IsTimeAt α i (flipEnd e) t') : t ≠ t' :=
  hn.time_ne h.1 h'.1 h.2 h'.2

/-- Two segments leave an inner point of an arc to different sides. -/
lemma end_eq_of_time_eq (hn : G.IsNormal Tp α β) (h : G.IsTimeAt α i e t)
    (h' : G.IsTimeAt α i e' t) (h₁ : G.IsTimeAt α i (flipEnd e) t₁)
    (h₂ : G.IsTimeAt α i (flipEnd e') t₂) (hs : t < t₁ ↔ t < t₂) : e = e' := by
  have n₁ := hn.time_flip_ne h h₁
  have n₂ := hn.time_flip_ne h' h₂
  obtain ⟨y, hy, hy'⟩ : ∃ y, y ∈ uIoo t t₁ ∧ y ∈ uIoo t t₂ := by
    by_cases hlt : t < t₁
    · refine ⟨(t + min t₁ t₂) / 2, ?_, ?_⟩
      all_goals
        rw [uIoo_of_le (by linarith [hs.1 hlt])]
        constructor <;> linarith [lt_min hlt (hs.1 hlt), min_le_left t₁ t₂, min_le_right t₁ t₂]
    · have g₁ : t₁ < t := lt_of_le_of_ne (not_lt.1 hlt) n₁.symm
      have g₂ : t₂ < t := lt_of_le_of_ne (not_lt.1 (mt hs.2 hlt)) n₂.symm
      refine ⟨(t + max t₁ t₂) / 2, ?_, ?_⟩
      all_goals
        rw [uIoo_of_ge (by linarith)]
        constructor <;> linarith [max_lt g₁ g₂, le_max_left t₁ t₂, le_max_right t₁ t₂]
  obtain ⟨k, j, b⟩ := e
  obtain ⟨k', j', b'⟩ := e'
  obtain ⟨rfl, hj⟩ := Sigma.mk.inj (hn.eq_of_mem_uIoo_times h.1 h₁.1 h'.1 h₂.1 h.2 h₁.2 h'.2 h₂.2
    hy hy')
  obtain rfl := eq_of_heq hj
  rcases eq_or_ne b b' with rfl | hb
  · rfl
  obtain rfl : b' = !b := by revert hb; cases b <;> cases b' <;> simp
  exact absurd rfl (hn.time_flip_ne h h')

/-- An end on a boundary edge is at an end of its arc. -/
lemma time_eq_zero_or_one (hG : G.IsCompatible T Tp π) (h : G.IsTimeAt α i e t)
    (hb : (T.edge (π e.1 ((Tp e.1).endEdge (β e.1) e.2))).IsBoundary) : t = 0 ∨ t = 1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc h.1 with h0 | h1 | hI
  · exact .inl h0
  · exact .inr h1
  refine absurd (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb ?_))
    (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (α.isTangleBand.arc_interior i t hI))
  rw [h.2]
  exact (hG.1 e.1 _).subset ⟨_, (Tp e.1).endEdge_eq_iff.1 rfl, rfl⟩

end IsNormal

variable (G) (T) (Tp) (π) (β) (c) in
/-- The ends over the sides of the faces in their places, counted from the vertices of the corners
of the sides, so that segments and gluings reverse the places. -/
structure SideCoordinates where
  /-- The piece over a face. -/
  piece : Fin T.numFaces ≃ Fin G.numPieces
  /-- The edge of the piece over a side. -/
  edge : ∀ f, Fin 3 ≃ Fin (Tp (piece f)).numEdges
  /-- The end in a place. -/
  place : ∀ l : Fin T.numFaces × Fin 3, Fin (sideCount c l) ≃
    {p : (β (piece l.1)).End // (Tp (piece l.1)).endEdge (β (piece l.1)) p = edge l.1 l.2}
  π_edge : ∀ f m, π (piece f) (edge f m) = T.side f m
  exists_shift : ∀ f f₀, ∃ d, ∀ m, edge f m = (Tp (piece f)).side f₀ (m + d)
  glue : ∀ k d, T.gluing.NextCorner k d →
    ∀ (p : Fin (sideCount c k)) (q : Fin (sideCount c (nextSide d))),
      (p : ℕ) + q + 1 = sideCount c k →
      G.proj (piece k.1) ((β (piece k.1)).endPoint (place k p).1).proj.1 =
        G.proj (piece d.1) ((β (piece d.1)).endPoint (place (nextSide d) q).1).proj.1
  opp : ∀ k (p : Fin (sideCount c k)) (q : Fin (sideCount c (nextSide k))), (p : ℕ) < c k →
    (p : ℕ) + q + 1 = sideCount c (nextSide k) →
    (place (nextSide k) q).1 = ((place k p).1.1, !(place k p).1.2)
  boundaryPrecedes : ∀ l (p q : Fin (sideCount c l)), p < q →
    (G.piece (piece l.1)).BoundaryPrecedes ((β (piece l.1)).endPoint (place l q).1).proj.1.1
      ((β (piece l.1)).endPoint (place l p).1).proj.1.1

/-- A normal diagram has side coordinates. -/
theorem IsNormal.nonempty_sideCoordinates (h : G.IsNormal Tp α β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hc : T.IsNormalWithColour α c) : Nonempty (SideCoordinates G T Tp π β c) := by
  obtain ⟨K, E, place, h₁, h₂, h₃, h₄, -, -, h₇⟩ := h.exists_sidePlaces htri hG hc
  exact ⟨⟨K, E, place, h₁, h₂, fun k d hkd p q e => congrArg Prod.fst
    (h₃ k (nextSide d) (Ne.symm hkd.2) hkd.1.symm p q e), h₄, h₇⟩⟩

namespace SideCoordinates

variable (P : SideCoordinates G T Tp π β c)

/-- The end in a place on a side. -/
def endAt (l : Fin T.numFaces × Fin 3) (p : Fin (sideCount c l)) : Σ k, (β k).End :=
  ⟨P.piece l.1, (P.place l p).1⟩

/-- The end on the side of the corner of its segment with a place. -/
def lowEnd (k : Fin T.numFaces × Fin 3) {p : ℕ} (hp : p < c k) : Σ k, (β k).End :=
  P.endAt k ⟨p, hp.trans_le (Nat.le_add_right _ _)⟩

lemma endAt_inj {l l' : Fin T.numFaces × Fin 3} {p : Fin (sideCount c l)}
    {p' : Fin (sideCount c l')} (h : P.endAt l p = P.endAt l' p') :
    l = l' ∧ (p : ℕ) = p' := by
  obtain ⟨f, n⟩ := l
  obtain ⟨f', n'⟩ := l'
  obtain ⟨e, h'⟩ := Sigma.mk.inj h
  obtain rfl : f = f' := P.piece.injective e
  have h' := eq_of_heq h'
  obtain rfl : n = n' := (P.edge f).injective
    ((P.place (f, n) p).2.symm.trans (by rw [h']; exact (P.place (f, n') p').2))
  exact ⟨rfl, congrArg Fin.val ((P.place (f, n)).injective (Subtype.ext h'))⟩

lemma endEdge_endAt (l : Fin T.numFaces × Fin 3) (p : Fin (sideCount c l)) :
    π (P.endAt l p).1 ((Tp (P.endAt l p).1).endEdge (β (P.endAt l p).1) (P.endAt l p).2) =
      T.side l.1 l.2 := by
  rw [← P.π_edge]
  exact congrArg _ (P.place l p).2

/-- The end opposite to that in a place of a corner. -/
lemma flipEnd_lowEnd {k : Fin T.numFaces × Fin 3} {p : ℕ} (hp : p < c k)
    (q : Fin (sideCount c (nextSide k))) (hq : p + q + 1 = sideCount c (nextSide k)) :
    flipEnd (P.lowEnd k hp) = P.endAt (nextSide k) q := by
  have := P.opp k ⟨p, hp.trans_le (Nat.le_add_right _ _)⟩ q hp hq
  show (⟨P.piece k.1, _⟩ : Σ k, (β k).End) = ⟨P.piece k.1, (P.place (nextSide k) q).1⟩
  rw [this]
  rfl

lemma sideCount_nextSide (k : Fin T.numFaces × Fin 3) :
    sideCount c (nextSide k) = c (nextSide k) + c k := by
  rw [sideCount, show prevSide (nextSide k) = k by simp [prevSide, nextSide, add_assoc]]

variable {i : Fin α.numArcs}

/-- The segment in a place of a corner lies over the arc. -/
def IsSegmentAt (α : Tangle S.punctured) (i : Fin α.numArcs) (k : Fin T.numFaces × Fin 3)
    (p : ℕ) : Prop :=
  ∃ hp : p < c k, ∃ t, G.IsTimeAt α i (P.lowEnd k hp) t

/-- Over every time of an arc lies a segment. -/
theorem exists_end_of_arc (hn : G.IsNormal Tp α β) (i : Fin α.numArcs) :
    ∃ (e : Σ k, (β k).End) (t : ℝ), G.IsTimeAt α i e t := by
  obtain ⟨⟨k, z⟩, hz⟩ := G.isQuotientMap.surjective (α.arc i (1 / 2)).proj.1
  obtain ⟨q, hq, hqw⟩ := exists_framedProj_eq_over (α.arc i (1 / 2)) k z hz
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hqs : q ∈ (β k).support := (hn.isPreimage k).symm.subset
    (show G.framedProj k q ∈ α.support from
      hqw ▸ .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hI⟩))
  rcases hqs with hqs | hqs
  · obtain ⟨l, -⟩ := mem_iUnion.1 hqs
    exact (Fin.cast (hn.numLoops_eq k) l).elim0
  obtain ⟨j, v, hv, hvq⟩ := mem_iUnion.1 hqs
  obtain ⟨ρ, -, hρ, -⟩ := hn.exists_segmentTimes hv (j := j) (i := i)
    ⟨1 / 2, hI, by rw [hvq, show q.proj.1 = z from congrArg Prod.fst hq]; exact hz.symm⟩
  exact ⟨⟨k, (j, false)⟩, ρ (endTime false), hρ _ (endTime_mem _)⟩

/-- Each end is at the low or at the high end of a segment of a corner. -/
lemma exists_lowEnd (e : Σ k, (β k).End) :
    ∃ k p, ∃ hp : p < c k, e = P.lowEnd k hp ∨ flipEnd e = P.lowEnd k hp := by
  obtain ⟨k, q⟩ := e
  obtain ⟨f, rfl⟩ := P.piece.surjective k
  obtain ⟨n, hn⟩ := (P.edge f).surjective ((Tp (P.piece f)).endEdge (β (P.piece f)) q)
  obtain ⟨p, hp⟩ := (P.place (f, n)).surjective ⟨q, hn.symm⟩
  have he : (⟨P.piece f, q⟩ : Σ k, (β k).End) = P.endAt (f, n) p := by
    rw [endAt, hp]
  rw [he]
  by_cases h : (p : ℕ) < c (f, n)
  · exact ⟨_, p, h, .inl rfl⟩
  have hlt := p.isLt
  have hsc : sideCount c (f, n) = c (f, n) + c (prevSide (f, n)) := rfl
  have hns : nextSide (prevSide ((f, n) : Fin T.numFaces × Fin 3)) = (f, n) := nextSide_prevSide _
  refine ⟨prevSide (f, n), sideCount c (f, n) - 1 - p, by omega, .inr ?_⟩
  rw [← flipEnd_flipEnd (P.lowEnd _ _),
    P.flipEnd_lowEnd _ (p.cast (congrArg _ hns.symm))
      (by have := congrArg (sideCount c) hns; simp only [Fin.val_cast]; omega)]
  congr 1
  have key : ∀ {l l' : Fin T.numFaces × Fin 3} (e : l' = l) (x : Fin (sideCount c l)),
      P.endAt l x = P.endAt l' (x.cast (congrArg _ e.symm)) := fun e x => by subst e; rfl
  exact key hns p

/-- A segment glued to one at the next corner: the high end of the later one is over the low end
of the earlier one. -/
lemma isTimeAt_of_nextCorner {k d : Fin T.numFaces × Fin 3}
    (h : T.gluing.NextCorner k d) (p : Fin (sideCount c k))
    (q : Fin (sideCount c (nextSide d))) (hq : (p : ℕ) + q + 1 = sideCount c k) {t : ℝ} :
    G.IsTimeAt α i (P.endAt k p) t ↔ G.IsTimeAt α i (P.endAt (nextSide d) q) t := by
  have e := P.glue k d h p q hq
  exact ⟨fun ht => ⟨ht.1, ht.2.trans e⟩, fun ht => ⟨ht.1, ht.2.trans e.symm⟩⟩

lemma sideCount_eq_of_nextCorner (hc : T.IsNormalWithColour α c) {k d : Fin T.numFaces × Fin 3}
    (h : T.gluing.NextCorner k d) : sideCount c (nextSide d) = sideCount c k := by
  have e : (c (nextSide d) : ℤ) + c (prevSide (nextSide d)) = c k + c (prevSide k) :=
    hc.isCornerData (nextSide d) k h.1
  simp only [sideCount]
  omega

lemma endEdge_lowEnd (hpiece : ∀ k, (G.piece k).IsIdealTriangle) {k : Fin T.numFaces × Fin 3}
    {p : ℕ} (hp : p < c k) (f : Fin (Tp (P.piece k.1)).numFaces) (m : Fin 3) :
    ¬((Tp (P.piece k.1)).side f (m + 1) =
        (Tp (P.piece k.1)).endEdge (β (P.piece k.1)) (P.lowEnd k hp).2 ∧
      (Tp (P.piece k.1)).side f m =
        (Tp (P.piece k.1)).endEdge (β (P.piece k.1)) (flipEnd (P.lowEnd k hp)).2) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨δ, hδ⟩ := P.exists_shift k.1 f
  have hsc := sideCount_nextSide (c := c) k
  have hop := P.opp k ⟨p, hp.trans_le (Nat.le_add_right _ _)⟩
    ⟨sideCount c (nextSide k) - 1 - p, by omega⟩ hp (by simp only; omega)
  have e₁ : (Tp (P.piece k.1)).endEdge (β (P.piece k.1)) (P.lowEnd k hp).2 =
      P.edge k.1 k.2 := (P.place k _).2
  have e₂ : (Tp (P.piece k.1)).endEdge (β (P.piece k.1)) (flipEnd (P.lowEnd k hp)).2 =
      P.edge k.1 (k.2 + 1) := by
    refine Eq.trans ?_ (P.place (nextSide k) ⟨sideCount c (nextSide k) - 1 - p, by omega⟩).2
    exact congrArg _ hop.symm
  have hinj := ((hpiece (P.piece k.1)).numFaces_eq_one_and_side_injective (Tp _)).2 f
  have a₁ := hinj (h₁.trans (e₁.trans (hδ _)))
  have a₂ := hinj (h₂.trans (e₂.trans (hδ _)))
  rw [a₂] at a₁
  exact (show ∀ n δ : Fin 3, n + 1 + δ + 1 ≠ n + δ by decide) _ _ a₁

/-- In an arc that turns one way the later end of every segment is on the same side of its
corner. -/
lemma lt_iff_of_turnsOneWay (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hn : G.IsNormal Tp α β)
    {d : Bool} (hd : ∀ k (j : Fin (β k).numArcs) (c : Bool) (t t' : ℝ),
      t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
      (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 → t' < t →
      ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (j, if d then c else !c) ∧
        (Tp k).side f n = (Tp k).endEdge (β k) (j, if d then !c else c))
    {k : Fin T.numFaces × Fin 3} {p : ℕ} (hp : p < c k) {t t' : ℝ}
    (h : G.IsTimeAt α i (P.lowEnd k hp) t) (h' : G.IsTimeAt α i (flipEnd (P.lowEnd k hp)) t') :
    t < t' ↔ d = true := by
  have hne := hn.time_flip_ne h h'
  rcases hne.lt_or_gt with hlt | hlt
  · refine iff_of_true hlt ?_
    obtain ⟨f, m, h₁, h₂⟩ := hd (P.piece k.1) _ _ t' t h'.1 h.1 h'.2
      (by rw [h.2]; simp only [Bool.not_not]; rfl) hlt
    cases d
    · refine absurd ⟨?_, ?_⟩ (P.endEdge_lowEnd hpiece hp f m)
      · simp only [Bool.false_eq_true, if_false, Bool.not_not] at h₁
        exact h₁
      · simp only [Bool.false_eq_true, if_false] at h₂
        exact h₂
    · rfl
  · refine iff_of_false hlt.not_gt fun hdt => ?_
    obtain ⟨f, m, h₁, h₂⟩ := hd (P.piece k.1) _ _ t t' h.1 h'.1 h.2 h'.2 hlt
    subst hdt
    simp only [if_true] at h₁ h₂
    exact P.endEdge_lowEnd hpiece hp f m ⟨h₁, h₂⟩

variable (hn : G.IsNormal Tp α β) (hc : T.IsNormalWithColour α c)
include hn hc

/-- In an arc that turns one way the segments of one place go on from corner to corner. -/
theorem isSegmentAt_iff_of_nextCorner (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hi : G.TurnsOneWay Tp α β i) {a b : Fin T.numFaces × Fin 3}
    (hab : T.gluing.NextCorner a b) {p : ℕ} :
    P.IsSegmentAt α i a p ↔ P.IsSegmentAt α i b p := by
  obtain ⟨d, hd⟩ := hi
  have hsab := sideCount_eq_of_nextCorner hc hab
  have hsb := sideCount_nextSide (c := c) b
  have hsa : sideCount c a = c a + c (prevSide a) := rfl
  constructor
  · rintro ⟨hp, t, ht⟩
    have ht' := (P.isTimeAt_of_nextCorner hab ⟨p, by omega⟩
      ⟨sideCount c a - 1 - p, by omega⟩ (by simp only; omega)).1 ht
    by_cases hpb : p < c b
    · rw [← P.flipEnd_lowEnd hpb ⟨sideCount c a - 1 - p, by omega⟩ (by simp only; omega)] at ht'
      obtain ⟨t₁, ht₁⟩ := hn.exists_time_flip ht'
      exact ⟨hpb, t₁, by rwa [flipEnd_flipEnd] at ht₁⟩
    · exfalso
      have hq : sideCount c a - 1 - p < c (nextSide b) := by omega
      have ht'' : G.IsTimeAt α i (P.lowEnd (nextSide b) hq) t := ht'
      obtain ⟨t₁, ht₁⟩ := hn.exists_time_flip ht
      obtain ⟨t₂, ht₂⟩ := hn.exists_time_flip ht''
      exact hab.2 (P.endAt_inj (hn.end_eq_of_time_eq ht ht'' ht₁ ht₂
        ((P.lt_iff_of_turnsOneWay hpiece hn hd hp ht ht₁).trans
          (P.lt_iff_of_turnsOneWay hpiece hn hd hq ht'' ht₂).symm))).1.symm
  · rintro ⟨hp, t, ht⟩
    obtain ⟨t₁, ht₁⟩ := hn.exists_time_flip ht
    rw [P.flipEnd_lowEnd hp ⟨sideCount c a - 1 - p, by omega⟩ (by simp only; omega)] at ht₁
    have hta := (P.isTimeAt_of_nextCorner hab ⟨p, by omega⟩
      ⟨sideCount c a - 1 - p, by omega⟩ (by simp only; omega)).2 ht₁
    by_cases hpa : p < c a
    · exact ⟨hpa, t₁, hta⟩
    · exfalso
      have hns : nextSide (prevSide a) = a := nextSide_prevSide a
      have hq : sideCount c a - 1 - p < c (prevSide a) := by omega
      have hflip : flipEnd (P.lowEnd (prevSide a) hq) = P.endAt a ⟨p, by omega⟩ := by
        rw [P.flipEnd_lowEnd hq ⟨p, by rw [hns]; omega⟩ (by simp only [hns]; omega)]
        have key : ∀ {l l' : Fin T.numFaces × Fin 3} (_ : l' = l) (h' : p < sideCount c l')
            (h : p < sideCount c l), P.endAt l' ⟨p, h'⟩ = P.endAt l ⟨p, h⟩ := by
          rintro l l' rfl h' h
          rfl
        exact key hns _ _
      obtain ⟨t₂, ht₂⟩ := hn.exists_time_flip hta
      have ht₂' : G.IsTimeAt α i (P.lowEnd (prevSide a) hq) t₂ := by
        rwa [← hflip, flipEnd_flipEnd] at ht₂
      have hb₁ : G.IsTimeAt α i (flipEnd (P.lowEnd b hp)) t₁ := by
        rw [P.flipEnd_lowEnd hp ⟨sideCount c a - 1 - p, by omega⟩ (by simp only; omega)]; exact ht₁
      have hp₁ : G.IsTimeAt α i (flipEnd (P.lowEnd (prevSide a) hq)) t₁ := hflip ▸ hta
      have hs₁ := P.lt_iff_of_turnsOneWay hpiece hn hd hp ht hb₁
      have hs₂ := P.lt_iff_of_turnsOneWay hpiece hn hd hq ht₂' hp₁
      have n₁ := hn.time_flip_ne ht hb₁
      have n₂ := hn.time_flip_ne ht₂' hp₁
      have := hn.end_eq_of_time_eq hb₁ hp₁ (t₁ := t) (t₂ := t₂)
        (by rwa [flipEnd_flipEnd]) (by rwa [flipEnd_flipEnd]) (by
          rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left n₁,
            or_iff_left n₂, hs₁, hs₂])
      exact hab.2 (congrArg nextSide (P.endAt_inj (show P.lowEnd b hp = P.lowEnd (prevSide a) hq by
        simpa [flipEnd_flipEnd] using congrArg flipEnd this)).1 |>.trans hns)

omit hn hc in
/-- All corners of the fan have a segment in the place. -/
def IsChain (c : Fin T.numFaces × Fin 3 → ℕ) (k : Fin T.numFaces × Fin 3) (p : ℕ) : Prop :=
  ∀ a, (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k → p < c a

/-- The segments of a place at the corners of a chain lie over one arc. -/
theorem isSegmentAt_iff_of_isChain {k : Fin T.numFaces × Fin 3} {p : ℕ} (hk : IsChain c k p)
    {a : Fin T.numFaces × Fin 3} (ha : (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k) :
    P.IsSegmentAt α i a p ↔ P.IsSegmentAt α i k p := by
  suffices key : ∀ x y, Relation.EqvGen T.gluing.NextCorner x y →
      ((Quot.mk _ x : T.gluing.Fan) = Quot.mk _ k ↔ (Quot.mk _ y : T.gluing.Fan) = Quot.mk _ k) ∧
      ((Quot.mk _ x : T.gluing.Fan) = Quot.mk _ k →
        (P.IsSegmentAt α i x p ↔ P.IsSegmentAt α i y p)) from
    (key a k (Quot.eqvGen_exact ha)).2 ha
  intro x y hxy
  induction hxy with
  | rel x y h =>
    have hq : (Quot.mk _ x : T.gluing.Fan) = Quot.mk _ y := Quot.sound h
    refine ⟨by rw [hq], fun hx => ?_⟩
    have hpx := hk x hx
    have hpy := hk y (hq ▸ hx)
    have hs := sideCount_eq_of_nextCorner hc h
    have hsy := sideCount_nextSide (c := c) y
    have hglue := fun {t} => P.isTimeAt_of_nextCorner (t := t) (i := i) h
        ⟨p, hpx.trans_le (Nat.le_add_right _ _)⟩
      ⟨sideCount c x - 1 - p, by omega⟩ (by simp only; omega)
    have hflip := P.flipEnd_lowEnd hpy ⟨sideCount c x - 1 - p, by omega⟩ (by simp only; omega)
    constructor
    · rintro ⟨_, t, ht⟩
      have h₁ := hglue.1 ht
      rw [← hflip] at h₁
      obtain ⟨t₁, ht₁⟩ := hn.exists_time_flip h₁
      exact ⟨hpy, t₁, by rwa [flipEnd_flipEnd] at ht₁⟩
    · rintro ⟨_, t, ht⟩
      obtain ⟨t₁, ht₁⟩ := hn.exists_time_flip ht
      rw [hflip] at ht₁
      exact ⟨hpx, t₁, hglue.2 ht₁⟩
  | refl x => exact ⟨.rfl, fun _ => .rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).symm⟩
  | trans x y z _ _ i₁ i₂ =>
    exact ⟨i₁.1.trans i₂.1, fun hx => (i₁.2 hx).trans (i₂.2 (i₁.1.1 hx))⟩

/-- The segments over an arc through a chain are those of the chain, and it turns one way. -/
theorem turnsOneWay_and_iff_of_isChain (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {k : Fin T.numFaces × Fin 3} {p : ℕ} (hk : IsChain c k p)
    (hki : P.IsSegmentAt α i k p) :
    G.TurnsOneWay Tp α β i ∧ ∀ a q, P.IsSegmentAt α i a q ↔
      (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k ∧ q = p := by
  classical
  let A := {a : Fin T.numFaces × Fin 3 // (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k}
  have hA : ∀ a : A, p < c a.1 := fun a => hk a.1 a.2
  have hex : ∀ a : A, ∃ t, G.IsTimeAt α i (P.lowEnd a.1 (hA a)) t := fun a => by
    obtain ⟨_, t, ht⟩ := (P.isSegmentAt_iff_of_isChain hn hc hk a.2).2 hki
    exact ⟨t, ht⟩
  choose lo hlo using hex
  choose hi hhi using fun a => hn.exists_time_flip (hlo a)
  have hne := fun a => hn.time_flip_ne (hlo a) (hhi a)
  have hstep : ∀ a b : A, T.gluing.NextCorner a.1 b.1 →
      hi b = lo a ∧ (lo a < hi a ↔ lo b < hi b) := fun a b h => by
    have hs := sideCount_eq_of_nextCorner hc h
    have hsb := sideCount_nextSide (c := c) b.1
    have := hA a
    have := hA b
    have h₁ := (P.isTimeAt_of_nextCorner (i := i) h ⟨p, (hA a).trans_le (Nat.le_add_right _ _)⟩
      ⟨sideCount c a.1 - 1 - p, by omega⟩ (by simp only; omega)).1 (hlo a)
    rw [← P.flipEnd_lowEnd (hA b) ⟨sideCount c a.1 - 1 - p, by omega⟩ (by simp only; omega)] at h₁
    have he : hi b = lo a := hn.time_unique (hhi b) h₁
    refine ⟨he, ?_⟩
    have hdiff : ¬(lo a < hi a ↔ hi b < lo b) := fun hs' => by
      have e := hn.end_eq_of_time_eq (hlo a) h₁ (hhi a) (t₂ := lo b)
        (by rw [flipEnd_flipEnd]; exact hlo b) (he ▸ hs')
      rw [P.flipEnd_lowEnd (hA b) ⟨sideCount c a.1 - 1 - p, by omega⟩ (by simp only; omega)] at e
      exact h.2 (P.endAt_inj e).1.symm
    rw [← not_iff_not (b := lo b < hi b), not_lt (a := lo b)]
    rcases (hne b).lt_or_gt with hb | hb <;> rcases (hne a).lt_or_gt with ha | ha <;>
      simp [ha, hb, hb.le, ha.not_gt, hb.not_gt, hb.not_ge] at hdiff ⊢
  let a₀ : A := ⟨k, rfl⟩
  set d : Bool := decide (lo a₀ < hi a₀) with hd
  have hdir : ∀ a : A, (lo a < hi a ↔ d = true) := by
    suffices key : ∀ x y, Relation.EqvGen T.gluing.NextCorner x y →
        ((Quot.mk _ x : T.gluing.Fan) = Quot.mk _ k ↔ (Quot.mk _ y : T.gluing.Fan) = Quot.mk _ k) ∧
        (∀ hx hy, (lo ⟨x, hx⟩ < hi ⟨x, hx⟩ ↔ lo ⟨y, hy⟩ < hi ⟨y, hy⟩)) from fun a => by
      rw [hd, decide_eq_true_eq]
      exact (key a.1 k (Quot.eqvGen_exact a.2)).2 a.2 rfl
    intro x y hxy
    induction hxy with
    | rel x y h =>
      exact ⟨by rw [show (Quot.mk _ x : T.gluing.Fan) = Quot.mk _ y from Quot.sound h],
        fun hx hy => (hstep ⟨x, hx⟩ ⟨y, hy⟩ h).2⟩
    | refl x => exact ⟨.rfl, fun _ _ => .rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => (ih.2 hx hy).symm⟩
    | trans x y z _ _ i₁ i₂ =>
      exact ⟨i₁.1.trans i₂.1, fun hx hz => (i₁.2 hx (i₁.1.1 hx)).trans (i₂.2 _ hz)⟩
  -- times running the way the segments turn
  set σ : ℝ → ℝ := fun t => if d then t else 1 - t with hσdef
  have hσ : ∀ a, σ (lo a) < σ (hi a) := fun a => by
    have := hdir a
    cases hd' : d
    · simp only [hσdef, hd', Bool.false_eq_true, if_false, iff_false, not_lt] at this ⊢
      linarith [lt_of_le_of_ne this (hne a).symm]
    · simp only [hσdef, hd', if_true, iff_true] at this ⊢
      exact this
  have hσI : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases hd' : d <;> simp only [hσdef, hd', Bool.false_eq_true, if_false, if_true]
    exacts [⟨by linarith [ht.2], by linarith [ht.1]⟩, ht]
  have hσ01 : ∀ t, t = 0 ∨ t = 1 → σ t = 0 ∨ σ t = 1 := by
    rintro t (rfl | rfl) <;> cases hd' : d <;>
      simp [hσdef, hd']
  -- the chain runs over the whole arc
  have hcov : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ a, σ (lo a) ≤ y ∧ y ≤ σ (hi a) := by
    intro y hy
    have : Nonempty A := ⟨a₀⟩
    obtain ⟨m, -, hm⟩ := (Finset.univ : Finset A).exists_max_image (fun a => σ (hi a))
      Finset.univ_nonempty
    have hm1 : σ (hi m) = 1 := by
      by_cases hb : T.gluing.IsBoundarySide (nextSide m.1)
      · have hs := sideCount_nextSide (c := c) m.1
        have := hA m
        have hb' := (T.gluing_isBoundaryEdge_iff _).1 hb
        have ht := hhi m
        rw [P.flipEnd_lowEnd (hA m) ⟨sideCount c (nextSide m.1) - 1 - p, by omega⟩
          (by simp only; omega)] at ht
        refine (hσ01 _ (IsNormal.time_eq_zero_or_one hG ht
          (by rw [P.endEdge_endAt]; exact hb'))).resolve_left fun h0 => ?_
        linarith [hσ m, (hσI _ (hlo m).1).1]
      · obtain ⟨b, hb⟩ := T.gluing.exists_prevCorner hb
        have hbA : (Quot.mk _ b : T.gluing.Fan) = Quot.mk _ k := (Quot.sound hb).trans m.2
        exfalso
        have := hm ⟨b, hbA⟩ (Finset.mem_univ _)
        rw [(hstep ⟨b, hbA⟩ m hb).1] at this
        linarith [hσ ⟨b, hbA⟩]
    obtain ⟨a, ha, hmin⟩ := (Finset.univ.filter fun a : A => y ≤ σ (hi a)).exists_min_image
      (fun a => σ (hi a)) ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [hy.2]⟩⟩
    refine ⟨a, le_of_not_gt fun hlt => ?_, (Finset.mem_filter.1 ha).2⟩
    by_cases hb : T.gluing.IsBoundarySide a.1
    · have := hA a
      rcases hσ01 _ (IsNormal.time_eq_zero_or_one hG (hlo a)
        (by rw [lowEnd, P.endEdge_endAt]; exact (T.gluing_isBoundaryEdge_iff _).1 hb)) with h0 | h0
      · linarith [hy.1]
      · linarith [hσ a, (hσI _ (hhi a).1).2]
    · obtain ⟨b, hb⟩ := T.gluing.exists_nextCorner hb
      have hbA : (Quot.mk _ b : T.gluing.Fan) = Quot.mk _ k := (Quot.sound hb).symm.trans a.2
      have he := (hstep a ⟨b, hbA⟩ hb).1
      have := hmin ⟨b, hbA⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [he]; exact hlt.le⟩)
      rw [he] at this
      linarith [hσ a]
  -- so it has all the segments of the arc
  have hall : ∀ (e : Σ k, (β k).End) (t : ℝ), G.IsTimeAt α i e t →
      ∃ a : A, e = P.lowEnd a.1 (hA a) ∨ e = flipEnd (P.lowEnd a.1 (hA a)) := by
    intro e t ht
    obtain ⟨t', ht'⟩ := hn.exists_time_flip ht
    obtain ⟨y, hy, hyF⟩ : ∃ y ∈ uIoo t t', ∀ a, y ≠ lo a ∧ y ≠ hi a := by
      obtain ⟨y, hy, hy'⟩ := ((Ioo_infinite (a := min t t') (b := max t t')
        (min_lt_max.2 (hn.time_flip_ne ht ht'))).sdiff
          ((finite_range lo).union (finite_range hi))).nonempty
      exact ⟨y, hy, fun a => ⟨fun h => hy' (.inl ⟨a, h.symm⟩), fun h => hy' (.inr ⟨a, h.symm⟩)⟩⟩
    have hyI : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨(le_min ht.1.1 ht'.1.1).trans_lt hy.1, hy.2.trans_le (max_le ht.1.2 ht'.1.2)⟩
    obtain ⟨a, h₁, h₂⟩ := hcov (σ y) (by
      cases hd' : d <;> simp only [hσdef, hd', Bool.false_eq_true, if_false, if_true]
      exacts [⟨by linarith [hyI.2], by linarith [hyI.1]⟩, hyI])
    have hya : y ∈ uIoo (lo a) (hi a) := by
      have := hσ a
      cases hd' : d <;>
        simp only [hσdef, hd', Bool.false_eq_true, if_false, if_true] at h₁ h₂ this
      · rw [uIoo_of_ge (by linarith)]
        exact ⟨lt_of_le_of_ne (by linarith) (hyF a).2.symm, lt_of_le_of_ne (by linarith) (hyF a).1⟩
      · rw [uIoo_of_le this.le]
        exact ⟨lt_of_le_of_ne h₁ (hyF a).1.symm, lt_of_le_of_ne h₂ (hyF a).2⟩
    refine ⟨a, ?_⟩
    obtain ⟨l, j, b⟩ := e
    generalize hX : P.lowEnd a.1 (hA a) = X
    have g₁ : G.IsTimeAt α i X (lo a) := hX ▸ hlo a
    have g₂ : G.IsTimeAt α i (flipEnd X) (hi a) := hX ▸ hhi a
    obtain ⟨l', j', b'⟩ := X
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj
      (hn.eq_of_mem_uIoo_times ht.1 ht'.1 g₁.1 g₂.1 ht.2 ht'.2 g₁.2 g₂.2 hy hya)
    obtain rfl := eq_of_heq hj
    rcases eq_or_ne b b' with rfl | hb
    · exact .inl rfl
    · refine .inr ?_
      obtain rfl : b = !b' := by revert hb; cases b <;> cases b' <;> simp
      rfl
  refine ⟨⟨d, fun l j b t t' ht ht' et et' hlt => ?_⟩, fun a q => ⟨fun ⟨hq, t, ht⟩ => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := hall ⟨l, (j, b)⟩ t ⟨ht, et⟩
    have g : G.IsTimeAt α i (flipEnd (⟨l, (j, b)⟩ : Σ k, (β k).End)) t' := ⟨ht', et'⟩
    have gt : G.IsTimeAt α i (⟨l, (j, b)⟩ : Σ k, (β k).End) t := ⟨ht, et⟩
    have f : Fin (Tp l).numFaces :=
      ⟨0, by rw [((hpiece l).numFaces_eq_one_and_side_injective (Tp l)).1]; exact one_pos⟩
    have hd' := hdir a
    have := hA a
    have hs := sideCount_nextSide (c := c) a.1
    have e₁ : (Tp (P.piece a.1.1)).endEdge (β (P.piece a.1.1)) (P.lowEnd a.1 (hA a)).2 =
        P.edge a.1.1 a.1.2 := (P.place a.1 _).2
    have e₂ : (Tp (P.piece a.1.1)).endEdge (β (P.piece a.1.1))
        (flipEnd (P.lowEnd a.1 (hA a))).2 = P.edge a.1.1 (a.1.2 + 1) := by
      refine Eq.trans ?_ (P.place (nextSide a.1) ⟨sideCount c (nextSide a.1) - 1 - p, by omega⟩).2
      exact congrArg _ (P.opp a.1 ⟨p, (hA a).trans_le (Nat.le_add_right _ _)⟩
        ⟨sideCount c (nextSide a.1) - 1 - p, by omega⟩ (hA a) (by simp only; omega)).symm
    rcases ha with ha | ha
    · have h₁ : t = lo a := hn.time_unique (ha ▸ gt) (hlo a)
      have h₂ : t' = hi a := hn.time_unique (ha ▸ g) (hhi a)
      have hdf : d = false := eq_false_of_ne_true fun h => (hd'.2 h).not_gt (h₁ ▸ h₂ ▸ hlt)
      obtain rfl : l = P.piece a.1.1 := congrArg Sigma.fst ha
      have hjb : (j, b) = (P.lowEnd a.1 (hA a)).2 := eq_of_heq (Sigma.mk.inj ha).2
      obtain ⟨δ, hδ⟩ := P.exists_shift a.1.1 f
      refine ⟨f, a.1.2 + δ, ?_, ?_⟩
      · rw [add_right_comm, ← hδ, ← e₂]
        simp only [hdf, Bool.false_eq_true, if_false, flipEnd, ← hjb]
        rfl
      · rw [← hδ, ← e₁]
        simp only [hdf, Bool.false_eq_true, if_false, ← hjb]
    · have h₁ : t = hi a := hn.time_unique (ha ▸ gt) (hhi a)
      have h₂ : t' = lo a :=
        hn.time_unique (by rw [ha, flipEnd_flipEnd] at g; exact g) (hlo a)
      have hdt : d = true := hd'.1 (h₁ ▸ h₂ ▸ hlt)
      obtain rfl : l = P.piece a.1.1 := congrArg Sigma.fst ha
      have hjb : (j, b) = (flipEnd (P.lowEnd a.1 (hA a))).2 := eq_of_heq (Sigma.mk.inj ha).2
      have hjb' : (j, !b) = (P.lowEnd a.1 (hA a)).2 := by
        obtain ⟨hj, hb⟩ := Prod.mk.inj hjb
        rw [hj, hb]
        simp only [Bool.not_not]
        rfl
      obtain ⟨δ, hδ⟩ := P.exists_shift a.1.1 f
      refine ⟨f, a.1.2 + δ, ?_, ?_⟩
      · rw [add_right_comm, ← hδ, ← e₂]
        simp only [hdt, if_true, ← hjb]
      · rw [← hδ, ← e₁]
        simp only [hdt, if_true, ← hjb']
  · obtain ⟨b, hb | hb⟩ := hall _ t ht
    · obtain ⟨rfl, hpq⟩ := P.endAt_inj hb
      exact ⟨b.2, hpq⟩
    · have := hA b
      have hs := sideCount_nextSide (c := c) b.1
      rw [P.flipEnd_lowEnd (hA b) ⟨sideCount c (nextSide b.1) - 1 - p, by omega⟩
        (by simp only; omega)] at hb
      obtain ⟨rfl, hpq⟩ := P.endAt_inj hb
      simp only at hpq
      omega
  · rintro ⟨ha, rfl⟩
    exact (P.isSegmentAt_iff_of_isChain hn hc hk ha).2 hki

/-- An arc through a chain turns one way. -/
theorem turnsOneWay_of_isChain (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {k : Fin T.numFaces × Fin 3} {p : ℕ} (hk : IsChain c k p)
    (hki : P.IsSegmentAt α i k p) : G.TurnsOneWay Tp α β i :=
  (P.turnsOneWay_and_iff_of_isChain hn hc hpiece hG hk hki).1

/-- The segments over an arc through a chain are those of the chain. -/
theorem isSegmentAt_iff (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    {k : Fin T.numFaces × Fin 3} {p : ℕ} (hk : IsChain c k p) (hki : P.IsSegmentAt α i k p)
    (a : Fin T.numFaces × Fin 3) (q : ℕ) :
    P.IsSegmentAt α i a q ↔ (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k ∧ q = p :=
  (P.turnsOneWay_and_iff_of_isChain hn hc hpiece hG hk hki).2 a q

/-- An arc that turns one way runs through a chain. -/
theorem exists_isChain (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hi : G.TurnsOneWay Tp α β i) : ∃ k p, IsChain c k p ∧ P.IsSegmentAt α i k p := by
  obtain ⟨e, t, ht⟩ := exists_end_of_arc hn i
  obtain ⟨k, p, hp, he⟩ := P.exists_lowEnd e
  have hseg : P.IsSegmentAt α i k p := by
    rcases he with he | he
    · exact ⟨hp, t, he ▸ ht⟩
    · obtain ⟨t', ht'⟩ := hn.exists_time_flip ht
      exact ⟨hp, t', he ▸ ht'⟩
  refine ⟨k, p, fun a ha => ?_, hseg⟩
  suffices key : ∀ x y, Relation.EqvGen T.gluing.NextCorner x y →
      (P.IsSegmentAt α i x p ↔ P.IsSegmentAt α i y p) from
    ((key a k (Quot.eqvGen_exact ha)).2 hseg).1
  intro x y hxy
  induction hxy with
  | rel x y h => exact P.isSegmentAt_iff_of_nextCorner hn hc hpiece hi h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ i₁ i₂ => exact i₁.trans i₂

/-- A chain in a fan that is not a cycle lies over an arc. -/
theorem exists_arc_of_isChain (hG : G.IsCompatible T Tp π) {k : Fin T.numFaces × Fin 3} {p : ℕ}
    (hk : IsChain c k p) (hcyc : ¬Relation.TransGen T.gluing.NextCorner k k) :
    ∃ i, P.IsSegmentAt α i k p := by
  obtain ⟨a, ha, hfirst⟩ := T.gluing.exists_first_corner hcyc
  have hpa := hk a ha
  have hb : T.gluing.IsBoundarySide (nextSide a) := by
    by_contra h
    obtain ⟨b, hb⟩ := T.gluing.exists_prevCorner h
    exact hfirst b hb
  have hs := sideCount_nextSide (c := c) a
  set e := P.endAt (nextSide a) ⟨sideCount c (nextSide a) - 1 - p, by omega⟩ with he
  -- a point over a boundary edge is the end of an arc
  have hmem : G.framedProj e.1 ((β e.1).endPoint e.2) ∈ α.support :=
    (hn.isPreimage e.1).subset ((β e.1).endPoint_mem_support e.2)
  have hbd : (𝓡∂ 2).IsBoundaryPoint (G.proj e.1 ((β e.1).endPoint e.2).proj.1) := by
    refine ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
      ((T.gluing_isBoundaryEdge_iff _).1 hb ?_)
    show _ ∈ (T.edge (T.side (nextSide a).1 (nextSide a).2)).inner
    rw [← P.endEdge_endAt]
    exact (hG.1 _ _).subset ⟨_, (Tp _).endEdge_eq_iff.1 rfl, rfl⟩
  obtain ⟨q, hq⟩ := α.exists_endPoint_of_mem_support hmem hbd
  refine ⟨q.1, (P.isSegmentAt_iff_of_isChain hn hc hk ha).1 ⟨hpa, ?_⟩⟩
  obtain ⟨t, ht⟩ := hn.exists_time_flip (i := q.1) (e := e)
    (t := endTime q.2) ⟨endTime_mem _, congrArg (fun z : FramedPoint S.punctured => z.proj.1) hq⟩
  refine ⟨t, ?_⟩
  rwa [he, ← P.flipEnd_lowEnd hpa _ (by simp only; omega), flipEnd_flipEnd] at ht

end SideCoordinates

end SurfaceGluing

end Canon

end
