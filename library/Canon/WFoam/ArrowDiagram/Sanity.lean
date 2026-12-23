import Canon.WFoam.ArrowDiagram
import Canon.Lemmas.WFoam.ArrowEdgeWens
import Canon.Lemmas.WFoam.ArrowOneChord
import Canon.Lemmas.WFoam.CappedChain
import Canon.Lemmas.WFoam.Valid

/-!
# Tests for the operations and relations of arrow diagrams on foam skeleta

Values of the orientation switch, the unzip, the deletion and wenjugation on small arrow
diagrams, with the cases where the unzip does not apply, the number `2 ^ k` of terms of an
unzip, and wenjugation as an involution. The source unzips an edge with wens after moving the
wens away by the wen relations; the unzip agrees with this, in two examples and for every edge.
The tests of the relations are the terms of TC, 4T, RI, VI and CP,
instances of every relation, and combinations of diagrams that are not relations: a single
arrow, an arrow tail next to a cap, and the difference of W² in the oriented version, whose
relations restrict to those among diagrams without wens, the source's presentation. A
further section derives from the Flip Relations that a wen passes an arrow diagram `D` on one
strand at the price of wenjugation: the diagram with the wen before `D` is the wenjugate of
`D` followed by the wen. A section treats RI, the equality of the two short arrows: on
skeleta without wens the short arrow on a strand is not a combination of relations, and on a
strand that runs to a cap both diagrams with one arrow are. The last two sections use the
weights of `Canon.Lemmas.WFoam.ArrowOneChord`. Without RI (the full version `𝒜ʷ`) the two
short arrows differ and the one-wheel on a capped strand is not a combination of relations,
as in the source's Lemma 4.5. With or without RI and with or without wens, an arrow whose
tail stands next to a cap and the short arrow on a strand are not combinations of relations,
and neither are wheels with two or more arrows on a capped strand, nor the difference of two
diagrams that differ by the exchange of two neighbouring heads.
-/

namespace WFoamB

namespace ArrowSanity

open Diagram

/-- One strand, from the tangle end `0` to the tangle end `1`, with the word `w`, in a
diagram with `n` arrows. -/
def strandWith (w : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] (List.replicate n ())

/-- Two strands, from the tangle end `0` to `2` with the word `w₀` and from `1` to `3` with
the word `w₁`, in a diagram with `n` arrows. -/
def twoStrands (w₀ w₁ : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [] 0 [(End.tangle 0, w₀, End.tangle 2), (End.tangle 1, w₁, End.tangle 3)] []
    (List.replicate n ())

/-- A vertex of type `t` at which two edges merge: the outer edge comes from the tangle end
`0` with the word `wo`, the inner edge from the tangle end `1` with the word `wi`, and the
stem runs to a cap with the word `ws`; a further strand from the tangle end `2` to `3`
carries the word `we`. The diagram has `n` arrows. -/
def cappedVertex (t : Bool) (wo wi ws we : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [t] 1 [(End.tangle 0, wo, End.leg 0 2), (End.tangle 1, wi, End.leg 0 1),
    (End.leg 0 0, ws, End.cap 0), (End.tangle 2, we, End.tangle 3)] [] (List.replicate n ())

/-- Two capped strands, from the tangle end `0` to the cap `1` with the word `w₀` and from
the tangle end `1` to the cap `0` with the word `w₁`, and a strand from the tangle end `2` to
`3` with the word `we`, in a diagram with `n` arrows. -/
def twoCaps (w₀ w₁ we : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [] 2 [(End.tangle 0, w₀, End.cap 1), (End.tangle 1, w₁, End.cap 0),
    (End.tangle 2, we, End.tangle 3)] [] (List.replicate n ())

/-- A vertex of type `t` with three edges to the boundary: the outer edge from the tangle end
`0` with the word `wo`, the inner edge from the tangle end `1` with the word `wi`, the stem to
the tangle end `2` with the word `ws`. No arrows. -/
def vertexWith (t : Bool) (wo wi ws : List Mark) : Diagram Unit :=
  Diagram.mk 3 [t] 0 [(End.tangle 0, wo, End.leg 0 2), (End.tangle 1, wi, End.leg 0 1),
    (End.leg 0 0, ws, End.tangle 2)] [] []

/-- Two vertices joined by their stems, which carry the word `ws`: at the first vertex the
outer edge comes from the tangle end `0` and the inner edge from the tangle end `1`, at the
second vertex the inner edge leaves to the tangle end `2` and the outer edge to the tangle
end `3`. The diagram has `n` arrows. -/
def zipEdge (ws : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, ws, End.leg 1 0), (End.leg 1 1, [], End.tangle 2),
    (End.leg 1 2, [], End.tangle 3)] [] (List.replicate n ())

/-- Two strands, from the tangle end `0` to `3` with the word `wo` and from `1` to `2` with
the word `wi`, in a diagram with `n` arrows. -/
def outerInner (wo wi : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [] 0 [(End.tangle 0, wo, End.tangle 3), (End.tangle 1, wi, End.tangle 2)] []
    (List.replicate n ())

/-- A vertex whose stem comes from a cap with the word `ws`; the inner edge leaves to the
tangle end `1` with the word `wi`, the outer edge to the tangle end `0` with the word `wo`,
and a further strand from the tangle end `2` to `3` carries the word `we`. -/
def capToVertex (ws wi wo we : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [false] 1 [(End.cap 0, ws, End.leg 0 0), (End.leg 0 1, wi, End.tangle 1),
    (End.leg 0 2, wo, End.tangle 0), (End.tangle 2, we, End.tangle 3)] [] (List.replicate n ())

/-! ### The auxiliary operations -/

/-- Switching a strand with one arrow end reverses it and gives the sign `-1`. -/
theorem aux_switch_one_end :
    ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0))) (twoStrands [Mark.over 0] [Mark.under 0] 1) =
      [(-1, Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()])] := by
  decide

/-- Switching a strand with two arrow ends reverses their order and gives the sign `1`. -/
theorem aux_switch_two_ends :
    ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 1))) (strandWith [Mark.over 0, Mark.under 0] 1) =
      [(1, Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [()])]
        := by
  decide

/-- Switching a strand twice gives the diagram back, with the sign `1`. -/
theorem aux_switch_switch :
    (ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0)))
        (twoStrands [Mark.over 0] [Mark.under 0] 1)).flatMap
      (fun t => (ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0))) t.2).map
        fun s => (t.1 * s.1, s.2)) =
      [(1, twoStrands [Mark.over 0] [Mark.under 0] 1)] := by
  decide

/-- The disc unzip of a capped stem with one arrow head: the head goes to the inner copy or
to the outer copy, the inner copy ends at the old cap and the outer copy at a new one. -/
theorem aux_unzip_disc :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) =
      [(1, twoCaps [] [Mark.under 0] [Mark.over 0] 1),
        (1, twoCaps [Mark.under 0] [] [Mark.over 0] 1)] := by
  decide

/-- The unzip of an edge with two arrow ends is a sum of four diagrams. -/
theorem aux_unzip_two_ends :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [] [] [Mark.under 0, Mark.over 0] [] 1) =
      [(1, twoCaps [] [Mark.under 0, Mark.over 0] [] 1),
        (1, twoCaps [Mark.under 0] [Mark.over 0] [] 1),
        (1, twoCaps [Mark.over 0] [Mark.under 0] [] 1),
        (1, twoCaps [Mark.under 0, Mark.over 0] [] [] 1)] := by
  decide

/-- The unzip keeps the arrow ends on the edges that continue the two copies, and puts a wen
of the unzipped edge on both copies. -/
theorem aux_unzip_wen :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [Mark.over 0] [Mark.under 0] [Mark.wen] [] 1) =
      [(1, twoCaps [Mark.over 0, Mark.wen] [Mark.under 0, Mark.wen] [] 1)] := by
  decide

/-- The unzip of a capped stem with a wen followed by an arrow head: the wen goes to both
copies, before the head on the copy that receives it. -/
theorem aux_unzip_wen_head :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [] [] [Mark.wen, Mark.under 0] [Mark.over 0] 1) =
      [(1, twoCaps [Mark.wen] [Mark.wen, Mark.under 0] [Mark.over 0] 1),
        (1, twoCaps [Mark.wen, Mark.under 0] [Mark.wen] [Mark.over 0] 1)] := by
  decide

/-- The unzip of an edge between the stems of two vertices: the inner edges are joined
through the inner copy and the outer edges through the outer copy, and the two ends of the
arrow are distributed in the four possible ways. -/
theorem aux_unzip_edge :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (zipEdge [Mark.under 0, Mark.over 0] 1) =
      [(1, outerInner [] [Mark.under 0, Mark.over 0] 1),
        (1, outerInner [Mark.under 0] [Mark.over 0] 1),
        (1, outerInner [Mark.over 0] [Mark.under 0] 1),
        (1, outerInner [Mark.under 0, Mark.over 0] [] 1)] := by
  decide

/-- The unzip agrees with pushing wens off the edge at a vertex, so a wen that goes to both
copies is the right one.  For two vertices of one type joined by an edge that carries a wen and
an arrow, with a wen on each other edge at the first vertex, TV removes the three wens and makes
the types opposite; the unzip of the result is the unzip of the diagram with W² applied to
every term. -/
theorem aux_unzip_wen_pushed_off :
    let d := Diagram.mk 4 [false, false] 0 [(End.tangle 0, [Mark.wen], End.leg 0 2),
      (End.tangle 1, [Mark.wen], End.leg 0 1),
      (End.leg 0 0, [Mark.wen, Mark.under 0, Mark.over 0], End.leg 1 0),
      (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] [()]
    let d' := zipEdge [Mark.under 0, Mark.over 0] 1
    d' ∈ ArrowRel.wenMoves d ∧
      (∀ t ∈ ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) d,
        t.2.mapWords dropWens ∈ ArrowRel.wenMoves t.2) ∧
      (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) d).map
          (fun t => (t.1, t.2.mapWords dropWens)) =
        ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) d' := by
  decide

/-- The unzip agrees with pushing a wen off a capped stem: CW removes a wen next to the cap, and
the unzip of the result is the unzip of the diagram with CW applied at both new caps of every
term. -/
theorem aux_unzip_wen_capped :
    let d := cappedVertex true [] [] [Mark.under 0, Mark.wen] [Mark.over 0] 1
    let d' := cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1
    d' ∈ ArrowRel.wenMoves d ∧
      (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) d).map
          (fun t => (t.1, dropAt (End.cap 1) (dropAt (End.cap 0) t.2))) =
        ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) d' := by
  decide

/-- The unzip does not see how wens are moved: where the relations turn a valid diagram `d` into a
multiple of a valid diagram `d'`, for instance by moving the wens of an edge to other edges or by
removing them, they turn the unzip of `d` into the same multiple of the unzip of `d'`. -/
theorem aux_unzip_congr (K : Type*) [Field K] (o : Bool) (ε : End) {d d' : Diagram Unit}
    (hd : d.Valid) (hd' : d'.Valid) {s : K}
    (h : Finsupp.single d 1 - Finsupp.single d' s ∈ Submodule.span K (ArrowRel K o)) :
    ArrowRel.formalSum K (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl ε))) d) -
        s • ArrowRel.formalSum K (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl ε))) d') ∈
      Submodule.span K (ArrowRel K o) :=
  ArrowSpace.formalSum_aux_sub_mem_span K o _ hd hd' h

/-- **An edge with wens is unzipped as if its wens had been moved away first**, for an edge between
the stems of two vertices with any wens and arrow ends on it. The relations turn the diagram, up to
a sign `s`, into one whose edge has no wens; the edge can be unzipped in both or in neither, in the
second one only if the two vertices are of different types; and the two unzips agree up to `s`. -/
theorem aux_unzip_edge_wens (K : Type*) [Field K] {d : Diagram Unit} (hd : d.Valid) {v v' : ℕ}
    (hv : v ≠ v') {w : List Mark}
    (hw : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    ∃ (s : ℤ) (d' : Diagram Unit) (u : List Mark), (s = 1 ∨ s = -1) ∧ d'.Valid ∧
      d'.strandFrom (End.leg v 0) = some (End.leg v 0, u, End.leg v' 0) ∧ Mark.wen ∉ u ∧
      (EdgeUnzippable v v' d ↔ EdgeUnzippable v v' d') ∧
      (EdgeUnzippable v v' d' → d'.vertices.getD v true ≠ d'.vertices.getD v' true) ∧
      Finsupp.single d (1 : K) - Finsupp.single d' (s : K) ∈
        Submodule.span K (ArrowRel K false) ∧
      ArrowRel.formalSum K (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) d) -
          (s : K) • ArrowRel.formalSum K
            (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) d') ∈
        Submodule.span K (ArrowRel K false) := by
  obtain ⟨s, d', u, hs, hd', hp, hu, hwen, hr⟩ :=
    ArrowSpace.exists_stem_without_wens K hd hw (Or.inl ⟨v', hv, rfl⟩)
  refine ⟨s, d', u, hs, hd', hu, hwen, hp.edgeUnzippable_iff hd.1 hd'.1 v v', ?_, hr,
    aux_unzip_congr K false _ hd hd' hr⟩
  rintro ⟨-, -, -, -, -, u', hu', ht⟩ he
  rw [hu] at hu'
  cases hu'
  have h0 : wenCount u = 0 := List.count_eq_zero.2 hwen
  have := ht.1 he
  omega

/-- The same for a capped edge: the relations remove its wens, up to a sign `s`, and the unzip of
the diagram is `s` times the unzip of the one without wens on the edge. -/
theorem aux_unzip_cap_wens (K : Type*) [Field K] {d : Diagram Unit} (hd : d.Valid) {v c : ℕ}
    {w : List Mark} (hw : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) :
    ∃ (s : ℤ) (d' : Diagram Unit) (u : List Mark), (s = 1 ∨ s = -1) ∧ d'.Valid ∧
      d'.strandFrom (End.leg v 0) = some (End.leg v 0, u, End.cap c) ∧ Mark.wen ∉ u ∧
      (DiscUnzippable v c d ↔ DiscUnzippable v c d') ∧
      Finsupp.single d (1 : K) - Finsupp.single d' (s : K) ∈
        Submodule.span K (ArrowRel K false) ∧
      ArrowRel.formalSum K (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) d) -
          (s : K) • ArrowRel.formalSum K
            (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) d') ∈
        Submodule.span K (ArrowRel K false) := by
  obtain ⟨s, d', u, hs, hd', hp, hu, hwen, hr⟩ :=
    ArrowSpace.exists_stem_without_wens K hd hw (Or.inr ⟨c, rfl⟩)
  exact ⟨s, d', u, hs, hd', hu, hwen, hp.discUnzippable_iff hd.1 hd'.1 v c, hr,
    aux_unzip_congr K false _ hd hd' hr⟩

/-- The same unzip, named by the stem end of the second vertex. -/
theorem aux_unzip_edge_other_end :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 1 0)))) (zipEdge [Mark.under 0] 1) =
      ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) (zipEdge [Mark.under 0] 1) := by
  decide

/-- The disc unzip of a stem that runs from a cap to its vertex: the arrow ends of the inner
and the outer edge stay behind those of the two copies, and no sign appears. -/
theorem aux_unzip_disc_reversed :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (capToVertex [Mark.under 0, Mark.wen] [Mark.over 1] [Mark.under 1] [Mark.over 0] 2) =
      [(1, Diagram.mk 4 [] 2 [(End.cap 1, [Mark.wen, Mark.under 1], End.tangle 0),
        (End.cap 0, [Mark.under 0, Mark.wen, Mark.over 1], End.tangle 1),
        (End.tangle 2, [Mark.over 0], End.tangle 3)] [] [(), ()]),
        (1, Diagram.mk 4 [] 2 [(End.cap 1, [Mark.under 0, Mark.wen, Mark.under 1], End.tangle 0),
          (End.cap 0, [Mark.wen, Mark.over 1], End.tangle 1),
          (End.tangle 2, [Mark.over 0], End.tangle 3)] [] [(), ()])] := by
  decide

/-- At an end that is not the stem of a vertex the unzip returns the diagram. -/
theorem aux_unzip_tangle (i : ℕ) (d : Diagram Unit) :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.tangle i)))) d = [(1, d)] :=
  rfl

/-- The deletion of a strand that carries an arrow end gives zero. -/
theorem aux_delete_arrow :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))))
        (twoStrands [Mark.over 0] [Mark.under 0] 1) = [] := by
  decide

/-- The deletion of a strand without arrow ends removes it and renumbers the tangle ends. -/
theorem aux_delete_bare :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 1))))
        (twoStrands [Mark.over 0, Mark.under 0] [] 1) =
      [(1, strandWith [Mark.over 0, Mark.under 0] 1)] := by
  decide

/-- The deletion of a strand that carries a wen and no arrow end removes it: a wen belongs to the
skeleton. -/
theorem aux_delete_wen :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 1))))
        (twoStrands [Mark.over 0, Mark.under 0] [Mark.wen] 1) =
      [(1, strandWith [Mark.over 0, Mark.under 0] 1)] := by
  decide

/-- An edge that ends at a vertex is not deleted. -/
theorem aux_delete_leg :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) (vertexWith true [] [] []) =
      [(1, vertexWith true [] [] [])] := by
  decide

/-- An edge that ends at a vertex is not deleted either when it carries an arrow end: only on a long
strand does an arrow end give zero. -/
theorem aux_delete_leg_arrow :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))))
        (cappedVertex true [Mark.under 0] [] [] [Mark.over 0] 1) =
      [(1, cappedVertex true [Mark.under 0] [] [] [Mark.over 0] 1)] := by
  decide

/-- Wenjugation of a diagram with one arrow: the sign `-1`, and the vertex changes type. -/
theorem aux_wenjugate_one :
    ArrowOp.aux (Sum.inr ()) (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) =
      [(-1, cappedVertex false [] [] [Mark.under 0] [Mark.over 0] 1)] := by
  decide

/-- Wenjugation of a diagram with two arrows has the sign `1`. -/
theorem aux_wenjugate_two :
    ArrowOp.aux (Sum.inr ())
        (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) =
      [(1, twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2)] := by
  decide

/-- Wenjugation of a diagram with two vertices of different types and one arrow: the sign
`-1` of the one tail, and both vertices change type. -/
theorem aux_wenjugate_zipEdge :
    ArrowOp.aux (Sum.inr ()) (zipEdge [Mark.under 0, Mark.over 0] 1) =
      [(-1, Diagram.mk 4 [false, true] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [Mark.under 0, Mark.over 0], End.leg 1 0),
        (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] [()])] := by
  decide

/-- Wenjugation is an involution: applied twice to a diagram with two vertices of different
types and one arrow it gives the diagram back, with the sign `1`. -/
theorem aux_wenjugate_wenjugate :
    (ArrowOp.aux (Sum.inr ()) (zipEdge [Mark.under 0, Mark.over 0] 1)).flatMap
      (fun t => (ArrowOp.aux (Sum.inr ()) t.2).map fun s => (t.1 * s.1, s.2)) =
      [(1, zipEdge [Mark.under 0, Mark.over 0] 1)] := by
  decide

/-- The deletion of a strand that carries an arrow head gives zero, as for a tail. -/
theorem aux_delete_head :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 1))))
        (twoStrands [Mark.over 0] [Mark.under 0] 1) = [] := by
  decide

/-- The edge between the stems of two vertices of the same type, without a wen, is not
unzipped: the diagram is returned unchanged. -/
theorem aux_unzip_edge_equal_types :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (Diagram.mk 4 [true, true] 0 [(End.tangle 0, [], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [Mark.under 0, Mark.over 0], End.leg 1 0),
          (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] [()]) =
      [(1, Diagram.mk 4 [true, true] 0 [(End.tangle 0, [], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [Mark.under 0, Mark.over 0], End.leg 1 0),
          (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] [()])] := by
  decide

/-- The edge between the stems of two vertices of the same type with one wen on it is
unzipped, and the wen goes to both copies. -/
theorem aux_unzip_edge_equal_types_wen :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (Diagram.mk 4 [true, true] 0 [(End.tangle 0, [], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [Mark.wen], End.leg 1 0),
          (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] []) =
      [(1, outerInner [Mark.wen] [Mark.wen] 0)] := by
  decide

/-- The edge between the stems of two vertices of different types is not unzipped when an
edge at the second vertex points the wrong way (its inner edge stops at the vertex): the
diagram is returned unchanged. -/
theorem aux_unzip_edge_wrong_direction :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [Mark.under 0, Mark.over 0], End.leg 1 0),
          (End.tangle 2, [], End.leg 1 1), (End.leg 1 2, [], End.tangle 3)] [] [()]) =
      [(1, Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [Mark.under 0, Mark.over 0], End.leg 1 0),
          (End.tangle 2, [], End.leg 1 1), (End.leg 1 2, [], End.tangle 3)] [] [()])] := by
  decide

/-- A capped edge is not unzipped, from either of its ends, when an edge at its vertex points the
wrong way: the diagram is returned unchanged. -/
theorem aux_unzip_disc_wrong_direction :
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.leg 0 1, [], End.tangle 1),
          (End.leg 0 0, [Mark.under 0, Mark.over 0], End.cap 0)] [] [()]) =
      [(1, Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.leg 0 1, [], End.tangle 1),
          (End.leg 0 0, [Mark.under 0, Mark.over 0], End.cap 0)] [] [()])] ∧
    ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.leg 0 1, [], End.tangle 1),
          (End.cap 0, [Mark.under 0, Mark.over 0], End.leg 0 0)] [] [()]) =
      [(1, Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.leg 0 1, [], End.tangle 1),
          (End.cap 0, [Mark.under 0, Mark.over 0], End.leg 0 0)] [] [()])] := by
  decide

/-- The number of ways to distribute the marks of a word between two copies of its edge is
`2 ^ k`, where `k` is the number of arrow ends of the word. -/
theorem splitWord_length (w : List Mark) :
    (ArrowOp.splitWord w).length = 2 ^ (w.length - wenCount w) := by
  induction w with
  | nil => simp [ArrowOp.splitWord, wenCount]
  | cons x t ih =>
    by_cases hx : x = Mark.wen
    · subst hx
      simp [ArrowOp.splitWord, wenCount, ih]
    · have hle : wenCount t ≤ t.length := List.count_le_length
      have : (x :: t).length - wenCount (x :: t) = (t.length - wenCount t) + 1 := by
        simp only [wenCount, List.length_cons] at hle ⊢
        rw [List.count_cons_of_ne hx]
        omega
      rw [this, pow_succ]
      simp [ArrowOp.splitWord, hx, ih, List.length_flatMap]

/-- The disc unzip of a capped stem with `k` arrow ends on it is a sum of `2 ^ k` diagrams,
whatever the word on the stem. -/
theorem aux_unzip_disc_length (w we : List Mark) (n : ℕ) :
    (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [] [] w we n)).length = 2 ^ (w.length - wenCount w) := by
  rw [← splitWord_length]
  have h1 : (cappedVertex true [] [] w we n).strandFrom (End.leg 0 0) =
      some (End.leg 0 0, w, End.cap 0) := rfl
  have h2 : DiscUnzippable 0 0 (cappedVertex true [] [] w we n) := ⟨rfl, rfl, w, h1⟩
  simp only [ArrowOp.aux, ArrowOp.unzip, if_true, h1, ArrowOp.unzipFrom, if_pos h2,
    List.length_map]

/-! ### The terms of the relations -/

/-- The diagram of CP: the head of the arrow is put next to the cap. -/
theorem cpTerm_cappedVertex :
    ArrowRel.cpTerm (cappedVertex true [Mark.under 0] [] [] [Mark.over 0] 1) 0 0 =
      cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1 := by
  decide

/-- The wen moves that keep the sign, on a strand: a wen passes a head, and the first pair
of neighbouring wens is removed. -/
theorem wenMoves_strand :
    ArrowRel.wenMoves
        (strandWith [Mark.over 0, Mark.wen, Mark.under 0, Mark.wen, Mark.wen] 1) =
      [strandWith [Mark.over 0, Mark.under 0, Mark.wen, Mark.wen, Mark.wen] 1,
        strandWith [Mark.over 0, Mark.wen, Mark.under 0] 1] := by
  decide

/-- No wen move applies at a vertex when only two of its edges carry a wen. -/
theorem wenMoves_two_wens :
    ArrowRel.wenMoves (vertexWith true [Mark.wen] [Mark.wen] []) =
      [vertexWith true [Mark.wen] [Mark.wen] []] := by
  decide

/-- The wen move for a tail: only a wen immediately before the tail passes it. -/
theorem wenTailMoves_strand :
    ArrowRel.wenTailMoves (strandWith [Mark.wen, Mark.over 0, Mark.wen, Mark.under 0] 1) =
      [strandWith [Mark.over 0, Mark.wen, Mark.wen, Mark.under 0] 1] := by
  decide

/-! ### Instances of the relations -/

/-- A combination with the coefficients `1` and `-1` is a difference. -/
theorem formalSum_pair (K : Type*) [Field K] (a b : Diagram Unit) :
    ArrowRel.formalSum K [(1, a), (-1, b)] = Finsupp.single a 1 - Finsupp.single b 1 := by
  simp [ArrowRel.formalSum, sub_eq_add_neg]

/-- TC: the two terms of the relation are the tail of the arrow `0` before and after the
tail of the arrow `1`, with opposite signs, so two neighbouring tails may be exchanged. -/
theorem tc_mem (K : Type*) [Field K] (o : Bool) :
    ArrowRel.tcTerms (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2)
          0 1 =
        [(1, twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2),
          (-1, twoStrands [Mark.over 1, Mark.over 0] [Mark.under 0, Mark.under 1] 2)] ∧
      Finsupp.single (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) 1 -
          Finsupp.single
            (twoStrands [Mark.over 1, Mark.over 0] [Mark.under 0, Mark.under 1] 2) 1 ∈
        ArrowRel K o := by
  have hv : ArrowRel.tcTerms
      (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) 0 1 =
      [(1, twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2),
        (-1, twoStrands [Mark.over 1, Mark.over 0] [Mark.under 0, Mark.under 1] 2)] := by
    decide
  refine ⟨hv, ?_⟩
  rw [← formalSum_pair, ← hv]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    ⟨_, 0, 1, by decide, by decide, by decide, by decide, Or.inl rfl⟩)))))

/-- 4T, for an arrow from the first strand whose head stands next to an end of a second
arrow from the first strand to the second: the four terms of the relation have the head of
the arrow `0` on both sides of the tail of the arrow `1`, then on both sides of its head. -/
theorem fourT_mem (K : Type*) [Field K] (o : Bool) :
    ArrowRel.fourTTerms
          (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) 0 1 =
        [(1, twoStrands [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2),
          (-1, twoStrands [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2),
          (1, twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2),
          (-1, twoStrands [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] 2)] ∧
      Finsupp.single (twoStrands [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2) 1 -
          Finsupp.single
            (twoStrands [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2) 1 +
        (Finsupp.single
            (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) 1 -
          Finsupp.single
            (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] 2) 1) ∈
        ArrowRel K o := by
  have fourTTerms_twoStrands : ArrowRel.fourTTerms
      (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) 0 1 =
      [(1, twoStrands [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2),
        (-1, twoStrands [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2),
        (1, twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2),
        (-1, twoStrands [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] 2)] := by
    decide
  refine ⟨fourTTerms_twoStrands, ?_⟩
  have h : ArrowRel.formalSum K (ArrowRel.fourTTerms
      (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) 0 1) ∈
      ArrowRel K o :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨_, 0, 1, by decide, by decide, by decide, by decide, Or.inr rfl⟩)))))
  rw [fourTTerms_twoStrands] at h
  convert h using 1
  simp [ArrowRel.formalSum, sub_eq_add_neg, add_assoc]

/-- The diagrams of this 4T relation: the head of the arrow `0` is before or after the tail of the
arrow `1`, or before or after its head. -/
def fourTDiagram : Fin 4 → Diagram Unit :=
  ![twoStrands [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2,
    twoStrands [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2,
    twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2,
    twoStrands [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] 2]

/-- 4T in short: the two differences of these diagrams add up to a relation. -/
theorem fourTDiagram_mem (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (fourTDiagram 0) 1 - Finsupp.single (fourTDiagram 1) 1 +
      (Finsupp.single (fourTDiagram 2) 1 - Finsupp.single (fourTDiagram 3) 1) ∈ ArrowRel K o :=
  (fourT_mem K o).2

/-- RI: the two terms of the relation are the head of an arrow before and after its own
tail, with opposite signs, so a short arrow equals its reverse. -/
theorem ri_mem (K : Type*) [Field K] (o : Bool) :
    ArrowRel.riTerms (strandWith [Mark.over 0, Mark.under 0] 1) 0 =
        [(1, strandWith [Mark.under 0, Mark.over 0] 1),
          (-1, strandWith [Mark.over 0, Mark.under 0] 1)] ∧
      Finsupp.single (strandWith [Mark.under 0, Mark.over 0] 1) 1 -
          Finsupp.single (strandWith [Mark.over 0, Mark.under 0] 1) 1 ∈ ArrowRel K o := by
  have riTerms_strand : ArrowRel.riTerms (strandWith [Mark.over 0, Mark.under 0] 1) 0 =
      [(1, strandWith [Mark.under 0, Mark.over 0] 1),
        (-1, strandWith [Mark.over 0, Mark.under 0] 1)] := by
    decide
  refine ⟨riTerms_strand, ?_⟩
  rw [← formalSum_pair, ← riTerms_strand]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, _, 0, by decide, by decide, rfl⟩))))

/-- VI: the three terms of the relation for an arrow tail are the tail on the stem, which
points away from the vertex, with the sign `-1`, and on the inner and the outer edge, which
point towards it, with the sign `1`, on each edge as the mark next to the vertex; so a tail on
the stem equals the sum of the same tail on the inner edge and on the outer edge. -/
theorem vi_mem (K : Type*) [Field K] (o : Bool) :
    ArrowRel.viTerms (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 0
          (Mark.over 0) =
        [(-1, cappedVertex true [] [] [Mark.over 0, Mark.under 0] [] 1),
          (1, cappedVertex true [] [Mark.over 0] [Mark.under 0] [] 1),
          (1, cappedVertex true [Mark.over 0] [] [Mark.under 0] [] 1)] ∧
      Finsupp.single (cappedVertex true [] [Mark.over 0] [Mark.under 0] [] 1) 1 +
          Finsupp.single (cappedVertex true [Mark.over 0] [] [Mark.under 0] [] 1) 1 -
        Finsupp.single (cappedVertex true [] [] [Mark.over 0, Mark.under 0] [] 1) 1 ∈
        ArrowRel K o := by
  have viTerms_cappedVertex : ArrowRel.viTerms
      (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 0 (Mark.over 0) =
      [(-1, cappedVertex true [] [] [Mark.over 0, Mark.under 0] [] 1),
        (1, cappedVertex true [] [Mark.over 0] [Mark.under 0] [] 1),
        (1, cappedVertex true [Mark.over 0] [] [Mark.under 0] [] 1)] := by
    decide
  refine ⟨viTerms_cappedVertex, ?_⟩
  have h : ArrowRel.formalSum K (ArrowRel.viTerms
      (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 0 (Mark.over 0)) ∈
      ArrowRel K o :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨_, 0, Mark.over 0, by decide, by decide, by decide,
      by decide, rfl⟩)))
  rw [viTerms_cappedVertex] at h
  convert h using 1
  simp only [ArrowRel.formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_one, Finsupp.single_neg, add_zero, sub_eq_add_neg]
  exact add_comm _ _

/-- VI for a head, on the vertex of `vi_mem`: an arrow head next to the vertex satisfies the same
relation as a tail. -/
theorem vi_mem_head (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (cappedVertex true [] [Mark.under 0] [] [Mark.over 0] 1) 1 +
          Finsupp.single (cappedVertex true [Mark.under 0] [] [] [Mark.over 0] 1) 1 -
        Finsupp.single (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 1 ∈
      ArrowRel K o := by
  have e : ArrowRel.viTerms (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 0
      (Mark.under 0) = [(-1, cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1),
        (1, cappedVertex true [] [Mark.under 0] [] [Mark.over 0] 1),
        (1, cappedVertex true [Mark.under 0] [] [] [Mark.over 0] 1)] := by
    decide
  have h : ArrowRel.formalSum K (ArrowRel.viTerms
      (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 0 (Mark.under 0)) ∈
      ArrowRel K o :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨_, 0, Mark.under 0, by decide, by decide, by decide,
      by decide, rfl⟩)))
  rw [e] at h
  convert h using 1
  simp only [ArrowRel.formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_one, Finsupp.single_neg, add_zero, sub_eq_add_neg]
  exact add_comm _ _

/-- CP: a diagram with an arrow head next to a cap is a relation. -/
theorem cp_mem (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 1 ∈ ArrowRel K o := by
  rw [← cpTerm_cappedVertex]
  exact Or.inl (Or.inl (Or.inr ⟨_, 0, 0, by decide, by decide, by decide, rfl⟩))

/-- CP on a capped strand away from every vertex: an arrow head next to the cap is a relation,
while an arrow tail there is none (`tail_cap_not_mem`). -/
theorem cp_cap_mem (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (twoCaps [Mark.under 0] [] [Mark.over 0] 1) 1 ∈ ArrowRel K o := by
  have h : ArrowRel.cpTerm (twoCaps [Mark.under 0] [] [Mark.over 0] 1) 1 0 =
      twoCaps [Mark.under 0] [] [Mark.over 0] 1 := by decide
  rw [← h]
  exact Or.inl (Or.inl (Or.inr ⟨_, 1, 0, by decide, by decide, by decide, rfl⟩))

/-- Two numberings of the arrows of one picture differ by a relation. -/
theorem renumber_mem (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) 1 -
        Finsupp.single (twoStrands [Mark.over 1, Mark.over 0] [Mark.under 1, Mark.under 0] 2) 1 ∈
      ArrowRel K o :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨_, _, by decide, by decide, Or.inr ⟨fun c => if c = 0 then 1 else 0, by decide⟩,
      rfl⟩)))))

/-- Listing the edges of a diagram in another order gives a relation. -/
theorem same_mem (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (twoStrands [Mark.over 0] [Mark.under 0] 1) 1 -
        Finsupp.single
          (Diagram.mk 4 [] 0 [(End.tangle 1, [Mark.under 0], End.tangle 3),
            (End.tangle 0, [Mark.over 0], End.tangle 2)] [] [()]) 1 ∈ ArrowRel K o :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨_, _, by decide, by decide, Or.inl (by decide), rfl⟩)))))

/-- FR: a wen and a neighbouring arrow tail anticommute, on skeleta with wens. -/
theorem fr_tail_mem (K : Type*) [Field K] :
    Finsupp.single (strandWith [Mark.wen, Mark.over 0, Mark.under 0] 1) 1 +
        Finsupp.single (strandWith [Mark.over 0, Mark.wen, Mark.under 0] 1) 1 ∈
      ArrowRel K false :=
  Or.inr ⟨rfl, _, _, by decide, by decide, rfl⟩

/-- FR: a wen and a neighbouring arrow head commute, on skeleta with wens. -/
theorem fr_head_mem (K : Type*) [Field K] :
    Finsupp.single (strandWith [Mark.over 0, Mark.wen, Mark.under 0] 1) 1 -
        Finsupp.single (strandWith [Mark.over 0, Mark.under 0, Mark.wen] 1) 1 ∈
      ArrowRel K false :=
  Or.inl (Or.inr ⟨rfl, _, _, by decide, by decide, by decide, rfl⟩)

/-- W²: two neighbouring wens cancel, on skeleta with wens. -/
theorem w2_mem (K : Type*) [Field K] :
    Finsupp.single (strandWith [Mark.wen, Mark.wen] 0) 1 - Finsupp.single (strandWith [] 0) 1 ∈
      ArrowRel K false :=
  Or.inl (Or.inr ⟨rfl, _, _, by decide, by decide, by decide, rfl⟩)

/-- CW: a wen next to a cap is removed, on skeleta with wens. -/
theorem cw_mem (K : Type*) [Field K] :
    Finsupp.single (cappedVertex true [] [] [Mark.wen] [] 0) 1 -
        Finsupp.single (cappedVertex true [] [] [] [] 0) 1 ∈ ArrowRel K false :=
  Or.inl (Or.inr ⟨rfl, _, _, by decide, by decide, by decide, rfl⟩)

/-- TV: the wen moves at a vertex with a capped stem remove the wen next to the cap, or the
three wens next to the vertex, changing its type; so three wens around a vertex are removed
and the vertex changes type, on skeleta with wens. -/
theorem tv_mem (K : Type*) [Field K] :
    ArrowRel.wenMoves (cappedVertex true [Mark.wen] [Mark.wen] [Mark.wen] [] 0) =
        [cappedVertex true [Mark.wen] [Mark.wen] [Mark.wen] [] 0,
          cappedVertex true [Mark.wen] [Mark.wen] [] [] 0,
          cappedVertex false [] [] [] [] 0] ∧
      Finsupp.single (vertexWith true [Mark.wen] [Mark.wen] [Mark.wen]) 1 -
          Finsupp.single (vertexWith false [] [] []) 1 ∈ ArrowRel K false :=
  ⟨by decide, Or.inl (Or.inr ⟨rfl, _, _, by decide, by decide, by decide, rfl⟩)⟩

/-! ### A combination that is not a relation -/

/-- The value at a diagram of a combination none of whose terms is this diagram. -/
theorem formalSum_apply_eq_zero (K : Type*) [Field K] (ts : List (ℤ × Diagram Unit))
    (x : Diagram Unit) (h : ∀ t ∈ ts, t.2 ≠ x) : ArrowRel.formalSum K ts x = 0 := by
  induction ts with
  | nil => simp [ArrowRel.formalSum]
  | cons t ts ih =>
    have h1 : ArrowRel.formalSum K (t :: ts) =
        Finsupp.single t.2 (t.1 : K) + ArrowRel.formalSum K ts := by
      simp [ArrowRel.formalSum]
    rw [h1, Finsupp.add_apply, ih fun s hs => h s (List.mem_cons_of_mem _ hs),
      Finsupp.single_eq_of_ne' (h t (List.mem_cons_self ..)), add_zero]

/-- A single arrow between two strands, alone, is not one of the relations: the coefficients
of a TC, 4T, RI or wen relation add up to `0` or `2`, and the diagrams of a VI or CP
relation have a vertex or a cap. -/
theorem single_arrow_not_mem (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (twoStrands [Mark.over 0] [Mark.under 0] 1) (1 : K) ∉ ArrowRel K o := by
  have hφ : Finsupp.linearCombination K (fun _ : Diagram Unit => (1 : K))
      (Finsupp.single (twoStrands [Mark.over 0] [Mark.under 0] 1) (1 : K)) = 1 := by
    simp
  rintro ((((((⟨d, d', -, -, -, hr⟩ | ⟨d, a, b, -, -, -, -, hr | hr⟩) |
    ⟨-, d, a, -, -, hr⟩) |
    ⟨d, v, m, -, hv, -, -, hr⟩) | ⟨d, k, a, -, hk, -, hr⟩) | ⟨-, d, d', -, -, -, hr⟩) |
    ⟨-, d, d', -, -, hr⟩)
  · rw [hr] at hφ
    simp at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.tcTerms] at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.fourTTerms] at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.riTerms] at hφ
  · have h0 := formalSum_apply_eq_zero K (ArrowRel.viTerms d v m)
      (twoStrands [Mark.over 0] [Mark.under 0] 1) (by
        intro t ht
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        intro h
        have hd : d.vertices = [] := congrArg Diagram.vertices h
        rw [hd] at hv
        simp at hv)
    rw [← hr] at h0
    simp at h0
  · have h := Finsupp.single_left_injective (one_ne_zero (α := K)) hr
    have hd : d.caps = 0 := (congrArg Diagram.caps h).symm
    rw [hd] at hk
    simp at hk
  · rw [hr] at hφ
    simp at hφ
  · rw [hr] at hφ
    simp at hφ

/-- The source's warning: CP is for heads only.  A diagram with an arrow tail next to a cap,
alone, is not one of the relations.  The diagram has no vertex, so it is no term of a VI
relation; in the diagram of a CP relation the head of the arrow stands on a capped edge, and
here it stands on a strand without a cap; the coefficients of the other relations add up to
`0` or `2`. -/
theorem tail_cap_not_mem (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (twoCaps [Mark.over 0] [] [Mark.under 0] 1) (1 : K) ∉ ArrowRel K o := by
  have hφ : Finsupp.linearCombination K (fun _ : Diagram Unit => (1 : K))
      (Finsupp.single (twoCaps [Mark.over 0] [] [Mark.under 0] 1) (1 : K)) = 1 := by
    simp
  rintro ((((((⟨d, d', -, -, -, hr⟩ | ⟨d, a, b, -, -, -, -, hr | hr⟩) |
    ⟨-, d, a, -, -, hr⟩) |
    ⟨d, v, m, -, hv, -, -, hr⟩) | ⟨d, k, a, -, hk, ha, hr⟩) | ⟨-, d, d', -, -, -, hr⟩) |
    ⟨-, d, d', -, -, hr⟩)
  · rw [hr] at hφ
    simp at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.tcTerms] at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.fourTTerms] at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.riTerms] at hφ
  · have h0 := formalSum_apply_eq_zero K (ArrowRel.viTerms d v m)
      (twoCaps [Mark.over 0] [] [Mark.under 0] 1) (by
        intro t ht
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        intro h
        have hd : d.vertices = [] := congrArg Diagram.vertices h
        rw [hd] at hv
        simp at hv)
    rw [← hr] at h0
    simp at h0
  · have h := Finsupp.single_left_injective (one_ne_zero (α := K)) hr
    have hc : d.chords = [()] := (congrArg Diagram.chords h).symm
    have ha0 : a = 0 := by
      rw [hc] at ha
      simpa using ha
    subst ha0
    have hs : (End.tangle 2, [Mark.under 0], End.tangle 3) ∈
        (ArrowRel.cpTerm d k 0).strands := by
      rw [← h]
      decide
    simp only [ArrowRel.cpTerm, insertAt, bindMarks, setStrands, setLoops, Diagram.strands,
      Diagram.mk, List.mem_map] at hs
    obtain ⟨s, ⟨s', -, rfl⟩, hs⟩ := hs
    split_ifs at hs with h1 h2
    · simp only [Prod.mk.injEq] at hs
      rw [h1] at hs
      cases hs.1
    · simp only [Prod.mk.injEq] at hs
      rw [h2] at hs
      cases hs.2.2
    · simp only [Prod.mk.injEq] at hs
      have hmem : Mark.under 0 ∈ s'.2.1.flatMap
          (fun e => if e = Mark.under 0 then [] else [e]) := by
        rw [hs.2.1]
        simp
      obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hmem
      split_ifs at he with h3
      · simp at he
      · simp at he
        exact h3 he.symm
  · rw [hr] at hφ
    simp at hφ
  · rw [hr] at hφ
    simp at hφ

/-- A mark inserted next to the end `ε` stands on the edge at `ε`. -/
theorem mem_of_insertAt (ε : End) (m : Mark) (d : Diagram Unit) {t : Strand}
    (ht : t ∈ (insertAt ε m d).strands) (h : t.1 = ε ∨ t.2.2 = ε) : m ∈ t.2.1 := by
  simp only [insertAt, Diagram.setStrands, Diagram.strands, Diagram.mk, List.mem_map] at ht
  obtain ⟨s, -, rfl⟩ := ht
  split_ifs at h ⊢ with h1 h2
  · simp
  · simp
  · exact absurd h (not_or.2 ⟨h1, h2⟩)

/-- VI is a relation for arrow ends and not for wens: a wen on the stem is not the sum of a wen on
the inner edge and one on the outer edge. Wens pass a vertex three at a time (`tv_mem`). -/
theorem vi_wen_not_mem (K : Type*) [Field K] :
    Finsupp.single (vertexWith true [] [Mark.wen] []) 1 +
          Finsupp.single (vertexWith true [Mark.wen] [] []) 1 -
        Finsupp.single (vertexWith true [] [] [Mark.wen]) (1 : K) ∉
      ArrowRel K false := by
  have hφ : Finsupp.linearCombination K (fun _ : Diagram Unit => (1 : K))
      (Finsupp.single (vertexWith true [] [Mark.wen] []) 1 +
          Finsupp.single (vertexWith true [Mark.wen] [] []) 1 -
        Finsupp.single (vertexWith true [] [] [Mark.wen]) (1 : K)) = 1 := by
    simp
  have hx : (Finsupp.single (vertexWith true [] [Mark.wen] []) 1 +
          Finsupp.single (vertexWith true [Mark.wen] [] []) 1 -
        Finsupp.single (vertexWith true [] [] [Mark.wen]) (1 : K) : Diagram Unit →₀ K)
      (vertexWith true [] [Mark.wen] []) = 1 := by
    simp [show vertexWith true [Mark.wen] [] [] ≠ vertexWith true [] [Mark.wen] [] by decide,
      show vertexWith true [] [] [Mark.wen] ≠ vertexWith true [] [Mark.wen] [] by decide]
  rintro ((((((⟨d, d', -, -, -, hr⟩ | ⟨d, a, b, -, -, -, -, hr | hr⟩) |
    ⟨-, d, a, -, -, hr⟩) |
    ⟨d, v, m, -, hv, -, hm, hr⟩) | ⟨d, k, a, -, hk, -, hr⟩) | ⟨-, d, d', -, -, -, hr⟩) |
    ⟨-, d, d', -, -, hr⟩)
  · rw [hr] at hφ
    simp at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.tcTerms] at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.fourTTerms] at hφ
  · rw [hr] at hφ
    simp [ArrowRel.formalSum, ArrowRel.riTerms] at hφ
  · have h0 := formalSum_apply_eq_zero K (ArrowRel.viTerms d v m)
      (vertexWith true [] [Mark.wen] []) (by
        intro t ht
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        intro h
        have hd : d.vertices = [true] := congrArg Diagram.vertices h
        obtain rfl : v = 0 := by
          rw [hd] at hv
          simpa using hv
        have key := fun (s : Strand) (hs : s ∈ (vertexWith true [] [Mark.wen] []).strands) =>
          mem_of_insertAt (End.leg 0 l) m _ (t := s) (h ▸ hs)
        fin_cases l
        · exact absurd (key (End.leg 0 0, [], End.tangle 2) (by decide) (Or.inl rfl)) (by simp)
        · exact hm (List.mem_singleton.1
            (key (End.tangle 1, [Mark.wen], End.leg 0 1) (by decide) (Or.inr rfl)))
        · exact absurd (key (End.tangle 0, [], End.leg 0 2) (by decide) (Or.inr rfl)) (by simp))
    rw [← hr, hx] at h0
    exact one_ne_zero h0
  · rw [hr] at hx
    have h : ArrowRel.cpTerm d k a = vertexWith true [] [Mark.wen] [] := by
      by_contra hcon
      simp [hcon] at hx
    have hd : d.caps = 0 := congrArg Diagram.caps h
    rw [hd] at hk
    simp at hk
  · rw [hr] at hφ
    simp at hφ
  · rw [hr] at hφ
    simp at hφ

/-- The wen relations are absent from the oriented version: the difference of W², which is a
relation on skeleta with wens (`w2_mem`), is not one of the relations when `o` is `true`. -/
theorem w2_not_mem_oriented (K : Type*) [Field K] :
    Finsupp.single (strandWith [Mark.wen, Mark.wen] 0) (1 : K) -
        Finsupp.single (strandWith [] 0) 1 ∉ ArrowRel K true := by
  have hxy : strandWith [Mark.wen, Mark.wen] 0 ≠ strandWith [] 0 := by decide
  have hx : (Finsupp.single (strandWith [Mark.wen, Mark.wen] 0) (1 : K) -
      Finsupp.single (strandWith [] 0) 1 : Diagram Unit →₀ K)
        (strandWith [Mark.wen, Mark.wen] 0) = 1 := by
    simp [hxy.symm]
  have hy : (Finsupp.single (strandWith [Mark.wen, Mark.wen] 0) (1 : K) -
      Finsupp.single (strandWith [] 0) 1 : Diagram Unit →₀ K) (strandWith [] 0) = -1 := by
    simp [hxy]
  rintro ((((((⟨d, d', -, -, hsame, hr⟩ | ⟨d, a, b, -, ha, -, -, hr | hr⟩) |
    ⟨-, d, a, -, ha, hr⟩) |
    ⟨d, v, m, -, hv, -, -, hr⟩) | ⟨d, k, a, -, hk, -, hr⟩) | ⟨ho, -⟩) | ⟨ho, -⟩)
  · rw [hr] at hx hy
    have h1 : d = strandWith [Mark.wen, Mark.wen] 0 ∨ d' = strandWith [Mark.wen, Mark.wen] 0 := by
      by_contra hcon
      rw [not_or] at hcon
      simp [hcon.1, hcon.2] at hx
    have h2 : d = strandWith [] 0 ∨ d' = strandWith [] 0 := by
      by_contra hcon
      rw [not_or] at hcon
      simp [hcon.1, hcon.2] at hy
    have hcases : (d = strandWith [Mark.wen, Mark.wen] 0 ∧ d' = strandWith [] 0) ∨
        (d = strandWith [] 0 ∧ d' = strandWith [Mark.wen, Mark.wen] 0) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.symm.trans h2) hxy
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (h1.symm.trans h2) hxy
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hsame with hs | ⟨σ, hσ⟩
      · exact absurd hs (by decide)
      · have := congrArg Diagram.strands hσ
        simp [strandWith, Diagram.mk, Diagram.strands, mapMarks, setStrands, setLoops] at this
    · rcases hsame with hs | ⟨σ, hσ⟩
      · exact absurd hs (by decide)
      · have := congrArg Diagram.strands hσ
        simp [strandWith, Diagram.mk, Diagram.strands, mapMarks, setStrands, setLoops] at this
  · have h0 := formalSum_apply_eq_zero K (ArrowRel.tcTerms d a b)
      (strandWith [Mark.wen, Mark.wen] 0) (by
        intro t ht h
        simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
        have hd : d.chords = [] := by
          rcases ht with rfl | rfl <;> exact congrArg Diagram.chords h
        rw [hd] at ha
        simp at ha)
    rw [← hr, hx] at h0
    exact one_ne_zero h0
  · have h0 := formalSum_apply_eq_zero K (ArrowRel.fourTTerms d a b)
      (strandWith [Mark.wen, Mark.wen] 0) (by
        intro t ht h
        simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
        have hd : d.chords = [] := by
          rcases ht with rfl | rfl | rfl | rfl <;> exact congrArg Diagram.chords h
        rw [hd] at ha
        simp at ha)
    rw [← hr, hx] at h0
    exact one_ne_zero h0
  · have h0 := formalSum_apply_eq_zero K (ArrowRel.riTerms d a)
      (strandWith [Mark.wen, Mark.wen] 0) (by
        intro t ht h
        simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
        have hd : d.chords = [] := by
          rcases ht with rfl | rfl <;> exact congrArg Diagram.chords h
        rw [hd] at ha
        simp at ha)
    rw [← hr, hx] at h0
    exact one_ne_zero h0
  · have h0 := formalSum_apply_eq_zero K (ArrowRel.viTerms d v m)
      (strandWith [Mark.wen, Mark.wen] 0) (by
        intro t ht
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        intro h
        have hd : d.vertices = [] := congrArg Diagram.vertices h
        rw [hd] at hv
        simp at hv)
    rw [← hr, hx] at h0
    exact one_ne_zero h0
  · rw [hr] at hx hy
    have h1 : ArrowRel.cpTerm d k a = strandWith [Mark.wen, Mark.wen] 0 := by
      by_contra hcon
      simp [hcon] at hx
    have h2 : ArrowRel.cpTerm d k a = strandWith [] 0 := by
      by_contra hcon
      simp [hcon] at hy
    exact hxy (h1.symm.trans h2)
  · cases ho
  · cases ho

/-! ### The orientation switch of an edge that carries a wen -/

/-- Switching a strand that carries a wen and one arrow end gives the sign `-1`: only the
arrow end counts, the wen does not; the edge is reversed, so that the wen comes after the
arrow end. -/
theorem aux_switch_wen_end :
    ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0)))
        (twoStrands [Mark.wen, Mark.over 0] [Mark.under 0] 1) =
      [(-1, Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0, Mark.wen], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()])] := by
  decide

/-- Switching a strand that carries one wen and no arrow end gives the sign `1`: a wen is not
counted in the sign of the orientation switch. -/
theorem aux_switch_wen :
    ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0))) (strandWith [Mark.wen] 0) =
      [(1, Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.wen], End.tangle 0)] [] [])] := by
  decide

/-- Switching a strand with two wens around the two ends of one arrow gives the sign `1`:
the two arrow ends count, the two wens do not. -/
theorem aux_switch_wens_two_ends :
    ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 1)))
        (strandWith [Mark.wen, Mark.over 0, Mark.under 0, Mark.wen] 1) =
      [(1, Diagram.mk 2 [] 0
        [(End.tangle 1, [Mark.wen, Mark.under 0, Mark.over 0, Mark.wen], End.tangle 0)] []
          [()])] := by
  decide

/-! ### The Flip Relations: a wen passes an arrow diagram on a strand -/

/-- The marks of a diagram on one strand are the letters of its word. -/
theorem marks_strandWith (w : List Mark) (n : ℕ) : (strandWith w n).marks = w := by
  simp [strandWith, Diagram.marks, Diagram.words, Diagram.mk, Diagram.strands, Diagram.loops]

/-- A diagram on one strand with `n` arrows is valid exactly when its letters other than wens
are the tails and the heads of the `n` arrows, each once. -/
theorem valid_strandWith_iff (w : List Mark) (n : ℕ) :
    (strandWith w n).Valid ↔ (w.filter (fun x => x ≠ Mark.wen)).Perm
      ((List.range n).flatMap (fun c => [Mark.over c, Mark.under c])) := by
  unfold Diagram.Valid
  rw [marks_strandWith]
  have h1 : (strandWith w n).strandEnds.Perm (strandWith w n).skeletonEnds := by
    show [End.tangle 0, End.tangle 1].Perm
      ((List.range 2).map End.tangle ++
        (List.range 0).flatMap (fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) ++
        (List.range 0).map End.cap)
    decide
  have h2 : (strandWith w n).chords.length = n := by
    show (List.replicate n ()).length = n
    simp
  rw [h2]
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

/-- Putting a wen into the word of a diagram on one strand does not change its validity. -/
theorem valid_strandWith_wen (p u : List Mark) (n : ℕ) :
    (strandWith (p ++ Mark.wen :: u) n).Valid ↔ (strandWith (p ++ u) n).Valid := by
  rw [valid_strandWith_iff, valid_strandWith_iff]
  simp [List.filter_append]

/-- An operation on words acts on a diagram on one strand through its word. -/
theorem mapWords_strandWith (f : List Mark → List Mark) (w : List Mark) (n : ℕ) :
    (strandWith w n).mapWords f = strandWith (f w) n :=
  rfl

/-- The first two consecutive letters `x`, `y` of a word are exchanged: after a prefix
without `x` they are the next two letters. -/
theorem swapAdj_append (x y : Mark) (p r : List Mark) (hp : x ∉ p) :
    swapAdj x y (p ++ x :: y :: r) = p ++ y :: x :: r := by
  induction p with
  | nil => simp [swapAdj]
  | cons a p ih =>
    have ha : a ≠ x := fun h => hp (h ▸ List.mem_cons_self)
    have hp' : x ∉ p := fun h => hp (List.mem_cons_of_mem _ h)
    cases p with
    | nil => simp [swapAdj, ha]
    | cons b p =>
      have := ih hp'
      simp only [List.cons_append] at this ⊢
      simp [swapAdj, ha, this]

/-- The number of an arrow end of a valid diagram on one strand is less than the number of
arrows. -/
theorem lt_of_mem_strandWith {w : List Mark} {n c : ℕ} (h : (strandWith w n).Valid)
    (hc : Mark.under c ∈ w ∨ Mark.over c ∈ w) : c < n := by
  rw [valid_strandWith_iff] at h
  have key : ∀ m : Mark, m ∈ w → m ≠ Mark.wen →
      ∃ c' < n, m = Mark.over c' ∨ m = Mark.under c' := by
    intro m hm hne
    have h1 : m ∈ w.filter (fun x => x ≠ Mark.wen) :=
      List.mem_filter.2 ⟨hm, by simpa using hne⟩
    have h2 := h.mem_iff.1 h1
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      at h2
    exact h2
  rcases hc with hc | hc
  · obtain ⟨c', hc', h3 | h3⟩ := key _ hc Sum.inl_ne_inr
    · exact absurd (Sum.inl_injective h3) Sum.inr_ne_inl
    · exact (Sum.inr_injective (Sum.inl_injective h3)) ▸ hc'
  · obtain ⟨c', hc', h3 | h3⟩ := key _ hc Sum.inl_ne_inr
    · exact (Sum.inl_injective (Sum.inl_injective h3)) ▸ hc'
    · exact absurd (Sum.inl_injective h3) Sum.inl_ne_inr

/-- FR on one strand, for a head: in a valid diagram, a wen after a prefix `p` without wens
passes the arrow head that follows it; the difference of the two diagrams is a relation on
skeleta with wens. -/
theorem fr_head_step (K : Type*) [Field K] (p r : List Mark) (n c : ℕ) (hp : Mark.wen ∉ p)
    (h : (strandWith (p ++ Mark.under c :: r) n).Valid) :
    Finsupp.single (strandWith (p ++ Mark.wen :: Mark.under c :: r) n) (1 : K) -
        Finsupp.single (strandWith (p ++ Mark.under c :: Mark.wen :: r) n) 1 ∈
      ArrowRel K false := by
  have hc : c < n := lt_of_mem_strandWith h (Or.inl (by simp))
  refine Or.inl (Or.inr ⟨rfl, _, _, (valid_strandWith_wen p _ n).2 h, ?_, ?_, rfl⟩)
  · have := (valid_strandWith_wen (p ++ [Mark.under c]) r n).2 (by simpa using h)
    simpa using this
  · unfold ArrowRel.wenMoves
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨c, List.mem_range.2 ?_, ?_⟩)))
    · show c < (List.replicate n ()).length
      simpa using hc
    · rw [mapWords_strandWith, swapAdj_append _ _ _ _ hp]

/-- FR on one strand, for a tail: in a valid diagram, a wen after a prefix `p` without wens
passes the arrow tail that follows it with the sign `-1`; the sum of the two diagrams is a
relation on skeleta with wens. -/
theorem fr_tail_step (K : Type*) [Field K] (p r : List Mark) (n c : ℕ) (hp : Mark.wen ∉ p)
    (h : (strandWith (p ++ Mark.over c :: r) n).Valid) :
    Finsupp.single (strandWith (p ++ Mark.wen :: Mark.over c :: r) n) (1 : K) +
        Finsupp.single (strandWith (p ++ Mark.over c :: Mark.wen :: r) n) 1 ∈
      ArrowRel K false := by
  have hc : c < n := lt_of_mem_strandWith h (Or.inr (by simp))
  refine Or.inr ⟨rfl, _, _, (valid_strandWith_wen p _ n).2 h, ?_, rfl⟩
  unfold ArrowRel.wenTailMoves
  refine List.mem_filterMap.2 ⟨c, List.mem_range.2 ?_, ?_⟩
  · show c < (List.replicate n ()).length
    simpa using hc
  · have hB : Before Mark.wen (Mark.over c)
        (strandWith (p ++ Mark.wen :: Mark.over c :: r) n) :=
      ⟨p ++ Mark.wen :: Mark.over c :: r, List.mem_append_left _ (List.mem_singleton.2 rfl),
        ⟨p, r, by simp⟩⟩
    rw [if_pos hB, mapWords_strandWith, swapAdj_append _ _ _ _ hp]

/-- Let `p` and `u` be words without wens such that the diagram on one strand with the word
`p ++ u` is valid. The diagram with a wen between `p` and `u` equals, modulo the relations of
arrow diagrams on skeleta with wens, the diagram with the wen after `u`, multiplied by `-1`
for every arrow tail of `u`. -/
theorem fr_strand_mem (K : Type*) [Field K] (n : ℕ) (u : List Mark) :
    ∀ p : List Mark, Mark.wen ∉ p → Mark.wen ∉ u → (strandWith (p ++ u) n).Valid →
      Finsupp.single (strandWith (p ++ Mark.wen :: u) n) (1 : K) -
          ((-1 : K) ^ u.countP ArrowOp.isTail) •
            Finsupp.single (strandWith (p ++ (u ++ [Mark.wen])) n) 1 ∈
        Submodule.span K (ArrowRel K false) := by
  induction u with
  | nil =>
    intro p _ _ _
    simp
  | cons m r ih =>
    intro p hp hu hv
    have hm : m ≠ Mark.wen := fun h => hu (h ▸ List.mem_cons_self)
    have hr : Mark.wen ∉ r := fun h => hu (List.mem_cons_of_mem _ h)
    have hp' : Mark.wen ∉ p ++ [m] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hp, Ne.symm hm⟩
    have hv' : (strandWith ((p ++ [m]) ++ r) n).Valid := by simpa using hv
    have IH := ih (p ++ [m]) hp' hr hv'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at IH ⊢
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl :
        (∃ c, m = Mark.over c) ∨ (∃ c, m = Mark.under c) ∨ m = Mark.wen := by
      rcases m with ((c | c) | ⟨⟩)
      exacts [Or.inl ⟨c, rfl⟩, Or.inr (Or.inl ⟨c, rfl⟩), Or.inr (Or.inr rfl)]
    · have step := Submodule.subset_span (s := ArrowRel K false) (R := K)
        (fr_tail_step K p r n c hp hv)
      have hcount : (Mark.over c :: r).countP ArrowOp.isTail = r.countP ArrowOp.isTail + 1 := by
        rw [List.countP_cons]
        rfl
      have := Submodule.sub_mem _ step IH
      rw [hcount, pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
      rwa [add_comm (Finsupp.single _ _) (Finsupp.single _ _), add_sub_sub_cancel] at this
    · have step := Submodule.subset_span (s := ArrowRel K false) (R := K)
        (fr_head_step K p r n c hp hv)
      have hcount : (Mark.under c :: r).countP ArrowOp.isTail = r.countP ArrowOp.isTail := by
        rw [List.countP_cons]
        rfl
      have := Submodule.add_mem _ step IH
      rw [hcount]
      rwa [sub_add_sub_cancel] at this
    · exact absurd rfl hm

/-- Wenjugation of an arrow diagram on one strand: the diagram is multiplied by `-1` for
every arrow tail of its word. -/
theorem aux_wenjugate_strandWith (u : List Mark) (n : ℕ) :
    ArrowOp.aux (Sum.inr ()) (strandWith u n) =
      [((-1) ^ u.countP ArrowOp.isTail, strandWith u n)] := by
  show [((-1 : ℤ) ^ (strandWith u n).marks.countP ArrowOp.isTail, strandWith u n)] = _
  rw [marks_strandWith]

/-- **A wen passes an arrow diagram on a strand at the price of wenjugation.** Let `D` be a
valid arrow diagram on one strand whose word `u` has no wen. The diagram with a wen before
`D` equals, modulo the relations of arrow diagrams on skeleta with wens, the wenjugate of `D`
followed by the wen: the wen passes every arrow head and anticommutes with every arrow tail,
and the sign collected is the sign `(-1) ^ #tails` of wenjugation. -/
theorem fr_wenjugate_mem (K : Type*) [Field K] (u : List Mark) (n : ℕ)
    (hu : Mark.wen ∉ u) (hv : (strandWith u n).Valid) :
    Finsupp.single (strandWith (Mark.wen :: u) n) (1 : K) -
        ArrowRel.formalSum K ((ArrowOp.aux (Sum.inr ()) (strandWith u n)).map
          fun t => (t.1, t.2.mapWords (· ++ [Mark.wen]))) ∈
      Submodule.span K (ArrowRel K false) := by
  have h := fr_strand_mem K n u [] (by simp) hu (by simpa using hv)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h
  rw [aux_wenjugate_strandWith]
  simpa [ArrowRel.formalSum, mapWords_strandWith] using h

/-- A wen passes the short arrow on one strand, which has one tail, with the sign `-1`: the
sum of the diagram with a wen before the arrow and the diagram with the wen after it lies in
the span of the relations of arrow diagrams on skeleta with wens. -/
theorem fr_wenjugate_short_arrow_mem (K : Type*) [Field K] :
    Finsupp.single (strandWith [Mark.wen, Mark.over 0, Mark.under 0] 1) (1 : K) +
        Finsupp.single (strandWith [Mark.over 0, Mark.under 0, Mark.wen] 1) 1 ∈
      Submodule.span K (ArrowRel K false) := by
  have h := fr_wenjugate_mem K [Mark.over 0, Mark.under 0] 1 (by decide) (by decide)
  have e : ArrowOp.aux (Sum.inr ()) (strandWith [Mark.over 0, Mark.under 0] 1) =
      [(-1, strandWith [Mark.over 0, Mark.under 0] 1)] := by
    decide
  rw [e] at h
  simpa [ArrowRel.formalSum, mapWords_strandWith] using h

/-! ### RI: the two short arrows are equal, and they are not zero -/

/-- One strand, from the tangle end `0` to a cap, with the word `w`, in a diagram with `n`
arrows. -/
def cappedStrand (w : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 1 [] 1 [(End.tangle 0, w, End.cap 0)] [] (List.replicate n ())

/-- The value, on a combination with the listed integer coefficients, of the linear functional
with the values `w` on diagrams. -/
theorem linearCombination_formalSum (K : Type*) [Field K] (w : Diagram Unit → K)
    (ts : List (ℤ × Diagram Unit)) :
    Finsupp.linearCombination K w (ArrowRel.formalSum K ts) =
      (ts.map fun t => (t.1 : K) * w t.2).sum := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Finsupp.linearCombination_single]

/-- RI is the equality of the two short arrows and does not make them vanish: on skeleta
without wens, the short arrow on a strand is not a linear combination of the relations. This
is the source's use of RI: in the proof of its Equation (21) the direction of a single arrow
on one strand does not matter, by RI, and this arrow `D_A` is one of the free generators of
the arrow diagrams on one strand, with the wheels `w_k` for `k ≥ 2`. (The relation that kills
short arrows is the relation FI for unframed knots, which the source does not impose.) The
functional that tells the short arrow from zero is `1` on the diagrams without vertices and
caps and `0` on the others: the diagrams of a relation all have a vertex, or all have a cap,
or have neither and coefficients that add up to zero. -/
theorem short_arrow_not_mem_span_oriented (K : Type*) [Field K] :
    Finsupp.single (strandWith [Mark.over 0, Mark.under 0] 1) (1 : K) ∉
      Submodule.span K (ArrowRel K true) := by
  classical
  let w : Diagram Unit → K := fun d => if d.caps = 0 ∧ d.vertices = [] then 1 else 0
  have hw : ∀ d d' : Diagram Unit, d'.caps = d.caps → d'.vertices = d.vertices →
      w d' = w d := by
    intro d d' h1 h2
    simp only [w, h1, h2]
  have hle : Submodule.span K (ArrowRel K true) ≤
      LinearMap.ker (Finsupp.linearCombination K w) := by
    rw [Submodule.span_le]
    rintro r ((((((⟨d, d', -, -, hs | ⟨σ, rfl⟩, rfl⟩ | ⟨d, a, b, -, -, -, -, rfl | rfl⟩) |
      ⟨-, d, a, -, -, rfl⟩) |
      ⟨d, v, m, -, hv, -, -, rfl⟩) | ⟨d, k, a, -, hk, -, rfl⟩) | ⟨ho, -⟩) |
      ⟨ho, -⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, hw d d' hs.2.2.1 hs.2.1, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, hw d (d.mapMarks (Mark.map σ)) rfl rfl, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, linearCombination_formalSum]
      simp [ArrowRel.tcTerms, hw d (ArrowRel.reattach d _ _ _) rfl rfl]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, linearCombination_formalSum]
      simp [ArrowRel.fourTTerms, hw d (ArrowRel.reattach d _ _ _) rfl rfl]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, linearCombination_formalSum]
      simp [ArrowRel.riTerms, hw d (ArrowRel.reattach d _ _ _) rfl rfl]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, linearCombination_formalSum]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      have hd : d.vertices ≠ [] := by
        intro h
        rw [h] at hv
        simp at hv
      rw [hw d (insertAt (End.leg v l) m (d.bindMarks fun e => if e = m then [] else [e]))
        rfl rfl]
      simp [w, hd]
    · have hd : d.caps ≠ 0 := by
        intro h
        rw [h] at hk
        simp at hk
      rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single,
        hw d (ArrowRel.cpTerm d k a) rfl rfl]
      simp [w, hd]
    · exact absurd ho (by decide)
    · exact absurd ho (by decide)
  intro h
  have h0 := LinearMap.mem_ker.1 (hle h)
  rw [Finsupp.linearCombination_single] at h0
  have h1 : w (strandWith [Mark.over 0, Mark.under 0] 1) = 1 := if_pos ⟨rfl, rfl⟩
  rw [h1, one_smul] at h0
  exact one_ne_zero h0

/-- The one-wheel vanishes, and on a strand that runs to a cap there is nothing in degree
one, as in the source's Lemma 4.5 (the wheels `w_k` with `k ≥ 2`). The diagram with the head
of the arrow next to the cap is a relation, by CP. The diagram with the tail next to the cap
and the head before it is a linear combination of relations: RI moves the head across the
tail, and CP applies. The difference of the two diagrams is the one-wheel `w₁`. -/
theorem one_arrow_cappedStrand_mem_span (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (cappedStrand [Mark.over 0, Mark.under 0] 1) (1 : K) ∈ ArrowRel K o ∧
      Finsupp.single (cappedStrand [Mark.under 0, Mark.over 0] 1) (1 : K) ∈
        Submodule.span K (ArrowRel K o) := by
  have hcp : Finsupp.single (cappedStrand [Mark.over 0, Mark.under 0] 1) (1 : K) ∈
      ArrowRel K o := by
    have e : ArrowRel.cpTerm (cappedStrand [Mark.over 0, Mark.under 0] 1) 0 0 =
        cappedStrand [Mark.over 0, Mark.under 0] 1 := by
      decide
    rw [← e]
    exact Or.inl (Or.inl (Or.inr ⟨_, 0, 0, by decide, by decide, by decide, rfl⟩))
  have hri : Finsupp.single (cappedStrand [Mark.under 0, Mark.over 0] 1) (1 : K) -
      Finsupp.single (cappedStrand [Mark.over 0, Mark.under 0] 1) 1 ∈ ArrowRel K o := by
    have e : ArrowRel.riTerms (cappedStrand [Mark.over 0, Mark.under 0] 1) 0 =
        [(1, cappedStrand [Mark.under 0, Mark.over 0] 1),
          (-1, cappedStrand [Mark.over 0, Mark.under 0] 1)] := by
      decide
    rw [← formalSum_pair, ← e]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, _, 0, by decide, by decide, rfl⟩))))
  refine ⟨hcp, ?_⟩
  have h := add_mem (Submodule.subset_span (R := K) hri) (Submodule.subset_span (R := K) hcp)
  rwa [sub_add_cancel] at h

/-! ### The full version `𝒜ʷ`: the relations without RI -/

/-- The relations of the full version `𝒜ʷ` are relations of `𝒜ˢʷ`: RI is the only relation
that the argument `ri` removes. -/
theorem rel_without_ri_subset (K : Type*) [Field K] (o : Bool) :
    ArrowRel K o false ⊆ ArrowRel K o true := by
  rintro r ((((((h | h) | ⟨hr, -⟩) | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact absurd hr (by decide)
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- Without RI the two short arrows are different: the difference of RI, which is a relation
of `𝒜ˢʷ` (`ri_mem`), is not a linear combination of the relations of `𝒜ʷ`, with or without
wens. The functional that tells the two short arrows apart reads the strand of a diagram with
one arrow and is `±1` when the head comes before the tail, `0` otherwise. -/
theorem ri_not_mem_span_without_ri (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (strandWith [Mark.under 0, Mark.over 0] 1) (1 : K) -
        Finsupp.single (strandWith [Mark.over 0, Mark.under 0] 1) 1 ∉
      Submodule.span K (ArrowRel K o false) := by
  intro h
  have h0 := LinearMap.mem_ker.1 (OneArrow.span_le_ker K o false false
    (s₀ := OneArrow.State.headTail) (Or.inr (Or.inl rfl)) (fun hr => absurd hr (by decide))
    (fun hc => absurd hc (by decide)) h)
  have h1 : OneArrow.weight K false OneArrow.State.headTail
      (strandWith [Mark.under 0, Mark.over 0] 1) = 1 := by
    simp [OneArrow.weight, OneArrow.strandWt, OneArrow.shape, OneArrow.isTangle, OneArrow.read,
      OneArrow.step, strandWith, Diagram.mk, Diagram.vertices, Diagram.chords, Diagram.caps,
      Diagram.strands]
  have h2 : OneArrow.weight K false OneArrow.State.headTail
      (strandWith [Mark.over 0, Mark.under 0] 1) = 0 := by
    simp [OneArrow.weight, OneArrow.strandWt, OneArrow.shape, OneArrow.isTangle, OneArrow.read,
      OneArrow.step, strandWith, Diagram.mk, Diagram.vertices, Diagram.chords, Diagram.caps,
      Diagram.strands]
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, h1, h2,
    one_smul, smul_zero, sub_zero] at h0
  exact one_ne_zero h0

/-- The source's Lemma 4.5 tells `𝒜ʷ` from `𝒜ˢʷ` on a strand that runs to a cap: the wheels
`w_k` with `k ≥ 1` are free generators of the first, those with `k ≥ 2` of the second. In
degree one: the one-wheel, the arrow on the capped strand whose tail stands next to the cap,
is not a linear combination of the relations without RI, with or without wens, while with RI
it is one (`one_arrow_cappedStrand_mem_span`). -/
theorem one_wheel_not_mem_span_without_ri (K : Type*) [Field K] (o : Bool) :
    Finsupp.single (cappedStrand [Mark.under 0, Mark.over 0] 1) (1 : K) ∉
      Submodule.span K (ArrowRel K o false) := by
  refine OneArrow.not_mem_span K o false true (s₀ := OneArrow.State.headTail)
    (Or.inr (Or.inl rfl)) (fun hr => absurd hr (by decide)) (fun _ => by decide) ?_
  have h1 : OneArrow.weight K true OneArrow.State.headTail
      (cappedStrand [Mark.under 0, Mark.over 0] 1) = 1 := by
    simp [OneArrow.weight, OneArrow.strandWt, OneArrow.shape, OneArrow.isTangle, OneArrow.isCap,
      OneArrow.read, OneArrow.step, cappedStrand, Diagram.mk, Diagram.vertices, Diagram.chords,
      Diagram.caps, Diagram.strands]
  rw [h1]
  exact one_ne_zero

/-! ### Linear combinations of relations: what survives -/

/-- A strand from the tangle end `0` to a cap, with the word `w₀`, and a strand from the tangle
end `1` to the tangle end `2`, with the word `w₁`, in a diagram with `n` arrows. -/
def capAndStrand (w₀ w₁ : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 3 [] 1 [(End.tangle 0, w₀, End.cap 0), (End.tangle 1, w₁, End.tangle 2)] []
    (List.replicate n ())

/-- The source's warning, for linear combinations: an arrow whose tail stands next to a cap,
with its head on another strand, is a valid diagram that is not a linear combination of the
relations, with or without RI and with or without wens; the same arrow reversed, with its
head next to the cap, is a relation, by CP. -/
theorem tail_cap_not_mem_span (K : Type*) [Field K] (o ri : Bool) :
    (capAndStrand [Mark.over 0] [Mark.under 0] 1).Valid ∧
      Finsupp.single (capAndStrand [Mark.over 0] [Mark.under 0] 1) (1 : K) ∉
        Submodule.span K (ArrowRel K o ri) ∧
      Finsupp.single (capAndStrand [Mark.under 0] [Mark.over 0] 1) (1 : K) ∈
        ArrowRel K o ri := by
  refine ⟨by decide, ?_, ?_⟩
  · refine OneArrow.not_mem_span K o ri true (s₀ := OneArrow.State.tail) (Or.inl rfl)
      (fun _ => by decide) (fun _ => by decide) ?_
    have h1 : OneArrow.weight K true OneArrow.State.tail
        (capAndStrand [Mark.over 0] [Mark.under 0] 1) = 1 := by
      simp [OneArrow.weight, OneArrow.strandWt, OneArrow.shape, OneArrow.isTangle,
        OneArrow.isCap, OneArrow.read, OneArrow.step, capAndStrand, Diagram.mk,
        Diagram.vertices, Diagram.chords, Diagram.caps, Diagram.strands]
    rw [h1]
    exact one_ne_zero
  · have e : ArrowRel.cpTerm (capAndStrand [Mark.under 0] [Mark.over 0] 1) 0 0 =
        capAndStrand [Mark.under 0] [Mark.over 0] 1 := by
      decide
    rw [← e]
    exact Or.inl (Or.inl (Or.inr ⟨_, 0, 0, by decide, by decide, by decide, rfl⟩))

/-- RI does not make the short arrow vanish, with or without wens: the short arrow on a strand
is not a linear combination of the relations, whatever the arguments `o` and `ri`. With wens
the functional of `short_arrow_not_mem_span_oriented` no longer vanishes on FR for a tail; the
functional used here also changes sign at every wen before the tail of the arrow. -/
theorem short_arrow_not_mem_span (K : Type*) [Field K] (o ri : Bool) :
    Finsupp.single (strandWith [Mark.over 0, Mark.under 0] 1) (1 : K) ∉
      Submodule.span K (ArrowRel K o ri) := by
  refine OneArrow.not_mem_span K o ri false (s₀ := OneArrow.State.any) (Or.inr (Or.inr rfl))
    (fun _ => by decide) (fun hc => absurd hc (by decide)) ?_
  have h1 : OneArrow.weight K false OneArrow.State.any
      (strandWith [Mark.over 0, Mark.under 0] 1) = 1 := by
    simp [OneArrow.weight, OneArrow.strandWt, OneArrow.shape, OneArrow.isTangle, OneArrow.read,
      OneArrow.step, strandWith, Diagram.mk, Diagram.vertices, Diagram.chords, Diagram.caps,
      Diagram.strands]
  rw [h1]
  exact one_ne_zero

/-- The wheels survive: let a strand that runs to a cap carry the tails of `n ≥ 1` arrows, the
head of one more arrow, the heads of the `n` arrows and the tail of the last one. This diagram
is not a linear combination of the relations, with or without RI and with or without wens. -/
theorem wheel_not_mem_span {n : ℕ} (hn : n ≠ 0) (o ri : Bool) :
    Finsupp.single (cappedStrand ((List.range n).map Mark.over ++
        Mark.under n :: ((List.range n).map Mark.under ++ [Mark.over n])) (n + 1)) (1 : ℚ) ∉
      Submodule.span ℚ (ArrowRel ℚ o ri) :=
  CappedStrand.single_chain_notMem_span hn o ri

/-- Tails commute, heads do not: the difference of two diagrams with two arrows on a strand that
runs to a cap, which differ by the exchange of two neighbouring heads, is not a linear
combination of the relations. In the second diagram RI moves the head of the last arrow next to
the cap, where CP applies; the first is a diagram of `wheel_not_mem_span`. -/
theorem heads_swap_not_mem_span (o ri : Bool) :
    Finsupp.single (cappedStrand [Mark.over 0, Mark.under 1, Mark.under 0, Mark.over 1] 2)
          (1 : ℚ) -
        Finsupp.single (cappedStrand [Mark.over 0, Mark.under 0, Mark.under 1, Mark.over 1] 2) 1 ∉
      Submodule.span ℚ (ArrowRel ℚ o ri) := by
  intro h
  have hsub : ArrowRel ℚ o ri ⊆ ArrowRel ℚ o := by
    cases ri
    · exact rel_without_ri_subset ℚ o
    · exact subset_rfl
  have hcp : Finsupp.single (cappedStrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2)
      (1 : ℚ) ∈ ArrowRel ℚ o := by
    have e : ArrowRel.cpTerm
        (cappedStrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) 0 1 =
          cappedStrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2 := by
      decide
    rw [← e]
    exact Or.inl (Or.inl (Or.inr ⟨_, 0, 1, by decide, by decide, by decide, rfl⟩))
  have hri : Finsupp.single (cappedStrand [Mark.over 0, Mark.under 0, Mark.under 1, Mark.over 1] 2)
        (1 : ℚ) -
      Finsupp.single (cappedStrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2) 1 ∈
        ArrowRel ℚ o := by
    have e : ArrowRel.riTerms
        (cappedStrand [Mark.over 0, Mark.under 0, Mark.under 1, Mark.over 1] 2) 1 =
          [(1, cappedStrand [Mark.over 0, Mark.under 0, Mark.under 1, Mark.over 1] 2),
            (-1, cappedStrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2)] := by
      decide
    rw [← formalSum_pair, ← e]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, _, 1, by decide, by decide, rfl⟩))))
  have h1 := add_mem (Submodule.span_mono hsub h)
    (add_mem (Submodule.subset_span (R := ℚ) hri) (Submodule.subset_span (R := ℚ) hcp))
  rw [sub_add_cancel, sub_add_cancel] at h1
  exact wheel_not_mem_span one_ne_zero o true h1

/-! ### The orientable case: skeleta without wens -/

/-- A diagram has a wen exactly when one of its edges or closed components carries one. -/
theorem wen_mem_marks_iff (d : Diagram Unit) :
    Mark.wen ∈ d.marks ↔
      (∃ s ∈ d.strands, Mark.wen ∈ s.2.1) ∨ ∃ w ∈ d.loops, Mark.wen ∈ w := by
  simp only [Diagram.marks, Diagram.words, List.flatten_append, List.mem_append,
    List.mem_flatten, List.mem_map]
  exact or_congr ⟨fun ⟨w, ⟨s, hs, e⟩, h⟩ => ⟨s, hs, e ▸ h⟩,
    fun ⟨s, hs, h⟩ => ⟨_, ⟨s, hs, rfl⟩, h⟩⟩ Iff.rfl

/-- Putting an arrow end next to an end keeps whether a diagram has wens. -/
theorem wen_mem_insertAt_iff (d : Diagram Unit) (ε : End) {x : Mark} (hx : x ≠ Mark.wen) :
    Mark.wen ∈ (insertAt ε x d).marks ↔ Mark.wen ∈ d.marks := by
  have key : ∀ s : Strand, Mark.wen ∈
      (if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
        else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s).2.1 ↔ Mark.wen ∈ s.2.1 := by
    intro s
    split_ifs <;> simp [Ne.symm hx]
  rw [wen_mem_marks_iff, wen_mem_marks_iff]
  refine or_congr ?_ Iff.rfl
  simp only [insertAt, Diagram.setStrands, Diagram.strands, Diagram.mk, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
    exact ⟨s, hs, (key s).1 h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨_, ⟨s, hs, rfl⟩, (key s).2 h⟩

/-- Taking an arrow end out of its place keeps whether a diagram has wens. -/
theorem wen_mem_remove_iff (d : Diagram Unit) {m : Mark} (hm : m ≠ Mark.wen) :
    Mark.wen ∈ (d.bindMarks fun e => if e = m then [] else [e]).marks ↔
      Mark.wen ∈ d.marks := by
  rw [Diagram.marks_bindMarks, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    split_ifs at h with h1
    · simp at h
    · simp only [List.mem_singleton] at h
      exact h ▸ he
  · intro h
    exact ⟨_, h, by simp [Ne.symm hm]⟩

/-- Moving an arrow end next to another keeps whether a diagram has wens. -/
theorem wen_mem_reattach_iff (d : Diagram Unit) {m m' : Mark} (hm : m ≠ Mark.wen)
    (hm' : m' ≠ Mark.wen) (before : Bool) :
    Mark.wen ∈ (ArrowRel.reattach d m m' before).marks ↔ Mark.wen ∈ d.marks := by
  rw [ArrowRel.reattach, Diagram.marks_bindMarks, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    split_ifs at h with h1 h2 h3 <;> simp [Ne.symm hm, Ne.symm hm'] at h
    exact h ▸ he
  · intro h
    exact ⟨_, h, by simp [Ne.symm hm, Ne.symm hm']⟩

/-- Two equal diagrams have wens alike. -/
theorem wen_mem_iff_of_same {d d' : Diagram Unit} (h : Same d d') :
    Mark.wen ∈ d'.marks ↔ Mark.wen ∈ d.marks := by
  obtain ⟨-, -, -, -, hs, hl⟩ := h
  have hw : ∀ e : Diagram Unit, (∃ w ∈ e.loops, Mark.wen ∈ w) ↔
      ∃ c ∈ e.loops.map (fun w : List Mark => (w : Cycle Mark)), Mark.wen ∈ c := fun e => by
    simp only [List.mem_map]
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨_, ⟨w, hw, rfl⟩, Cycle.mem_coe_iff.2 h⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, Cycle.mem_coe_iff.1 h⟩
  have hl' : (d'.loops.map fun w : List Mark => (w : Cycle Mark)).Perm
      (d.loops.map fun w : List Mark => (w : Cycle Mark)) := by
    simpa [List.map_eq_flatMap] using hl
  rw [wen_mem_marks_iff, wen_mem_marks_iff, hw, hw]
  exact or_congr
    ⟨fun ⟨s, hm, h⟩ => ⟨s, hs.mem_iff.1 hm, h⟩, fun ⟨s, hm, h⟩ => ⟨s, hs.mem_iff.2 hm, h⟩⟩
    ⟨fun ⟨s, hm, h⟩ => ⟨s, hl'.mem_iff.1 hm, h⟩, fun ⟨s, hm, h⟩ => ⟨s, hl'.mem_iff.2 hm, h⟩⟩

/-- Without wen relations every relation lives on skeleta without wens or on skeleta with
wens: the projection onto the diagrams without wens sends it to itself or to zero. -/
theorem projection_relation_oriented (K : Type*) [Field K] (ri : Bool)
    {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K true ri) :
    r.filter (fun d => Mark.wen ∉ d.marks) = r ∨
      r.filter (fun d => Mark.wen ∉ d.marks) = 0 := by
  classical
  suffices ∃ P : Prop, ∀ t : Diagram Unit, r t ≠ 0 → (Mark.wen ∈ t.marks ↔ P) by
    obtain ⟨P, hP⟩ := this
    by_cases hp : P
    · exact Or.inr ((Finsupp.filter_eq_zero_iff _ _).2 fun t ht =>
        by_contra fun h => ht ((hP t h).2 hp))
    · exact Or.inl ((Finsupp.filter_eq_self_iff _ _).2 fun t h ht => hp ((hP t h).1 ht))
  have hlist : ∀ (ts : List (ℤ × Diagram Unit)) (P : Prop),
      (∀ u ∈ ts, (Mark.wen ∈ u.2.marks ↔ P)) →
        ∀ t, ArrowRel.formalSum K ts t ≠ 0 → (Mark.wen ∈ t.marks ↔ P) := by
    intro ts P hts
    induction ts with
    | nil => intro t ht; simp [ArrowRel.formalSum] at ht
    | cons u ts ih =>
      intro t ht
      by_cases h : u.2 = t
      · exact h ▸ hts u List.mem_cons_self
      · refine ih (fun v hv => hts v (List.mem_cons_of_mem _ hv)) t fun h0 => ht ?_
        simp only [ArrowRel.formalSum, List.map_cons, List.sum_cons, Finsupp.add_apply] at h0 ⊢
        rw [h0, add_zero]
        exact Finsupp.single_eq_of_ne (Ne.symm h)
  rcases hr with ((((((⟨d, d', -, -, hs, rfl⟩ | ⟨d, a, b, -, -, -, -, rfl | rfl⟩) |
    ⟨-, d, a, -, -, rfl⟩) | ⟨d, v, m, -, -, -, hm, rfl⟩) | ⟨d, k, a, -, -, -, rfl⟩) |
    ⟨ho, -⟩) | ⟨ho, -⟩)
  · refine ⟨Mark.wen ∈ d.marks, fun t ht => ?_⟩
    have hd : Mark.wen ∈ d'.marks ↔ Mark.wen ∈ d.marks := by
      rcases hs with hs | ⟨σ, rfl⟩
      · exact wen_mem_iff_of_same hs
      · rw [Diagram.marks_mapMarks, List.mem_map]
        exact ⟨fun ⟨e, he, h⟩ => by
            rcases e with (c | c) | u <;> first | exact he | exact absurd h Sum.inl_ne_inr,
          fun h => ⟨_, h, rfl⟩⟩
    by_cases h1 : d = t
    · exact h1 ▸ Iff.rfl
    · by_cases h2 : d' = t
      · exact h2 ▸ hd
      · exact absurd (by simp [Finsupp.single_eq_of_ne (Ne.symm h1),
          Finsupp.single_eq_of_ne (Ne.symm h2)]) ht
  · exact ⟨_, hlist _ (Mark.wen ∈ d.marks)
      (by simp [ArrowRel.tcTerms, wen_mem_reattach_iff, over_ne_wen])⟩
  · exact ⟨_, hlist _ (Mark.wen ∈ d.marks)
      (by simp [ArrowRel.fourTTerms, wen_mem_reattach_iff, over_ne_wen, under_ne_wen])⟩
  · exact ⟨_, hlist _ (Mark.wen ∈ d.marks)
      (by simp [ArrowRel.riTerms, wen_mem_reattach_iff, over_ne_wen, under_ne_wen])⟩
  · refine ⟨_, hlist _ (Mark.wen ∈ d.marks) fun u hu => ?_⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hu
    exact (wen_mem_insertAt_iff _ _ hm).trans (wen_mem_remove_iff d hm)
  · refine ⟨Mark.wen ∈ d.marks, fun t ht => ?_⟩
    obtain rfl : ArrowRel.cpTerm d k a = t := by
      by_contra h
      exact ht (Finsupp.single_eq_of_ne (Ne.symm h))
    exact (wen_mem_insertAt_iff _ _ (under_ne_wen a)).trans (wen_mem_remove_iff d (under_ne_wen a))
  · exact absurd ho (by decide)
  · exact absurd ho (by decide)

/-- The orientable version gives back the source's presentation on skeleta without wens: a
combination of diagrams without wens is a linear combination of the relations of
`ArrowRel K true` exactly when it is one of those among them that involve only diagrams
without wens, so the marks for wens play no part. -/
theorem mem_span_oriented_iff_wenFree (K : Type*) [Field K] (ri : Bool)
    {x : Diagram Unit →₀ K} (hx : ∀ d, x d ≠ 0 → Mark.wen ∉ d.marks) :
    x ∈ Submodule.span K (ArrowRel K true ri) ↔
      x ∈ Submodule.span K
        {r | r ∈ ArrowRel K true ri ∧ ∀ d, r d ≠ 0 → Mark.wen ∉ d.marks} := by
  classical
  refine ⟨fun h => ?_, fun h => Submodule.span_mono (fun r hr => hr.1) h⟩
  have key : ∀ y ∈ Submodule.span K (ArrowRel K true ri),
      y.filter (fun d => Mark.wen ∉ d.marks) ∈ Submodule.span K
        {r | r ∈ ArrowRel K true ri ∧ ∀ d, r d ≠ 0 → Mark.wen ∉ d.marks} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem r hr =>
      rcases projection_relation_oriented K ri hr with h | h
      · rw [h]
        exact Submodule.subset_span ⟨hr, fun d hd => (Finsupp.filter_eq_self_iff _ _).1 h d hd⟩
      · rw [h]
        exact Submodule.zero_mem _
    | zero => rw [Finsupp.filter_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Finsupp.filter_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Finsupp.filter_smul]; exact Submodule.smul_mem _ c ha
  have := key x h
  rwa [(Finsupp.filter_eq_self_iff _ _).2 fun d hd => hx d hd] at this

end ArrowSanity

end WFoamB
