import Canon.Lemmas.Links2.FatGraph.Move

/-!
# Moves on fat graphs

A fat graph on a closed oriented surface can be changed without changing the surface: an edge
between two different vertices is contracted to a vertex, a vertex is expanded into an edge, or the
ends of some edges slide along another edge.

## Main definitions

* `Published2.FatGraphMove.contract`: contraction of an edge.
* `Published2.FatGraphMove.expand`: expansion of a vertex into an edge.
* `Published2.FatGraphMove.slide`: sliding of links along an edge.
-/

open Equiv Equiv.Perm

namespace Published2.FatGraphMove

variable {V L : Type*} (Γ : FatGraph V L)

open Classical in
/-- The fat graph `Γ / e`, in which an edge `e` between two different vertices is contracted to a
vertex. The cyclic orders at the two ends of `e` are joined into one at the places of `e`. The edge
is left out of the boundaries of the plaquettes, which keep their marks.

See more: dfkls-jones-polynomial-graphs p.8
Convention: the vertex that comes from the edge is named by the target of `e`. -/
noncomputable def contract (e : L) (he : Γ.source e ≠ Γ.target e) :
    FatGraph {x : V // x ≠ Γ.source e} {i : L // ¬ (i = e ∨ i = Γ.reverse e)} where
  reverse i := ⟨Γ.reverse i, mt Γ.reverse_eq_or_eq_iff.1 i.2⟩
  reverse_reverse i := Subtype.ext (Γ.reverse_reverse i)
  reverse_ne i h := Γ.reverse_ne i (congrArg Subtype.val h)
  target i := ⟨if Γ.target i = Γ.source e then Γ.target e else Γ.target i, by
    split_ifs with h
    exacts [he.symm, h]⟩
  next := (((Γ.next * swap e (Γ.reverse e)).takeOut e).takeOut (Γ.reverse e)).subtypePerm
    fun _ => not_congr Γ.joinNext_eq_or_eq_iff
  target_next i := Subtype.ext (Γ.apply_joinNext
    (f := fun i => if Γ.target i = Γ.source e then Γ.target e else Γ.target i)
    (fun i => by rw [Γ.target_next]) (by rw [if_neg he.symm]; exact if_pos rfl))
  sameCycle i j h := sameCycle_subtypePerm.2
    (Γ.sameCycle_joinNext he i.2 j.2 (congrArg Subtype.val h))
  finite_links := have := Γ.finite_links; inferInstance
  finite_vertices := have := Γ.finite_vertices; inferInstance
  marked := {i | i.1 ∈ Γ.marked}
  marked_face i := Γ.reverse_joinNext_mem_marked i.2
  markedVertices := {x | x.1 ∈ Γ.markedVertices ∨ x = Γ.target e ∧ e ∈ Γ.marked ∧ Γ.next e = e ∧
    Γ.next (Γ.reverse e) = Γ.reverse e}
  target_ne_markedVertices i _ hx h := Γ.ite_target_ne he i.2 hx (congrArg Subtype.val h)

open Classical in
/-- The fat graph in which a vertex of `Γ` is expanded into an edge, the inverse of a contraction.
The two ends of the new edge are placed in the cyclic order at the vertex, one after the link `a`
and one after the link `b`, and the vertex is cut in two there: the links after `a` up to `b` end at
a new vertex, the others at the old one.

See more: penner-cell-decomposition-compactification p.25
Convention: the vertex meets a link; if `a = b`, all its links go to the new vertex. The new vertex is `none`, and the new edge ends there in the direction `inr true`. -/
noncomputable def expand (a b : L) (hab : Γ.target a = Γ.target b) :
    FatGraph (Option V) (L ⊕ Bool) where
  reverse := Sum.map Γ.reverse not
  reverse_reverse i := by rcases i with i | s <;> simp [Γ.reverse_reverse]
  reverse_ne i := by rcases i with i | s <;> simp [Γ.reverse_ne]
  target := Sum.elim (fun i => if i ∈ Γ.next.arc a b then none else some (Γ.target i))
    fun s => if s then none else some (Γ.target a)
  next := Γ.next.sumCongr 1 * swap (Sum.inl a) (Sum.inr false) * swap (Sum.inl b) (Sum.inr true) *
    swap (Sum.inr true) (Sum.inr false)
  target_next i := by
    rw [Γ.elim_expand_target hab, Γ.elim_expand_target hab]
    exact if_congr sameCycle_apply_right rfl (congrArg some (Γ.elim_target_expandNext hab))
  sameCycle i j h := by
    rw [Γ.elim_expand_target hab, Γ.elim_expand_target hab] at h
    split_ifs at h with hi hj hj
    exacts [hi.symm.trans hj, Γ.sameCycle_expandNext hab hi hj (Option.some.inj h)]
  finite_links := have := Γ.finite_links; inferInstance
  finite_vertices := have := Γ.finite_vertices; inferInstance
  marked := {i | Sum.elim id (fun s : Bool => if s then a else b) i ∈ Γ.marked}
  marked_face i := Γ.elim_expandNext_mem_marked (a := a) (b := b) (k := i)
  markedVertices := some '' Γ.markedVertices
  target_ne_markedVertices i := by
    rintro _ ⟨x, hx, rfl⟩ h
    rw [Γ.elim_expand_target hab] at h
    split_ifs at h
    rcases i with i | s
    exacts [Γ.target_ne_markedVertices i x hx (Option.some.inj h),
      Γ.target_ne_markedVertices a x hx (Option.some.inj h)]

open Classical in
/-- The fat graph in which some links slide along an edge. The links that slide are those after `a`
up to `b`, at the vertex of `Γ` where `a` and `b` end. They slide along the edge that follows them,
which is not one of them, to its other end, and are put there into the cyclic order right after it.

See more: standard notion (Bene, A chord diagrammatic presentation of the mapping class group of a once bordered surface)
Convention: any number of successive links may slide together; one link `i` slides if `a` is the link before `i` and `b = i`. -/
noncomputable def slide (a b : L) (hab : Γ.target a = Γ.target b)
    (h : Γ.next b ∉ Γ.next.arc a b) (h' : Γ.reverse (Γ.next b) ∉ Γ.next.arc a b) :
    FatGraph V L where
  toLinkGraph := { Γ.toLinkGraph with
    target i := if i ∈ Γ.next.arc a b then Γ.source (Γ.next b) else Γ.target i }
  next := Γ.next * swap a b * swap b (Γ.reverse (Γ.next b))
  target_next _ := Γ.ite_target_slideNext hab h'
  sameCycle _ _ := Γ.sameCycle_slideNext hab h'
  finite_links := Γ.finite_links
  finite_vertices := Γ.finite_vertices
  marked := {i | (if i = Γ.reverse (Γ.next b) then a else i) ∈ Γ.marked}
  marked_face _ := Γ.ite_slideNext_mem_marked h h'
  markedVertices := Γ.markedVertices
  target_ne_markedVertices i x hx := by
    dsimp only
    split_ifs
    exacts [Γ.target_ne_markedVertices _ x hx, Γ.target_ne_markedVertices i x hx]

end Published2.FatGraphMove
