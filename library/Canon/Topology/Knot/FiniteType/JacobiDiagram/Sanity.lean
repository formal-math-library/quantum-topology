import Canon.Lemmas.JacobiGroup.ChordSpan
import Canon.Lemmas.JacobiGroup.ConwayHom
import Canon.Lemmas.JacobiGroup.IHX
import Canon.Topology.Knot.FiniteType.JacobiDiagram
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for uni-trivalent graphs on a 1-manifold

A `UniTrivalentGraph α` is given by its half-edges, the involution `pair` sending a half-edge to
the other half of its edge, the map `rot` sending a half-edge to the next one at its vertex, and
the partial map `foot` giving the point of `α` at a vertex.

The general tests prove that every edge has two half-edges, that every vertex has valence `1` or
`3`, that only vertices of valence `1` carry points of `α` and that different vertices carry
different points, and that the connected components are well defined. The examples are graphs on
the real line: a chord, an edge with a free end, the tripod, the lollipop (with a loop edge), the
theta graph (with multiple edges) and the disjoint union of a chord and a theta graph. The chord,
the tripod and the lollipop are strict, the others are not. The two cyclic orders at the
trivalent vertex of the tripod give different graphs.

The degree is half the number of vertices, which is even; the section on the degree proves
this and computes the degree of the examples.

The last section is about the two chord terms of the STU relation: the graphs got from a graph
with a trivalent vertex joined to a foot by removing that vertex and putting the two free ends at
two points of `α`. The tripod gives two pairs of chords, one for each order of the two points.
A resolution is unique, has two half-edges fewer and the same degree, and its two points are
different and are not feet of the graph.

The tests of the group `JacobiGroup P k` use the homomorphism to `ℤ` which counts the mixed chord
diagrams, those whose chords all join different components. It shows that such a diagram has
infinite order, in particular the chord between two unknots in the 3-sphere; on the other hand
the isolated chord and the lollipop on one circle vanish, and the group in degree `0` is `ℤ`.

The AS and IHX relations follow from STU, and the chord diagrams generate the group. For a knot the
group in degree `2` is infinite cyclic: two crossing chords on the circle generate it, and a tripod
is minus this generator. That the generator has infinite order is shown by a second homomorphism to
`ℤ`, the weight of the Conway polynomial.
-/

namespace UniTrivalentGraph

namespace Sanity

section Defs

/-- A single chord on the real line: one edge, whose two ends are univalent vertices at the
points `0` and `1`. -/
abbrev chord : UniTrivalentGraph ℝ where
  HalfEdge := Bool
  pair := not
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun h => some (if h then 1 else 0)
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    intro h h' a
    cases h <;> cases h' <;> simp <;> rintro rfl <;> simp

/-- An edge on the real line with one end at the point `0` and the other end free: a univalent
vertex which is given no point of the line. -/
abbrev freeChord : UniTrivalentGraph ℝ where
  HalfEdge := Bool
  pair := not
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun h => if h then some 0 else none
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    intro h h' a
    cases h <;> cases h' <;> simp

/-- The tripod on the real line: a trivalent vertex joined by three edges to univalent vertices
at the points `0`, `1` and `2`. The half-edge `(i, false)` is the end of the `i`-th edge at the
trivalent vertex, and `(i, true)` is its end at the point `i`. -/
abbrev tripod : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => if p.2 then p else (p.1 + 1, p.2)
  rot_rot_rot := by decide
  foot := fun p => if p.2 then some ((p.1 : ℕ) : ℝ) else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a h
    cases b <;> simp_all
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases b <;> cases c <;> simp
    rintro rfl h
    exact (Fin.ext (by exact_mod_cast h)).symm

/-- The lollipop on the real line: a trivalent vertex with a loop edge, joined by one more edge
to a univalent vertex at the point `0`. The half-edges `0`, `1`, `2` are at the trivalent vertex,
`0` and `1` are the two ends of the loop, and `3` is the end at the point `0`. -/
abbrev lollipop : UniTrivalentGraph ℝ where
  HalfEdge := Fin 4
  pair := ![1, 0, 3, 2]
  pair_pair := by decide
  pair_ne := by decide
  rot := ![1, 2, 0, 3]
  rot_rot_rot := by decide
  foot := ![none, none, none, some 0]
  rot_eq_of_foot := by
    intro h a
    fin_cases h <;> simp
  foot_injective := by
    intro h h' a
    fin_cases h <;> fin_cases h' <;> simp

/-- The theta graph on the real line: two trivalent vertices joined by three edges, with no
univalent vertex. The half-edge `(i, b)` is the end of the `i`-th edge at the vertex `b`. -/
abbrev theta : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => (p.1 + 1, p.2)
  rot_rot_rot := by decide
  foot := fun _ => none
  rot_eq_of_foot := by simp
  foot_injective := by simp

/-- The disjoint union of a chord with ends at the points `0` and `1` of the real line and a theta
graph. The half-edges `(3, b)` are the two ends of the chord, and the half-edges `(i, b)` with
`i < 3` form the theta graph. -/
abbrev chordTheta : UniTrivalentGraph ℝ where
  HalfEdge := Fin 4 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => (![1, 2, 0, 3] p.1, p.2)
  rot_rot_rot := by decide
  foot := fun p => if p.1 = 3 then some (if p.2 then 1 else 0) else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a
    fin_cases i <;> simp
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> simp <;> rintro rfl <;> simp

/-- The graph with no half-edges, hence no vertices and no edges. -/
abbrev empty (α : Type*) : UniTrivalentGraph α where
  HalfEdge := PEmpty
  pair := id
  pair_pair := fun h => h.elim
  pair_ne := fun h => h.elim
  rot := id
  rot_rot_rot := fun h => h.elim
  foot := fun h => h.elim
  rot_eq_of_foot := fun h => h.elim
  foot_injective := fun h => h.elim

/-- The tripod with the opposite cyclic order at its trivalent vertex. -/
abbrev tripodOpp : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => if p.2 then p else (p.1 - 1, p.2)
  rot_rot_rot := by decide
  foot := fun p => if p.2 then some ((p.1 : ℕ) : ℝ) else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a h
    cases b <;> simp_all
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases b <;> cases c <;> simp
    rintro rfl h
    exact (Fin.ext (by exact_mod_cast h)).symm

end Defs

section General

variable {α : Type*} (D : UniTrivalentGraph α)

/-- The half-edges at the vertex of the half-edge `h`: the half-edge `h` and the next two
half-edges in the cyclic order. -/
def vertexOf (h : D.HalfEdge) : Finset D.HalfEdge := {h, D.rot h, D.rot (D.rot h)}

/-- The half-edges of the edge of the half-edge `h`: the half-edge `h` and the other half of
its edge. -/
def edgeOf (h : D.HalfEdge) : Finset D.HalfEdge := {h, D.pair h}

/-- Two half-edges are adjacent when the second is the other half of the edge of the first, or
the next half-edge at the vertex of the first. -/
def Adj (h h' : D.HalfEdge) : Prop := h' = D.pair h ∨ h' = D.rot h

/-! ### Edges -/

/-- Every edge has exactly two half-edges. -/
theorem card_edgeOf (h : D.HalfEdge) : (edgeOf D h).card = 2 :=
  Finset.card_pair (D.pair_ne h).symm

/-- The two half-edges of an edge have the same edge. -/
theorem edgeOf_pair (h : D.HalfEdge) : edgeOf D (D.pair h) = edgeOf D h := by
  rw [edgeOf, edgeOf, D.pair_pair, Finset.pair_comm]

/-- The half-edges come in pairs, so their number is even. -/
theorem even_card_halfEdge : Even (Fintype.card D.HalfEdge) := by
  have h := Equiv.Perm.card_fixedPoints_modEq (α := D.HalfEdge) (f := D.pair) (p := 2) (n := 1)
    (funext fun h => D.pair_pair h)
  have h0 : Fintype.card (Function.fixedPoints D.pair) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x => D.pair_ne x.1 x.2⟩
  rw [h0] at h
  exact Nat.even_iff.mpr h

/-! ### Vertices -/

/-- The half-edge after `h` in the cyclic order is at the vertex of `h`. -/
theorem rot_mem_vertexOf (h : D.HalfEdge) : D.rot h ∈ vertexOf D h := by
  simp [vertexOf]

/-- The half-edges at one vertex have the same vertex. -/
theorem vertexOf_rot (h : D.HalfEdge) : vertexOf D (D.rot h) = vertexOf D h := by
  ext x
  simp only [vertexOf, D.rot_rot_rot, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Following the cyclic order any number of times from `h` stays at the vertex of `h`. -/
theorem iterate_rot_mem_vertexOf (n : ℕ) (h : D.HalfEdge) : D.rot^[n] h ∈ vertexOf D h := by
  induction n with
  | zero => simp [vertexOf]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [vertexOf, Finset.mem_insert, Finset.mem_singleton] at ih ⊢
    rcases ih with ih | ih | ih <;> rw [ih]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (D.rot_rot_rot h)

/-- The vertex of `h` has one half-edge exactly when `h` is fixed by the cyclic order. -/
theorem card_vertexOf_eq_one_iff (h : D.HalfEdge) : (vertexOf D h).card = 1 ↔ D.rot h = h := by
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have h1 : h ∈ vertexOf D h := by simp [vertexOf]
    have h2 := rot_mem_vertexOf D h
    rw [hx, Finset.mem_singleton] at h1 h2
    exact h2.trans h1.symm
  · intro hr
    simp [vertexOf, hr]

/-- Every vertex has valence `1` or `3`: there are one or three half-edges at it. -/
theorem card_vertexOf (h : D.HalfEdge) : (vertexOf D h).card = 1 ∨ (vertexOf D h).card = 3 := by
  by_cases hr : D.rot h = h
  · exact Or.inl ((card_vertexOf_eq_one_iff D h).mpr hr)
  · right
    have h2 : D.rot (D.rot h) ≠ h := fun e =>
      hr ((congrArg D.rot e).symm.trans (D.rot_rot_rot h))
    have h3 : D.rot (D.rot h) ≠ D.rot h := fun e =>
      hr (((congrArg D.rot e).trans e).symm.trans (D.rot_rot_rot h))
    rw [vertexOf, Finset.card_insert_of_notMem, Finset.card_pair h3.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hr e.symm, fun e => h2 e.symm⟩

/-! ### Univalent vertices on `α` -/

/-- Only a vertex of valence `1` is given a point of `α`. -/
theorem card_vertexOf_of_foot {h : D.HalfEdge} {a : α} (hf : D.foot h = some a) :
    (vertexOf D h).card = 1 :=
  (card_vertexOf_eq_one_iff D h).mpr (D.rot_eq_of_foot h a hf)

/-- Different vertices are given different points of `α`, so at most as many vertices are given
points as `α` has points. -/
theorem card_filter_foot_le [Fintype α] :
    (Finset.univ.filter fun h => (D.foot h).isSome).card ≤ Fintype.card α := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_le_of_injective
    (fun h : {h // (D.foot h).isSome} => (D.foot h.1).get h.2) fun h h' e => Subtype.ext ?_
  refine D.foot_injective h.1 h'.1 _ (Option.some_get h.2).symm ?_
  have e' : (D.foot h.1).get h.2 = (D.foot h'.1).get h'.2 := e
  rw [e']
  exact (Option.some_get h'.2).symm

/-- On an empty `α` no vertex is given a point. -/
theorem foot_eq_none_of_isEmpty [IsEmpty α] (h : D.HalfEdge) : D.foot h = none := by
  cases hf : D.foot h with
  | none => rfl
  | some a => exact isEmptyElim a

/-! ### Connected components -/

/-- Being joined by a chain of adjacent half-edges is a symmetric relation, so its classes, the
connected components, are well defined. -/
theorem reflTransGen_adj_symm {h h' : D.HalfEdge} (hh : Relation.ReflTransGen (Adj D) h h') :
    Relation.ReflTransGen (Adj D) h' h := by
  induction hh with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with rfl | rfl
    · exact Relation.ReflTransGen.single (Or.inl (D.pair_pair b).symm)
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (show Adj D (D.rot b) (D.rot (D.rot b)) from Or.inr rfl))
        (show Adj D (D.rot (D.rot b)) b from Or.inr (D.rot_rot_rot b).symm)

/-! ### Strict graphs -/

/-- In a strict graph every vertex of valence `1` is given a point of `α`. -/
theorem IsStrict.foot_isSome {D : UniTrivalentGraph α} (hD : D.IsStrict) {h : D.HalfEdge}
    (hc : (vertexOf D h).card = 1) : (D.foot h).isSome :=
  Option.isSome_iff_ne_none.mpr (hD.1 h ((card_vertexOf_eq_one_iff D h).mp hc))

/-- In a strict graph every half-edge is joined by a chain of adjacent half-edges to a vertex of
valence `1`. -/
theorem IsStrict.exists_card_vertexOf_eq_one {D : UniTrivalentGraph α} (hD : D.IsStrict)
    (h : D.HalfEdge) :
    ∃ h', (vertexOf D h').card = 1 ∧ Relation.ReflTransGen (Adj D) h h' := by
  obtain ⟨h', hf, hr⟩ := hD.2 h
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hf
  exact ⟨h', card_vertexOf_of_foot D ha, hr⟩

/-- A strict graph on an empty `α` has no half-edges: each of its components would need a vertex
at a point of `α`. -/
theorem IsStrict.isEmpty_halfEdge [IsEmpty α] {D : UniTrivalentGraph α} (hD : D.IsStrict) :
    IsEmpty D.HalfEdge :=
  ⟨fun h => by
    obtain ⟨h', hf, -⟩ := hD.2 h
    exact hf (foot_eq_none_of_isEmpty D h')⟩

end General

section Examples

/-! ### Examples on the real line -/

/-- The chord is strict: both its vertices are at points of the line. -/
theorem isStrict_chord : chord.IsStrict :=
  ⟨fun h _ => by cases h <;> simp,
    fun h => ⟨h, by cases h <;> simp, Relation.ReflTransGen.refl⟩⟩

/-- The chord has two vertices, so its degree is `1`. -/
theorem degree_chord : chord.degree = 1 := by
  decide

/-- The edge with a free end is not strict: its free end is a vertex of valence `1` which is
given no point of the line. -/
theorem not_isStrict_freeChord : ¬ freeChord.IsStrict :=
  fun h => h.1 false rfl rfl

/-- The tripod is strict. -/
theorem isStrict_tripod : tripod.IsStrict := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, b⟩ hr
    cases b
    · exact absurd hr (by revert i; decide)
    · simp
  · rintro ⟨i, b⟩
    refine ⟨(i, true), by simp, ?_⟩
    cases b
    · exact Relation.ReflTransGen.single (Or.inl rfl)
    · exact Relation.ReflTransGen.refl

/-- The tripod has four vertices, so its degree is `2`. -/
theorem degree_tripod : tripod.degree = 2 := by
  decide

/-- The lollipop is strict: the half-edges of its loop are joined to the vertex on the line
through the cyclic order at the trivalent vertex. -/
theorem isStrict_lollipop : lollipop.IsStrict := by
  refine ⟨?_, fun h => ⟨(3 : Fin 4), by simp, ?_⟩⟩
  · intro h hr
    fin_cases h
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · simp
  · have h23 : Relation.ReflTransGen (Adj lollipop) 2 3 :=
      Relation.ReflTransGen.single (Or.inl rfl)
    have h13 : Relation.ReflTransGen (Adj lollipop) 1 3 :=
      Relation.ReflTransGen.head (Or.inr rfl) h23
    have h03 : Relation.ReflTransGen (Adj lollipop) 0 3 :=
      Relation.ReflTransGen.head (Or.inr rfl) h13
    fin_cases h
    · exact h03
    · exact h13
    · exact h23
    · exact Relation.ReflTransGen.refl

/-- The lollipop has two vertices, so its degree is `1`. -/
theorem degree_lollipop : lollipop.degree = 1 := by
  decide

/-- Loop edges are allowed and count twice in the valence: in the lollipop the two half-edges
of one edge are at the same vertex, and this vertex, met by two edges only, has valence `3`. -/
theorem lollipop_loop :
    lollipop.pair 0 ∈ vertexOf lollipop 0 ∧ (vertexOf lollipop 0).card = 3 := by
  decide

/-- Multiple edges are allowed: the theta graph has two different vertices, of valence `3`, and
each of its three edges joins them. -/
theorem theta_multiple_edges :
    Disjoint (vertexOf theta (0, true)) (vertexOf theta (0, false)) ∧
      ∀ i : Fin 3, (i, true) ∈ vertexOf theta (0, true) ∧
        theta.pair (i, true) ∈ vertexOf theta (0, false) := by
  decide

/-- The theta graph is not strict: it has no vertex of valence `1`. -/
theorem not_isStrict_theta : ¬ theta.IsStrict := fun h => by
  obtain ⟨h', hf, -⟩ := h.2 ((0 : Fin 3), false)
  exact hf rfl

/-- The disjoint union of a chord and a theta graph is not strict: each vertex of valence `1`
is at a point of the line, but the component formed by the theta graph contains no such vertex.
-/
theorem not_isStrict_chordTheta : ¬ chordTheta.IsStrict := by
  intro h
  obtain ⟨h', hf, hr⟩ := h.2 ((0 : Fin 4), false)
  have key : ∀ x y : chordTheta.HalfEdge, Relation.ReflTransGen (Adj chordTheta) x y →
      x.1 ≠ 3 → y.1 ≠ 3 := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hx
      have hb := ih hx
      rcases hbc with rfl | rfl
      · exact hb
      · revert hb
        generalize b = p
        revert p
        decide
  exact hf (if_neg (key _ _ hr (by decide)))

/-- The graph without half-edges is strict, and its degree is `0`. -/
theorem isStrict_empty (α : Type*) : (empty α).IsStrict :=
  ⟨fun h => h.elim, fun h => h.elim⟩

/-- The cyclic order at a trivalent vertex is part of the graph: no bijection between the
half-edges of the tripod and those of the tripod with the opposite cyclic order respects the
edges, the cyclic orders and the points of the line. -/
theorem not_exists_equiv_tripod_tripodOpp :
    ¬ ∃ e : tripod.HalfEdge ≃ tripodOpp.HalfEdge,
      (∀ h, tripodOpp.pair (e h) = e (tripod.pair h)) ∧
        (∀ h, tripodOpp.rot (e h) = e (tripod.rot h)) ∧
          ∀ h, tripodOpp.foot (e h) = tripod.foot h := by
  rintro ⟨e, hp, hr, hf⟩
  have h1 : ∀ i : Fin 3, e (i, true) = (i, true) := fun i =>
    tripodOpp.foot_injective _ _ ((i : ℕ) : ℝ) ((hf (i, true)).trans rfl) rfl
  have h2 : ∀ i : Fin 3, e (i, false) = (i, false) := fun i => by
    have h := hp (i, true)
    rw [h1] at h
    exact h.symm
  have h := hr ((0 : Fin 3), false)
  rw [h2] at h
  have h3 : e (tripod.rot ((0 : Fin 3), false)) = e ((1 : Fin 3), false) := rfl
  rw [h3, h2] at h
  exact absurd h (by decide)

end Examples

section Degree

/-! ### The degree -/

variable {α : Type*} (D : UniTrivalentGraph α)

/-- A half-edge is at the vertex of `h` exactly when it has the same vertex as `h`. -/
theorem mem_vertexOf_iff (h h' : D.HalfEdge) :
    h' ∈ vertexOf D h ↔ vertexOf D h' = vertexOf D h := by
  constructor
  · intro hm
    simp only [vertexOf, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · rfl
    · exact vertexOf_rot D h
    · rw [vertexOf_rot, vertexOf_rot]
  · intro he
    rw [← he]
    simp [vertexOf]

/-- The vertices of `D`: the sets of half-edges at one vertex. -/
def vertices : Finset (Finset D.HalfEdge) := Finset.univ.image (vertexOf D)

/-- The half-edges at trivalent vertices come in threes. -/
theorem card_filter_rot_ne : (Finset.univ.filter fun h => D.rot h ≠ h).card =
    3 * ((Finset.univ.filter fun h => D.rot h ≠ h).image (vertexOf D)).card := by
  classical
  rw [Finset.card_eq_sum_card_image (vertexOf D), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hv
  have hne : D.rot h ≠ h := (Finset.mem_filter.1 hh).2
  have h3 : (vertexOf D h).card = 3 :=
    (card_vertexOf D h).resolve_left fun h1 => hne ((card_vertexOf_eq_one_iff D h).1 h1)
  rw [← h3]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, hx⟩
    exact (mem_vertexOf_iff D h x).2 hx
  · intro hx
    have hx' := (mem_vertexOf_iff D h x).1 hx
    refine ⟨fun hr => hne ((card_vertexOf_eq_one_iff D h).1 ?_), hx'⟩
    rw [← hx']
    exact (card_vertexOf_eq_one_iff D x).2 hr

/-- The number of vertices is the number of half-edges fixed by the cyclic order plus a third of
the number of the other half-edges. -/
theorem card_vertices : (vertices D).card =
    (Finset.univ.filter fun h => D.rot h = h).card +
      (Finset.univ.filter fun h => D.rot h ≠ h).card / 3 := by
  classical
  have hU : ((Finset.univ.filter fun h => D.rot h = h).image (vertexOf D)).card =
      (Finset.univ.filter fun h => D.rot h = h).card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have hb' : D.rot b = b := (Finset.mem_filter.1 hb).2
    have h1 : a ∈ vertexOf D b := by rw [← hab]; simp [vertexOf]
    simpa [vertexOf, hb'] using h1
  have hsplit : vertices D = (Finset.univ.filter fun h => D.rot h = h).image (vertexOf D) ∪
      (Finset.univ.filter fun h => D.rot h ≠ h).image (vertexOf D) := by
    rw [vertices, ← Finset.image_union, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint ((Finset.univ.filter fun h => D.rot h = h).image (vertexOf D))
      ((Finset.univ.filter fun h => D.rot h ≠ h).image (vertexOf D)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hv'
    have h1 := (card_vertexOf_eq_one_iff D a).2 (Finset.mem_filter.1 ha).2
    rw [← hab] at h1
    exact (Finset.mem_filter.1 hb).2 ((card_vertexOf_eq_one_iff D b).1 h1)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hU, card_filter_rot_ne,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- The number of vertices of a uni-trivalent graph is even. -/
theorem even_card_vertices : Even (vertices D).card := by
  classical
  have h1 := even_card_halfEdge D
  have h2 : Fintype.card D.HalfEdge = (Finset.univ.filter fun h => D.rot h = h).card +
      (Finset.univ.filter fun h => D.rot h ≠ h).card := by
    rw [← Finset.card_univ]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have h3 := card_filter_rot_ne D
  rw [card_vertices, h3, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [h2, h3] at h1
  rw [Nat.even_iff] at h1 ⊢
  omega

/-- The degree is half the number of vertices, and this half is a whole number. -/
theorem two_mul_degree : 2 * D.degree = (vertices D).card := by
  rw [degree, ← card_vertices]
  exact Nat.two_mul_div_two_of_even (even_card_vertices D)

/-! ### Values of the degree -/

/-- The tripod has four vertices: three of valence `1` and one of valence `3`. -/
theorem card_vertices_tripod : (vertices tripod).card = 4 := by
  decide

/-- The theta graph, a trivalent graph with two vertices and no vertex on the line, has
degree `1`. -/
theorem degree_theta : theta.degree = 1 := by
  decide

/-- The edge with a free end, which is not strict, has two vertices and degree `1`. -/
theorem degree_freeChord : freeChord.degree = 1 := by
  decide

/-- The disjoint union of a chord and a theta graph has four vertices and degree `2`, the sum
of the degrees of the two graphs. -/
theorem degree_chordTheta : chordTheta.degree = 2 := by
  decide

/-- The graph without half-edges has degree `0`. -/
theorem degree_empty (α : Type*) : (empty α).degree = 0 := by
  rw [degree, Finset.univ_eq_empty, Finset.filter_empty, Finset.filter_empty, Finset.card_empty]

end Degree

section STU

/-! ### Resolutions of a trivalent vertex next to the line (the two chord terms of STU) -/

/-- Two chords on the real line: one with ends at the points `1 / 2` and `1`, one with ends at
the points `0` and `2`. The half-edge `(i, b)` is an end of the `i`-th chord. -/
noncomputable abbrev stuT : UniTrivalentGraph ℝ where
  HalfEdge := Bool × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun p => some (if p.1 then (if p.2 then 2 else 0) else (if p.2 then 1 else 1 / 2))
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases i <;> cases j <;> cases b <;> cases c <;> simp <;> rintro rfl <;> norm_num

/-- Two chords on the real line: one with ends at the points `0` and `1`, one with ends at the
points `1 / 2` and `2`. The half-edge `(i, b)` is an end of the `i`-th chord. -/
noncomputable abbrev stuU : UniTrivalentGraph ℝ where
  HalfEdge := Bool × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun p => some (if p.1 then (if p.2 then 2 else 1 / 2) else (if p.2 then 1 else 0))
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases i <;> cases j <;> cases b <;> cases c <;> simp <;> rintro rfl <;> norm_num

/-- The map of half-edges from two chords to the tripod which sends the `i`-th chord to the
edge `i + 1` of the tripod. -/
def chordsToTripod (p : Bool × Bool) : Fin 3 × Bool := (if p.1 then 2 else 1, p.2)

/-- The map from the two chords to the tripod is injective. -/
theorem chordsToTripod_injective : Function.Injective chordsToTripod := by decide

/-- The map from the two chords to the tripod misses exactly the two half-edges of the edge `0`
of the tripod. -/
theorem exists_chordsToTripod_iff (h : Fin 3 × Bool) :
    (∃ t, chordsToTripod t = h) ↔ h ≠ (0, true) ∧ h ≠ (0, false) := by
  revert h
  decide

/-- The tripod has a foot at the point `0`. Removing the edge at this foot together with the
trivalent vertex, and putting the free end of the edge `1` at the point `1 / 2` and the free end
of the edge `2` at the point `0`, gives the chords `1 / 2 — 1` and `0 — 2`. -/
theorem isSTUResolution_tripod_stuT : tripod.IsSTUResolution stuT (0, true) 0 (1 / 2) := by
  refine ⟨chordsToTripod, chordsToTripod_injective, exists_chordsToTripod_iff, ?_⟩
  rintro ⟨i, b⟩
  cases i <;> cases b <;> refine ⟨rfl, ?_⟩ <;> simp [chordsToTripod]

/-- With the two points exchanged, the same removal gives the other two chords, `0 — 1` and
`1 / 2 — 2`. -/
theorem isSTUResolution_tripod_stuU : tripod.IsSTUResolution stuU (0, true) (1 / 2) 0 := by
  refine ⟨chordsToTripod, chordsToTripod_injective, exists_chordsToTripod_iff, ?_⟩
  rintro ⟨i, b⟩
  cases i <;> cases b <;> refine ⟨rfl, ?_⟩ <;> simp [chordsToTripod]

/-- The order of the two points matters: the chords `0 — 1` and `1 / 2 — 2` do not arise from
the tripod when the free end of the edge `1` is put at `1 / 2` and that of the edge `2` at `0`. -/
theorem not_isSTUResolution_tripod_stuU : ¬ tripod.IsSTUResolution stuU (0, true) 0 (1 / 2) := by
  rintro ⟨e, -, hrange, h⟩
  obtain ⟨t, ht⟩ := (hrange ((1 : Fin 3), false)).2 (by decide)
  have h1 := (h t).2
  rw [if_pos (by rw [ht]; rfl)] at h1
  have ht' : t = (true, false) := by
    obtain ⟨i, b⟩ := t
    have h2 := h1.2
    cases i <;> cases b <;> simp at h2 <;> norm_num at h2
    rfl
  subst ht'
  have h3 : e (true, true) = ((1 : Fin 3), true) := by
    have := (h (true, false)).1
    rw [ht] at this
    exact this.symm
  have h4 := (h (true, true)).2
  rw [h3, if_neg (by decide), if_neg (by decide)] at h4
  have h5 := h4.2
  simp at h5

/-! ### General properties of resolutions -/


variable {α : Type*} {D T T' : UniTrivalentGraph α} {h₀ : D.HalfEdge} {a b : α}

/-- A resolution has two half-edges fewer than the graph: the edge at the foot is removed. -/
theorem IsSTUResolution.card_halfEdge (h : D.IsSTUResolution T h₀ a b) :
    Fintype.card T.HalfEdge + 2 = Fintype.card D.HalfEdge :=
  h.card_halfEdge

/-- The resolution is determined by the graph, the foot and the two points: two resolutions
differ by a bijection of half-edges which respects the edges, the cyclic orders and the points. -/
theorem IsSTUResolution.unique (h : D.IsSTUResolution T h₀ a b)
    (h' : D.IsSTUResolution T' h₀ a b) :
    ∃ σ : T.HalfEdge ≃ T'.HalfEdge, (∀ t, T'.pair (σ t) = σ (T.pair t)) ∧
      (∀ t, T'.rot (σ t) = σ (T.rot t)) ∧ ∀ t, T'.foot (σ t) = T.foot t := by
  obtain ⟨e, he, hrange, hc⟩ := h
  obtain ⟨e', he', hrange', hc'⟩ := h'
  have hex : ∀ t, ∃ t', e' t' = e t := fun t => (hrange' _).2 ((hrange _).1 ⟨t, rfl⟩)
  have hex' : ∀ t', ∃ t, e t = e' t' := fun t' => (hrange _).2 ((hrange' _).1 ⟨t', rfl⟩)
  choose f hf using hex
  choose g hg using hex'
  let σ : T.HalfEdge ≃ T'.HalfEdge :=
    { toFun := f
      invFun := g
      left_inv := fun t => he (by rw [hg, hf])
      right_inv := fun t' => he' (by rw [hf, hg]) }
  have hσ : ∀ t, e' (σ t) = e t := hf
  refine ⟨σ, fun t => he' ?_, fun t => ?_, fun t => ?_⟩
  · rw [hσ, ← (hc' (σ t)).1, hσ, (hc t).1]
  · have h1 := (hc t).2
    have h2 := (hc' (σ t)).2
    rw [hσ] at h2
    split_ifs at h1 h2 with hx hy
    · rw [h1.1, h2.1]
    · rw [h1.1, h2.1]
    · exact he' (by rw [hσ, ← h2.1, h1.1])
  · have h1 := (hc t).2
    have h2 := (hc' (σ t)).2
    rw [hσ] at h2
    split_ifs at h1 h2 with hx hy
    · rw [h1.2, h2.2]
    · rw [h1.2, h2.2]
    · rw [h1.2, h2.2]

/-- At a trivalent vertex joined to a univalent one, the three half-edges at the trivalent vertex
and the half-edge at the univalent vertex are four different half-edges. -/
theorem rot_pair_ne (h0 : D.rot h₀ = h₀) (hx : D.rot (D.pair h₀) ≠ D.pair h₀) :
    D.rot (D.pair h₀) ≠ h₀ ∧ D.rot (D.rot (D.pair h₀)) ≠ h₀ ∧
      D.rot (D.rot (D.pair h₀)) ≠ D.pair h₀ ∧ D.rot (D.rot (D.pair h₀)) ≠ D.rot (D.pair h₀) := by
  have h3 := D.rot_rot_rot (D.pair h₀)
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [h1, h0, h0] at h3
    exact D.pair_ne h₀ h3.symm
  · rw [h1, h0] at h3
    exact D.pair_ne h₀ h3.symm
  · rw [h1] at h3
    exact hx h3
  · rw [h1, h1] at h3
    exact hx h3

/-- In a resolution at a trivalent vertex the two new ends are univalent vertices at the points
`b` and `a`, and they are different half-edges. -/
theorem IsSTUResolution.exists_foot (h : D.IsSTUResolution T h₀ a b) (h0 : D.rot h₀ = h₀)
    (hx : D.rot (D.pair h₀) ≠ D.pair h₀) :
    ∃ t₁ t₂, t₁ ≠ t₂ ∧ T.foot t₁ = some b ∧ T.foot t₂ = some a := by
  obtain ⟨e, he, hrange, hc⟩ := h
  obtain ⟨n1, n2, n3, n4⟩ := rot_pair_ne h0 hx
  obtain ⟨t₁, ht₁⟩ := (hrange (D.rot (D.pair h₀))).2 ⟨n1, hx⟩
  obtain ⟨t₂, ht₂⟩ := (hrange (D.rot (D.rot (D.pair h₀)))).2 ⟨n2, n3⟩
  refine ⟨t₁, t₂, fun h12 => n4 (ht₂.symm.trans ((congrArg e h12.symm).trans ht₁)), ?_, ?_⟩
  · have h1 := (hc t₁).2
    rw [if_pos ht₁] at h1
    exact h1.2
  · have h1 := (hc t₂).2
    rw [if_neg (by rw [ht₂]; exact n4), if_pos ht₂] at h1
    exact h1.2

/-- The two points of a resolution at a trivalent vertex are different. -/
theorem IsSTUResolution.ne (h : D.IsSTUResolution T h₀ a b) (h0 : D.rot h₀ = h₀)
    (hx : D.rot (D.pair h₀) ≠ D.pair h₀) : a ≠ b := by
  obtain ⟨t₁, t₂, h12, h1, h2⟩ := IsSTUResolution.exists_foot h h0 hx
  rintro rfl
  exact h12 (T.foot_injective _ _ _ h1 h2)

/-- The two points of a resolution at a trivalent vertex are new: no other foot of the graph is
at one of them. -/
theorem IsSTUResolution.foot_ne (h : D.IsSTUResolution T h₀ a b) (h0 : D.rot h₀ = h₀)
    (hx : D.rot (D.pair h₀) ≠ D.pair h₀) {h₁ : D.HalfEdge} {c : α} (hc : D.foot h₁ = some c)
    (h10 : h₁ ≠ h₀) : c ≠ a ∧ c ≠ b := by
  obtain ⟨e, he, hrange, hcond⟩ := h
  obtain ⟨n1, n2, n3, n4⟩ := rot_pair_ne h0 hx
  have hfix : D.rot h₁ = h₁ := D.rot_eq_of_foot h₁ c hc
  have m1 : h₁ ≠ D.pair h₀ := fun h => hx (by rw [← h]; exact hfix)
  have m2 : h₁ ≠ D.rot (D.pair h₀) := fun h => n4 (by rw [← h]; exact hfix)
  have m3 : h₁ ≠ D.rot (D.rot (D.pair h₀)) := fun h => n3 (by
    have := D.rot_rot_rot (D.pair h₀)
    rw [← h, hfix] at this
    rw [← h]
    exact this)
  obtain ⟨t, ht⟩ := (hrange h₁).2 ⟨h10, m1⟩
  obtain ⟨t₁, ht₁⟩ := (hrange (D.rot (D.pair h₀))).2 ⟨n1, hx⟩
  obtain ⟨t₂, ht₂⟩ := (hrange (D.rot (D.rot (D.pair h₀)))).2 ⟨n2, n3⟩
  have f1 := (hcond t₁).2
  rw [if_pos ht₁] at f1
  have f2 := (hcond t₂).2
  rw [if_neg (by rw [ht₂]; exact n4), if_pos ht₂] at f2
  have f := (hcond t).2
  rw [if_neg (by rw [ht]; exact m2), if_neg (by rw [ht]; exact m3), ht, hc] at f
  constructor
  · rintro rfl
    exact m3 (by rw [← ht, ← ht₂, T.foot_injective _ _ _ f.2 f2.2])
  · rintro rfl
    exact m2 (by rw [← ht, ← ht₁, T.foot_injective _ _ _ f.2 f1.2])

/-- A resolution at a trivalent vertex joined to a univalent one has the degree of the graph:
the two vertices removed are replaced by the two new univalent vertices. -/
theorem IsSTUResolution.degree_eq (h : D.IsSTUResolution T h₀ a b) (h0 : D.rot h₀ = h₀)
    (hx : D.rot (D.pair h₀) ≠ D.pair h₀) : T.degree = D.degree :=
  h.degree_eq ⟨h0, hx⟩

end STU

noncomputable section Group

/-! ### The group `A_k` of a pattern of components -/

open Set unitInterval
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M} {k : ℕ}

/-- The element of `A_k` given by a generator. -/
def classOf (D : {D // IsGenerator P k D}) : JacobiGroup P k :=
  QuotientAddGroup.mk (.of (Quot.mk _ D))

/-- Isotopic generators give the same element. -/
theorem classOf_eq_of_isIsotopic {D D' : {D // IsGenerator P k D}} (h : IsIsotopic D.1 D'.1) :
    classOf D = classOf D' :=
  congrArg (fun c => (QuotientAddGroup.mk (FreeAbelianGroup.of c) : JacobiGroup P k))
    (Quot.sound h)

/-- A mixed chord diagram: every vertex is univalent and every chord joins two different
components of the 1-manifold. -/
def IsMixed (D : UniTrivalentGraph P.Source) : Prop :=
  ∀ h, D.rot h = h ∧ ∀ a b, D.foot h = some a → D.foot (D.pair h) = some b →
    connectedComponent a ≠ connectedComponent b

/-- Two points of one preconnected set lie in the same component. -/
theorem component_eq_of_mem {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) : connectedComponent a = connectedComponent b :=
  connectedComponent_eq (hs.subset_connectedComponent ha hb)

/-- A map of half-edges along which mixedness pulls back. -/
theorem IsMixed.comap {D D' : UniTrivalentGraph P.Source} (j : D.HalfEdge → D'.HalfEdge)
    (hpair : ∀ t, D'.pair (j t) = j (D.pair t))
    (hrot : ∀ t, D'.rot (j t) = j t → D.rot t = t)
    (hfoot : ∀ t a, D.foot t = some a →
      ∃ a', D'.foot (j t) = some a' ∧ connectedComponent a = connectedComponent a')
    (hD' : IsMixed D') : IsMixed D := by
  refine fun t => ⟨hrot t (hD' (j t)).1, fun a b ha hb => ?_⟩
  obtain ⟨a', ha', hca⟩ := hfoot t a ha
  obtain ⟨b', hb', hcb⟩ := hfoot _ b hb
  rw [hca, hcb]
  exact (hD' (j t)).2 a' b' ha' (by rw [hpair]; exact hb')

/-- An isotopy keeps every foot on its component, so mixedness is an invariant. -/
theorem isMixed_iff_of_isIsotopic {D D' : UniTrivalentGraph P.Source} (h : IsIsotopic D D') :
    IsMixed D ↔ IsMixed D' := by
  obtain ⟨e, φ, ⟨F⟩, he⟩ := h
  have hφ : ∀ x, connectedComponent x = connectedComponent (φ x) := fun x =>
    component_eq_of_mem (isPreconnected_range (f := fun t : I => F (t, x)) (by fun_prop))
      ⟨0, F.apply_zero x⟩ ⟨1, F.apply_one x⟩
  constructor
  · refine IsMixed.comap e.symm (fun t => ?_) (fun t ht => ?_) (fun t a ha => ?_)
    · apply e.injective
      rw [← (he _).1, e.apply_symm_apply, e.apply_symm_apply]
    · have h1 := (he (e.symm t)).2.1
      rw [ht, e.apply_symm_apply] at h1
      exact h1
    · have h1 := (he (e.symm t)).2.2
      rw [e.apply_symm_apply, ha] at h1
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h1.symm
      exact ⟨c, hc, (hφ c).symm⟩
  · refine IsMixed.comap e (fun t => (he t).1) (fun t ht => e.injective ?_) (fun t a ha => ?_)
    · rw [← (he t).2.1, ht]
    · exact ⟨φ a, by rw [(he t).2.2, ha, Option.map_some], hφ a⟩

/-- The two chord terms of an STU relation differ only in the order of two feet on one component,
so one is mixed when the other is. -/
theorem isMixed_of_resolution {S T U : UniTrivalentGraph P.Source} {h₀ : S.HalfEdge}
    {a b : P.Source} (hT : S.IsSTUResolution T h₀ a b) (hU : S.IsSTUResolution U h₀ b a)
    (hab : connectedComponent a = connectedComponent b) (h : IsMixed U) : IsMixed T := by
  obtain ⟨e, he, hr, hc⟩ := hT
  obtain ⟨e', he', hr', hc'⟩ := hU
  choose j hj using fun t => (hr' (e t)).2 ((hr _).1 ⟨t, rfl⟩)
  refine IsMixed.comap j (fun t => he' ?_) (fun t ht => ?_) (fun t c ht => ?_) h
  · rw [hj, ← (hc' (j t)).1, hj, (hc t).1]
  · have h1 := (hc t).2
    have h2 := (hc' (j t)).2
    rw [hj] at h2
    split_ifs at h1 h2
    · exact h1.1
    · exact h1.1
    · exact he (by rw [← h1.1, h2.1, ht, hj])
  · have h1 := (hc t).2
    have h2 := (hc' (j t)).2
    rw [hj] at h2
    split_ifs at h1 h2
    · rw [ht, Option.some_inj] at h1
      exact ⟨a, h2.2, h1.2 ▸ hab.symm⟩
    · rw [ht, Option.some_inj] at h1
      exact ⟨b, h2.2, h1.2 ▸ hab⟩
    · exact ⟨c, by rw [h2.2, ← h1.2, ht], rfl⟩

open Classical in
/-- Counting mixed chord diagrams is a homomorphism on `A_k`: it is `1` on each mixed chord
diagram and `0` on every other generator. In degree `1` on two components it is their linking
number. -/
theorem exists_mixedCount :
    ∃ φ : JacobiGroup P k →+ ℤ, ∀ D, φ (classOf D) = if IsMixed D.1 then 1 else 0 := by
  let g : GeneratorClass P k → ℤ := Quot.lift (fun D => if IsMixed D.1 then 1 else 0)
    fun D D' h => by simp only [isMixed_iff_of_isIsotopic h]
  refine ⟨QuotientAddGroup.lift _ (FreeAbelianGroup.lift g) ?_, fun D => ?_⟩
  · refine (AddSubgroup.closure_le _).2 fun x hx => ?_
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    rcases hx with ⟨D, ⟨h, f, hf, -, h0, h1, -⟩, rfl⟩ |
      ⟨S, T, U, ⟨h₀, f, hf, -, -, hx, -, hT, hU⟩, rfl⟩
    · refine (FreeAbelianGroup.lift_apply_of g _).trans (if_neg fun hm => (hm h).2 _ _ h0 h1 ?_)
      exact component_eq_of_mem (isPreconnected_range hf) ⟨0, rfl⟩ ⟨1, rfl⟩
    · have hS : ¬ IsMixed S.1 := fun hm => hx (hm _).1
      have hab : connectedComponent (f 0) = connectedComponent (f 1) :=
        component_eq_of_mem (isPreconnected_range hf) ⟨0, rfl⟩ ⟨1, rfl⟩
      have hTU : IsMixed T.1 ↔ IsMixed U.1 :=
        ⟨isMixed_of_resolution hU hT hab.symm, isMixed_of_resolution hT hU hab⟩
      have hg : ∀ D, FreeAbelianGroup.lift g (.of (Quot.mk _ D)) = if IsMixed D.1 then 1 else 0 :=
        fun D => FreeAbelianGroup.lift_apply_of g _
      rw [map_add, map_sub, hg, hg, hg, if_neg hS]
      simp only [hTU]
      omega
  · exact FreeAbelianGroup.lift_apply_of g _

/-- A mixed chord diagram has infinite order in `A_k`. -/
theorem classOf_infinite_order {D : {D // IsGenerator P k D}} (h : IsMixed D.1) {n : ℤ}
    (hn : n • classOf D = 0) : n = 0 := by
  obtain ⟨φ, hφ⟩ := exists_mixedCount (P := P) (k := k)
  simpa [map_zsmul, hφ, h] using congrArg φ hn

/-- The point of angle `θ` on the circle `c`. -/
abbrev circlePoint (c : P.circles) (θ : ℝ) : P.Source := .inl ⟨c, Circle.exp θ⟩

theorem circlePoint_zero_ne_one (c : P.circles) : circlePoint c 0 ≠ circlePoint c 1 := by
  intro h
  simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.two_le_pi
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    nlinarith
  · simp at hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith

theorem circlePoint_notMem_sourceBoundary (c : P.circles) (θ : ℝ) :
    circlePoint c θ ∉ P.sourceBoundary := by
  rintro ⟨e, he⟩
  exact Sum.inr_ne_inl he

/-- The arc of the circle `c` from the angle `0` to the angle `1`. -/
abbrev unitArc (c : P.circles) (t : I) : P.Source := circlePoint c t

theorem continuous_unitArc (c : P.circles) : Continuous (unitArc c) :=
  continuous_inl.comp (continuous_sigmaMk.comp (Circle.exp.continuous.comp continuous_subtype_val))

theorem isOrientedArc_unitArc (c : P.circles) :
    LinkPattern.Link.IsOrientedArc (P := P) (unitArc c) :=
  ⟨fun t => t, continuous_subtype_val, fun _ _ h => h,
    .inl ⟨by simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; linarith [Real.two_le_pi], c,
      fun _ => rfl⟩⟩

/-- One chord with its ends at two given points. -/
abbrev chordOn {α : Type*} (a b : α) (hab : a ≠ b) : UniTrivalentGraph α where
  HalfEdge := Bool
  pair := not
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun h => some (if h then b else a)
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    intro h h' x
    cases h <;> cases h' <;> simp <;> rintro rfl <;> simp [hab, hab.symm]

theorem isGenerator_chordOn {a b : P.Source} (hab : a ≠ b) (ha : a ∉ P.sourceBoundary)
    (hb : b ∉ P.sourceBoundary) : IsGenerator P 1 (chordOn a b hab) :=
  ⟨⟨fun _ _ => by simp, fun h => ⟨h, by simp, .refl⟩⟩, by simp [degree],
    fun h x hx => by cases h <;> simp at hx <;> subst hx <;> assumption⟩

/-- The chord between the angles `0` and `1` of one circle. -/
abbrev selfChord (c : P.circles) : {D // IsGenerator P 1 D} :=
  ⟨chordOn (circlePoint c 0) (circlePoint c 1) (circlePoint_zero_ne_one c),
    isGenerator_chordOn _ (circlePoint_notMem_sourceBoundary c 0)
      (circlePoint_notMem_sourceBoundary c 1)⟩

/-- The same chord with its two half-edges named the other way round. -/
abbrev selfChordRev (c : P.circles) : {D // IsGenerator P 1 D} :=
  ⟨chordOn (circlePoint c 1) (circlePoint c 0) (circlePoint_zero_ne_one c).symm,
    isGenerator_chordOn _ (circlePoint_notMem_sourceBoundary c 1)
      (circlePoint_notMem_sourceBoundary c 0)⟩

theorem hasFramingChord_selfChord (c : P.circles) : (selfChord c).1.HasFramingChord :=
  ⟨false, unitArc c, continuous_unitArc c, isOrientedArc_unitArc c, by simp, by simp,
    fun h' _ _ _ => by cases h' <;> simp⟩

theorem hasFramingChord_selfChordRev (c : P.circles) : (selfChordRev c).1.HasFramingChord :=
  ⟨true, unitArc c, continuous_unitArc c, isOrientedArc_unitArc c, by simp, by simp,
    fun h' _ _ _ => by cases h' <;> simp⟩

/-- Framing independence: the isolated chord of one circle vanishes. -/
theorem classOf_selfChord (c : P.circles) : classOf (selfChord c) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure (.inl ⟨_, hasFramingChord_selfChord c, rfl⟩))

/-- The lollipop with its foot at the angle `0` of the circle `c`. -/
abbrev lollipopOn (c : P.circles) : UniTrivalentGraph P.Source where
  HalfEdge := Fin 4
  pair := ![1, 0, 3, 2]
  pair_pair := by decide
  pair_ne := by decide
  rot := ![1, 2, 0, 3]
  rot_rot_rot := by decide
  foot := ![none, none, none, some (circlePoint c 0)]
  rot_eq_of_foot := by
    intro h a
    fin_cases h <;> simp
  foot_injective := by
    intro h h' a
    fin_cases h <;> fin_cases h' <;> simp

theorem isGenerator_lollipopOn (c : P.circles) : IsGenerator P 1 (lollipopOn c) := by
  refine ⟨⟨?_, ?_⟩, show ((Finset.univ.filter fun h : Fin 4 => ![1, 2, 0, 3] h = h).card +
      (Finset.univ.filter fun h : Fin 4 => ![1, 2, 0, 3] h ≠ h).card / 3) / 2 = 1 by decide, ?_⟩
  · intro h
    fin_cases h <;> simp
  · have r01 : (1 : Fin 4) = ![1, 2, 0, 3] 0 := rfl
    have r12 : (2 : Fin 4) = ![1, 2, 0, 3] 1 := rfl
    have p23 : (3 : Fin 4) = ![1, 0, 3, 2] 2 := rfl
    intro h
    refine ⟨(3 : Fin 4), by simp, ?_⟩
    fin_cases h
    · exact ((Relation.ReflTransGen.single (.inr r01)).tail (.inr r12)).tail (.inl p23)
    · exact (Relation.ReflTransGen.single (.inr r12)).tail (.inl p23)
    · exact Relation.ReflTransGen.single (.inl p23)
    · exact .refl
  · intro h a ha
    fin_cases h <;> simp at ha
    subst ha
    exact circlePoint_notMem_sourceBoundary c 0

/-- The STU relation resolves the lollipop into two isolated chords, so it vanishes. -/
theorem classOf_lollipopOn (c : P.circles) : classOf ⟨_, isGenerator_lollipopOn c⟩ = 0 := by
  have hU : classOf (selfChord c) = 0 := classOf_selfChord c
  have hT : classOf (selfChordRev c) = 0 := (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure (.inl ⟨_, hasFramingChord_selfChordRev c, rfl⟩))
  have h0 : unitArc c 0 = circlePoint c 0 := rfl
  have hstu : IsSTU (lollipopOn c) (selfChordRev c).1 (selfChord c).1 := by
    refine ⟨(3 : Fin 4), unitArc c, continuous_unitArc c, isOrientedArc_unitArc c,
      by simp [h0], by simp, ?_, ?_, ?_⟩
    · intro h a ha _
      fin_cases h <;> simp_all
    · refine ⟨fun b => if b then (1 : Fin 4) else 0,
        fun x y h => by cases x <;> cases y <;> simp_all, fun h => by fin_cases h <;> simp, ?_⟩
      intro t
      cases t <;> refine ⟨rfl, ?_⟩ <;> simp
    · refine ⟨fun b => if b then (1 : Fin 4) else 0,
        fun x y h => by cases x <;> cases y <;> simp_all, fun h => by fin_cases h <;> simp, ?_⟩
      intro t
      cases t <;> refine ⟨rfl, ?_⟩ <;> simp
  have h : classOf ⟨_, isGenerator_lollipopOn c⟩ - classOf (selfChordRev c) +
      classOf (selfChord c) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
      (.inr ⟨⟨_, isGenerator_lollipopOn c⟩, selfChordRev c, selfChord c, hstu, rfl⟩))
  rwa [hT, hU, sub_zero, add_zero] at h

/-- A group generated by one element on which a homomorphism to `ℤ` is `1` is infinite cyclic. -/
theorem nonempty_addEquiv_of_generator {G : Type*} [AddCommGroup G] (φ : G →+ ℤ) {g : G}
    (hg : φ g = 1) (h : ∀ x, ∃ n : ℤ, n • g = x) : Nonempty (G ≃+ ℤ) := by
  refine ⟨AddEquiv.ofBijective φ ⟨fun x y hxy => ?_, fun n => ⟨n • g, by simp [hg]⟩⟩⟩
  obtain ⟨n, rfl⟩ := h x
  obtain ⟨m, rfl⟩ := h y
  simp only [map_zsmul, hg, smul_eq_mul, mul_one] at hxy
  rw [hxy]

/-- In degree `0` the only generator up to isotopy is the empty graph and there is no relation:
the group is infinite cyclic. -/
theorem nonempty_addEquiv_int : Nonempty (JacobiGroup P 0 ≃+ ℤ) := by
  have he : ∀ D : {D // IsGenerator P 0 D}, IsEmpty D.1.HalfEdge := fun D => by
    have h := two_mul_degree D.1
    rw [D.2.2.1, mul_zero, eq_comm, Finset.card_eq_zero, vertices, Finset.image_eq_empty,
      Finset.univ_eq_empty_iff] at h
    exact h
  let D₀ : {D // IsGenerator P 0 D} :=
    ⟨empty P.Source, isStrict_empty _, degree_empty _, fun h => h.elim⟩
  have hall : ∀ D, classOf D = classOf D₀ := fun D => by
    have := he D
    exact classOf_eq_of_isIsotopic ⟨Equiv.equivOfIsEmpty _ _, ContinuousMap.id _,
      ContinuousMap.HomotopicWith.refl _ ⟨⟨Homeomorph.refl _, rfl⟩, fun _ _ => rfl⟩,
      fun h => isEmptyElim h⟩
  obtain ⟨φ, hφ⟩ := exists_mixedCount (P := P) (k := 0)
  have hm : IsMixed D₀.1 := fun h => h.elim
  have hgen : ∀ x : JacobiGroup P 0, ∃ n : ℤ, n • classOf D₀ = x := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    induction y using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of c =>
      obtain ⟨D, rfl⟩ := Quot.exists_rep c
      exact ⟨1, by rw [one_zsmul, ← hall D]; rfl⟩
    | neg c ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨-n, by rw [neg_zsmul, hn]; rfl⟩
    | add y z ihy ihz =>
      obtain ⟨n, hn⟩ := ihy
      obtain ⟨m, hm⟩ := ihz
      exact ⟨n + m, by rw [add_zsmul, hn, hm]; rfl⟩
  exact nonempty_addEquiv_of_generator φ ((hφ D₀).trans (if_pos hm)) hgen

/-- Two circles in the 3-sphere, the pattern of a two-component unlink. -/
abbrev twoCircles : LinkPattern (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  circles := Bool
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The chord joining the two circles. -/
abbrev mixedChord : {D // IsGenerator twoCircles 1 D} :=
  ⟨chordOn (circlePoint false 0) (circlePoint true 0) (by simp),
    isGenerator_chordOn _ (circlePoint_notMem_sourceBoundary _ _)
      (circlePoint_notMem_sourceBoundary _ _)⟩

theorem isMixed_mixedChord : IsMixed mixedChord.1 := by
  have hc : connectedComponent (circlePoint (P := twoCircles) false 0) ≠
      connectedComponent (circlePoint (P := twoCircles) true 0) := by
    intro h
    let q : twoCircles.Source → Bool := Sum.elim Sigma.fst fun x => x.1.elim
    have hq : Continuous q :=
      continuous_sigma (fun _ => continuous_const) |>.sumElim (continuous_sigma fun x => x.elim)
    have h' : circlePoint (P := twoCircles) true 0 ∈ connectedComponent (circlePoint false 0) :=
      h ▸ mem_connectedComponent
    exact Bool.false_ne_true <|
      (isPreconnected_connectedComponent.image q hq.continuousOn).subsingleton
      ⟨_, mem_connectedComponent, rfl⟩ ⟨_, h', rfl⟩
  intro h
  refine ⟨rfl, fun a b ha hb => ?_⟩
  cases h <;> simp at ha hb <;> subst ha <;> subst hb
  exacts [hc, hc.symm]

/-- `A_1` of the two-component unlink in the 3-sphere contains an element of infinite order. -/
theorem mixedChord_infinite_order {n : ℤ} (hn : n • classOf mixedChord = 0) : n = 0 :=
  classOf_infinite_order isMixed_mixedChord hn

/-- The mixed chord and the isolated chord of one circle are different elements of `A_1`. -/
theorem classOf_mixedChord_ne_selfChord :
    classOf mixedChord ≠ classOf (selfChord (P := twoCircles) false) := by
  intro h
  rw [classOf_selfChord] at h
  exact one_ne_zero (mixedChord_infinite_order (by rw [one_zsmul, h]))

/-- Two chords on one circle whose ends alternate: `0 — 2` and `1 — 3`. -/
abbrev crossedChords : UniTrivalentGraph twoCircles.Source where
  HalfEdge := Fin 4
  pair := ![2, 3, 0, 1]
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot h := some (circlePoint false ((h : ℕ) : ℝ))
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    intro h h' a ha ha'
    rw [← ha', Option.some_inj] at ha
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at ha
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ha
    have := Real.pi_gt_three
    have := Real.pi_lt_four
    have hh : ((h : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Fin.is_le h
    have hh' : ((h' : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Fin.is_le h'
    have h0 : (0 : ℝ) ≤ ((h : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ ((h' : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith
    · exact Fin.ext (by simpa using hm)
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith

/-- A chord crossed by another chord is no framing chord: each of the two arcs between its ends
carries a foot of the other chord. -/
theorem not_hasFramingChord_crossedChords : ¬ crossedChords.HasFramingChord := by
  rintro ⟨h, f, hf, ⟨θ, hθc, hθ, ⟨hlt, c, hc⟩ | ⟨a, -⟩⟩, h0, h1, hiso⟩
  · rw [Option.some_inj, hc] at h0 h1
    simp only [Sum.inl.injEq, Sigma.mk.injEq] at h0 h1
    obtain ⟨rfl, h0⟩ := h0
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (eq_of_heq h0)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (eq_of_heq h1.2)
    have hπ := Real.pi_gt_three
    have hπ' := Real.pi_lt_four
    have h01 : θ 0 < θ 1 := hθ (by norm_num)
    have hdiff : ((n - m : ℤ) : ℝ) = n - m := by push_cast; ring
    have key : ∀ (j : Fin 4) (z : ℤ), j ≠ h → j ≠ crossedChords.pair h →
        θ 0 ≤ ((j : ℕ) : ℝ) + z * (2 * Real.pi) → ((j : ℕ) : ℝ) + z * (2 * Real.pi) ≤ θ 1 →
          False := by
      intro j z hj hj' h2 h3
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := I)) hθc.continuousOn ⟨h2, h3⟩
      refine (hiso j _ rfl ⟨t, ?_⟩).elim hj hj'
      rw [hc, ht, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have hs : n = m ∨ n = m + 1 ∨ n = m - 1 := by
      have hh : ((h : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Fin.is_le h
      have hh' : ((crossedChords.pair h : Fin 4) : ℕ) ≤ 3 := Fin.is_le _
      have hp : (((crossedChords.pair h : Fin 4) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hh'
      have h0' : (0 : ℝ) ≤ ((h : ℕ) : ℝ) := Nat.cast_nonneg _
      have hp' : (0 : ℝ) ≤ (((crossedChords.pair h : Fin 4) : ℕ) : ℝ) := Nat.cast_nonneg _
      by_contra hs
      rcases (show n - m ≤ -2 ∨ 2 ≤ n - m by omega) with hd | hd
      · have : ((n - m : ℤ) : ℝ) ≤ -2 := by exact_mod_cast hd
        nlinarith
      · have : (2 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast hd
        nlinarith
    have hs' : (n : ℝ) = m ∨ (n : ℝ) = m + 1 ∨ (n : ℝ) = m - 1 :=
      mod_cast hs
    fin_cases h <;> rcases hs' with hs' | hs' | hs' <;> rw [hs'] at hn <;>
      norm_num at hm hn <;>
      first
        | (exfalso; nlinarith)
        | exact key 1 (-m) (by decide) (by decide) (by push_cast; norm_num; linarith)
            (by push_cast; norm_num; linarith)
        | exact key 2 (-m) (by decide) (by decide) (by push_cast; norm_num; linarith)
            (by push_cast; norm_num; linarith)
        | exact key 3 (-m) (by decide) (by decide) (by push_cast; norm_num; linarith)
            (by push_cast; norm_num; linarith)
        | exact key 0 (1 - m) (by decide) (by decide) (by push_cast; norm_num; linarith)
            (by push_cast; norm_num; linarith)
  · exact a.elim

/-! ### Consequences of the STU relation -/

theorem jacobiClass_eq_classOf (D : {D // IsGenerator P k D}) : jacobiClass k D.1 = classOf D :=
  jacobiClass_of_isGenerator D.2

/-- **AS**, a consequence of STU: the graph with the other cyclic order at one trivalent vertex is
minus the graph. -/
theorem classOf_add_asMove (D : {D // IsGenerator P k D}) {w : D.1.HalfEdge} (hw : D.1.rot w ≠ w) :
    classOf D + classOf ⟨D.1.asMove w, D.2.asMove hw⟩ = 0 := by
  rw [← jacobiClass_eq_classOf, ← jacobiClass_eq_classOf, jacobiClass_asMove hw, add_neg_cancel]

/-- **IHX**, a consequence of STU: at an edge between two trivalent vertices the graph and the two
graphs in which three of the four neighbouring edges are moved cyclically have the sum `0`. -/
theorem exists_classOf_add_ihxMove (D : {D // IsGenerator P k D}) {u : D.1.HalfEdge}
    (h1 : D.1.rot u ≠ u) (h2 : D.1.rot (D.1.pair u) ≠ D.1.pair u) (h3 : D.1.pair u ≠ D.1.rot u)
    (h4 : D.1.pair u ≠ D.1.rot (D.1.rot u)) :
    ∃ (h : IsGenerator P k (D.1.ihxMove u)) (h' : IsGenerator P k ((D.1.ihxMove u).ihxMove u)),
      classOf D + classOf ⟨_, h⟩ + classOf ⟨_, h'⟩ = 0 := by
  have hu : D.1.IsInner u := ⟨h1, h2, h3, h4⟩
  refine ⟨hu.isGenerator_ihxMove D.2,
    hu.isInner_ihxMove.isGenerator_ihxMove (hu.isGenerator_ihxMove D.2), ?_⟩
  simp only [← jacobiClass_eq_classOf]
  exact jacobiClass_ihxMove hu

/-- The chord diagrams generate the group. -/
theorem closure_chordDiagrams : AddSubgroup.closure {x : JacobiGroup P k |
    ∃ D : {D // IsGenerator P k D}, (∀ h, D.1.rot h = h) ∧ classOf D = x} = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem _
  | of c =>
    obtain ⟨D, rfl⟩ := Quot.exists_rep c
    have h := D.2.jacobiClass_mem_closure
    rw [jacobiClass_eq_classOf] at h
    refine AddSubgroup.closure_mono ?_ h
    rintro _ ⟨C, hC, hC', rfl⟩
    exact ⟨⟨C, hC⟩, hC', (jacobiClass_eq_classOf ⟨C, hC⟩).symm⟩
  | neg c ih => exact neg_mem ih
  | add y z hy hz => exact add_mem hy hz

/-! ### Degree two -/

/-- Two chords with ends at the four points `p 0`, `p 1`, `p 2`, `p 3`: one chord joins `p 0` and
`p 2`, the other one joins `p 1` and `p 3`. -/
abbrev twoChords {α : Type*} (p : Fin 4 → α) (hp : Function.Injective p) : UniTrivalentGraph α where
  HalfEdge := Fin 4
  pair := ![2, 3, 0, 1]
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot h := some (p h)
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective h h' a ha ha' := hp (Option.some_injective _ (ha.trans ha'.symm))

/-- The tripod with its three feet at the points `p 0`, `p 1`, `p 2`. The half-edge `(i, false)` is
the end of the `i`-th edge at the trivalent vertex, `(i, true)` its end at the point `p i`. -/
abbrev tripodOn {α : Type*} (p : Fin 3 → α) (hp : Function.Injective p) : UniTrivalentGraph α where
  HalfEdge := Fin 3 × Bool
  pair := fun x => (x.1, !x.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun x => if x.2 then x else (x.1 + 1, x.2)
  rot_rot_rot := by decide
  foot := fun x => if x.2 then some (p x.1) else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a h
    cases b <;> simp_all
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases b <;> cases c <;> simp
    rintro rfl h
    exact hp h.symm

theorem isGenerator_twoChords {p : Fin 4 → P.Source} (hp : Function.Injective p)
    (h : ∀ i, p i ∉ P.sourceBoundary) : IsGenerator P 2 (twoChords p hp) :=
  ⟨⟨fun _ _ => by simp, fun h => ⟨h, by simp, .refl⟩⟩, by simp [degree],
    fun i x hx => Option.some_injective _ hx ▸ h i⟩

theorem isGenerator_tripodOn {p : Fin 3 → P.Source} (hp : Function.Injective p)
    (h : ∀ i, p i ∉ P.sourceBoundary) : IsGenerator P 2 (tripodOn p hp) := by
  refine ⟨⟨?_, ?_⟩, degree_tripod, ?_⟩
  · rintro ⟨i, b⟩ hr
    cases b
    · exact absurd (congrArg Prod.fst hr) ((by decide : ∀ i : Fin 3, i + 1 ≠ i) i)
    · simp
  · rintro ⟨i, b⟩
    refine ⟨(i, true), by simp, ?_⟩
    cases b
    · exact .single (.inl rfl)
    · exact .refl
  · rintro ⟨i, b⟩ a ha
    cases b <;> simp at ha
    exact ha ▸ h i

/-- The STU relation for a tripod whose first foot is moved along an arc `f` that misses the other
two feet: the branch to `p 1` ends at `f 1` in the first diagram and at `f 0` in the second one. -/
theorem isSTU_tripodOn {p : Fin 3 → P.Source} (hp : Function.Injective p) {f : I → P.Source}
    (hf : Continuous f) (hfa : LinkPattern.Link.IsOrientedArc f) (h0 : p 0 = f 0)
    (h1 : p 1 ∉ range f) (h2 : p 2 ∉ range f) {q r : Fin 4 → P.Source} (hq : Function.Injective q)
    (hr : Function.Injective r) (hq' : q = ![f 0, f 1, p 2, p 1])
    (hr' : r = ![f 0, f 1, p 1, p 2]) :
    IsSTU (tripodOn p hp) (twoChords q hq) (twoChords r hr) := by
  subst hq' hr'
  refine ⟨((0 : Fin 3), true), f, hf, hfa, by simp [h0],
    (by decide : ((0 + 1 : Fin 3), false) ≠ (0, false)), ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ a ha hr
    cases b <;> simp at ha
    subst ha
    fin_cases i
    · rfl
    · exact absurd hr h1
    · exact absurd hr h2
  · let e : Fin 4 → Fin 3 × Bool := ![(2, false), (1, false), (2, true), (1, true)]
    refine ⟨e, (by decide : Function.Injective e),
      (by decide : ∀ h, (∃ t, e t = h) ↔ h ≠ (0, true) ∧ h ≠ (0, false)), fun t => ?_⟩
    fin_cases t <;> refine ⟨rfl, ?_⟩ <;> simp [e]
  · let e : Fin 4 → Fin 3 × Bool := ![(1, false), (2, false), (1, true), (2, true)]
    refine ⟨e, (by decide : Function.Injective e),
      (by decide : ∀ h, (∃ t, e t = h) ↔ h ≠ (0, true) ∧ h ≠ (0, false)), fun t => ?_⟩
    fin_cases t <;> refine ⟨rfl, ?_⟩ <;> simp [e]

/-- The arc of the circle `c` from the angle `a` to the angle `b`. -/
abbrev arc (c : P.circles) (a b : ℝ) (t : I) : P.Source := circlePoint c (a + t * (b - a))

theorem continuous_arc (c : P.circles) (a b : ℝ) : Continuous (arc c a b) :=
  continuous_inl.comp (continuous_sigmaMk.comp (Circle.exp.continuous.comp (by fun_prop)))

theorem isOrientedArc_arc (c : P.circles) {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) :
    LinkPattern.Link.IsOrientedArc (P := P) (arc c a b) :=
  ⟨fun t => a + t * (b - a), by fun_prop,
    fun _ _ h => by simpa using mul_lt_mul_of_pos_right (Subtype.coe_lt_coe.2 h) (sub_pos.2 hab),
    .inl ⟨by simpa using hb, c, fun _ => rfl⟩⟩

theorem circlePoint_injOn (c : P.circles) (a : ℝ) :
    InjOn (circlePoint c) (Ico a (a + 2 * Real.pi)) :=
  fun x hx y hy h => Circle.exp_injOn_Ico (by simp) hx hy (by simpa using h)

theorem circlePoint_notMem_arc {c : P.circles} {a b x : ℝ} (hab : a < b) (hx : b < x)
    (hx' : x < a + 2 * Real.pi) : circlePoint c x ∉ range (arc c a b) := by
  rintro ⟨t, ht⟩
  have h1 : t * (b - a) ≤ b - a := mul_le_of_le_one_left (sub_pos.2 hab).le t.2.2
  have h2 : 0 ≤ t * (b - a) := mul_nonneg t.2.1 (sub_pos.2 hab).le
  linarith [circlePoint_injOn c a ⟨by linarith, by linarith⟩ ⟨by linarith, hx'⟩ ht]

theorem circlePoint_add_two_pi (c : P.circles) (x : ℝ) :
    circlePoint c (x + 2 * Real.pi) = circlePoint c x := by
  rw [circlePoint, Circle.exp_add_two_pi]

/-- Four angles in their cyclic order. -/
structure IsCyclic (x : Fin 4 → ℝ) : Prop where
  zero_lt : x 0 < x 1
  one_lt : x 1 < x 2
  two_lt : x 2 < x 3
  three_lt : x 3 < x 0 + 2 * Real.pi

theorem IsCyclic.injective {x : Fin 4 → ℝ} (hx : IsCyclic x) (c : P.circles) :
    Function.Injective fun i => circlePoint c (x i) := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hmem (i : Fin 4) : x i ∈ Ico (x 0) (x 0 + 2 * Real.pi) := by
    fin_cases i <;> constructor <;> simp <;> linarith
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> assumption
  exact fun i j h => hx.injective (circlePoint_injOn c (x 0) (hmem i) (hmem j) h)

theorem IsCyclic.injective_three {x : Fin 4 → ℝ} (hx : IsCyclic x) (c : P.circles) :
    Function.Injective fun i : Fin 3 => circlePoint c (x (![0, 2, 3] i)) :=
  (hx.injective c).comp (by decide : Function.Injective (![0, 2, 3] : Fin 3 → Fin 4))

/-- Two crossing chords on the circle `c`: the angles of their ends alternate. -/
abbrev crossedAt (c : P.circles) {x : Fin 4 → ℝ} (hx : IsCyclic x) : {D // IsGenerator P 2 D} :=
  ⟨twoChords _ (hx.injective c),
    isGenerator_twoChords _ fun _ => circlePoint_notMem_sourceBoundary c _⟩

/-- A tripod on the circle `c`, with the cyclic order of its feet. -/
abbrev tripodAt (c : P.circles) {x : Fin 4 → ℝ} (hx : IsCyclic x) : {D // IsGenerator P 2 D} :=
  ⟨tripodOn _ (hx.injective_three c),
    isGenerator_tripodOn _ fun _ => circlePoint_notMem_sourceBoundary c _⟩

/-- The STU relation writes a tripod on a circle as a diagram with an isolated chord minus two
crossing chords. So it is minus the class of two crossing chords. -/
theorem classOf_tripodAt (c : P.circles) {x : Fin 4 → ℝ} (hx : IsCyclic x) :
    classOf (tripodAt c hx) = -classOf (crossedAt c hx) := by
  obtain ⟨h0, h1, h2, h3⟩ := id hx
  have hT' : Function.Injective fun i => circlePoint c (x (![0, 1, 3, 2] i)) :=
    (hx.injective c).comp (by decide : Function.Injective (![0, 1, 3, 2] : Fin 4 → Fin 4))
  let T : {D // IsGenerator P 2 D} := ⟨twoChords _ hT',
    isGenerator_twoChords _ fun _ => circlePoint_notMem_sourceBoundary c _⟩
  have hT : T.1.HasFramingChord := by
    refine ⟨(1 : Fin 4), arc c (x 1) (x 2), continuous_arc c _ _,
      isOrientedArc_arc c h1 (by linarith), by simp [T], by simp [T], ?_⟩
    intro i a ha hr
    rw [← Option.some_injective _ ha] at hr
    fin_cases i
    · refine absurd hr ?_
      simpa [T, circlePoint_add_two_pi] using circlePoint_notMem_arc (c := c) h1
        (x := x 0 + 2 * Real.pi) (by linarith) (by linarith)
    · exact .inl rfl
    · exact absurd hr (circlePoint_notMem_arc h1 h2 (h3.trans (by linarith)))
    · exact .inr rfl
  have hS : IsSTU (tripodAt c hx).1 T.1 (crossedAt c hx).1 := by
    refine isSTU_tripodOn (hx.injective_three c)
      (continuous_arc c (x 0) (x 1)) (isOrientedArc_arc c h0 (by linarith)) (by simp)
      (circlePoint_notMem_arc h0 h1 (h2.trans h3)) (circlePoint_notMem_arc h0 (h1.trans h2) h3)
      hT' (hx.injective c) ?_ ?_
    · funext i
      fin_cases i <;> simp
    · funext i
      fin_cases i <;> simp
  have h1 : classOf T = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.inl ⟨T, hT, rfl⟩))
  have h2 : classOf (tripodAt c hx) - classOf T + classOf (crossedAt c hx) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.inr ⟨_, _, _, hS, rfl⟩))
  rw [h1, sub_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2

section Position

/-! The class of two crossing chords does not depend on the place of their ends. -/

variable {c : P.circles} {x y : Fin 4 → ℝ}

theorem IsCyclic.rotate (hx : IsCyclic x) : IsCyclic ![x 1, x 2, x 3, x 0 + 2 * Real.pi] :=
  ⟨hx.one_lt, hx.two_lt, hx.three_lt, by simpa using hx.zero_lt⟩

/-- Naming the ends of the chords from another one on does not change the diagram. -/
theorem classOf_crossedAt_rotate (hx : IsCyclic x) :
    classOf (crossedAt c hx.rotate) = classOf (crossedAt c hx) := by
  rw [← jacobiClass_eq_classOf, ← jacobiClass_eq_classOf]
  refine jacobiClass_eq_of_equiv (Equiv.addRight (1 : Fin 4)) fun i => ⟨?_, rfl, ?_⟩
  · exact (by decide : ∀ i : Fin 4, (![2, 3, 0, 1] (i + 1) : Fin 4) = ![2, 3, 0, 1] i + 1) i
  · fin_cases i <;> simp [circlePoint_add_two_pi]

/-- One end of a chord can move between its two neighbours. -/
theorem classOf_crossedAt_eq_one (hx : IsCyclic x) (hy : IsCyclic y) (h : ∀ i ≠ 1, x i = y i) :
    classOf (crossedAt c hx) = classOf (crossedAt c hy) := by
  have key {p q : Fin 3 → P.Source} (hp : Function.Injective p) (hq : Function.Injective q)
      (hpq : p = q) : tripodOn p hp = tripodOn q hq := by
    subst hpq
    rfl
  rw [← neg_inj, ← classOf_tripodAt, ← classOf_tripodAt]
  refine congrArg classOf (Subtype.ext (key (hx.injective_three c) (hy.injective_three c)
    (funext fun i => ?_)))
  fin_cases i <;> simp [h]

theorem classOf_crossedAt_eq_two (hx : IsCyclic x) (hy : IsCyclic y) (h : ∀ i ≠ 2, x i = y i) :
    classOf (crossedAt c hx) = classOf (crossedAt c hy) := by
  rw [← classOf_crossedAt_rotate hx, ← classOf_crossedAt_rotate hy]
  refine classOf_crossedAt_eq_one _ _ fun i hi => ?_
  fin_cases i <;> simp_all

theorem classOf_crossedAt_eq_three (hx : IsCyclic x) (hy : IsCyclic y) (h : ∀ i ≠ 3, x i = y i) :
    classOf (crossedAt c hx) = classOf (crossedAt c hy) := by
  rw [← classOf_crossedAt_rotate hx, ← classOf_crossedAt_rotate hy]
  refine classOf_crossedAt_eq_two _ _ fun i hi => ?_
  fin_cases i <;> simp_all

theorem classOf_crossedAt_eq_zero (hx : IsCyclic x) (hy : IsCyclic y) (h : ∀ i ≠ 0, x i = y i) :
    classOf (crossedAt c hx) = classOf (crossedAt c hy) := by
  rw [← classOf_crossedAt_rotate hx, ← classOf_crossedAt_rotate hy]
  refine classOf_crossedAt_eq_three _ _ fun i hi => ?_
  fin_cases i <;> simp_all

/-- The ends can move forwards, as long as none of them goes around the circle. -/
theorem classOf_crossedAt_eq_of_le (hx : IsCyclic x) (hy : IsCyclic y) (h : ∀ i, x i ≤ y i)
    (h' : y 3 < x 0 + 2 * Real.pi) : classOf (crossedAt c hx) = classOf (crossedAt c hy) := by
  obtain ⟨h0, h1, h2, h3⟩ := id hx
  obtain ⟨k0, k1, k2, k3⟩ := id hy
  have u1 : IsCyclic ![x 0, x 1, x 2, y 3] := ⟨h0, h1, h2.trans_le (h 3), h'⟩
  have u2 : IsCyclic ![x 0, x 1, y 2, y 3] := ⟨h0, h1.trans_le (h 2), k2, h'⟩
  have u3 : IsCyclic ![x 0, y 1, y 2, y 3] := ⟨h0.trans_le (h 1), k1, k2, h'⟩
  refine (classOf_crossedAt_eq_three hx u1 fun i hi => ?_).trans
    ((classOf_crossedAt_eq_two u1 u2 fun i hi => ?_).trans
      ((classOf_crossedAt_eq_one u2 u3 fun i hi => ?_).trans
        (classOf_crossedAt_eq_zero u3 hy fun i hi => ?_))) <;>
  fin_cases i <;> simp_all

theorem IsCyclic.add (hx : IsCyclic x) (t : ℝ) : IsCyclic fun i => x i + t := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  constructor <;> linarith

theorem classOf_crossedAt_add (hx : IsCyclic x) (t : ℝ) :
    classOf (crossedAt c (hx.add t)) = classOf (crossedAt c hx) := by
  have key {x y : Fin 4 → ℝ} (hx : IsCyclic x) (hy : IsCyclic y) (h : x = y) :
      classOf (crossedAt c hx) = classOf (crossedAt c hy) := by
    subst h
    rfl
  have pos {x : Fin 4 → ℝ} (hx : IsCyclic x) {t : ℝ} (ht : 0 ≤ t) :
      classOf (crossedAt c (hx.add t)) = classOf (crossedAt c hx) := by
    have hg : 0 < x 0 + 2 * Real.pi - x 3 := by linarith [hx.three_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt (t / (x 0 + 2 * Real.pi - x 3))
    have hn0 : (0 : ℝ) < n := (div_nonneg ht hg.le).trans_lt hn
    have hs : t / n < x 0 + 2 * Real.pi - x 3 := (div_lt_comm₀ hg hn0).1 hn
    have hs0 : 0 ≤ t / n := div_nonneg ht hn0.le
    have step (m : ℕ) :
        classOf (crossedAt c (hx.add (m * (t / n)))) = classOf (crossedAt c hx) := by
      induction m with
      | zero => exact key _ _ (by simp)
      | succ m ih =>
        rw [← ih]
        exact (classOf_crossedAt_eq_of_le _ _ (fun i => by push_cast; linarith)
          (by push_cast; linarith)).symm
    rw [← step n]
    exact key _ _ (by rw [mul_div_cancel₀ _ hn0.ne'])
  rcases le_total 0 t with ht | ht
  · exact pos hx ht
  · rw [← pos (hx.add t) (neg_nonneg.2 ht)]
    exact key _ _ (by simp)

/-- Any two pairs of crossing chords on a circle have the same class. -/
theorem classOf_crossedAt_eq (hx : IsCyclic x) (hy : IsCyclic y) :
    classOf (crossedAt c hx) = classOf (crossedAt c hy) := by
  rw [← classOf_crossedAt_add hx (y 0 - x 0)]
  have hx' := hx.add (y 0 - x 0)
  obtain ⟨h0, h1, h2, h3⟩ := id hx'
  obtain ⟨k0, k1, k2, k3⟩ := id hy
  have hz : IsCyclic fun i => max (x i + (y 0 - x 0)) (y i) := by
    refine ⟨max_lt_max h0 k0, max_lt_max h1 k1, max_lt_max h2 k2, ?_⟩
    simp only [add_sub_cancel, max_self] at h3 ⊢
    exact max_lt h3 k3
  refine (classOf_crossedAt_eq_of_le hx' hz (fun i => le_max_left _ _) ?_).trans
    (classOf_crossedAt_eq_of_le hy hz (fun i => le_max_right _ _) ?_).symm
  · simpa using hz.three_lt
  · simpa using hz.three_lt

end Position

/-- On a single circle a diagram of two chords has the class `0` or that of two crossing chords. -/
theorem classOf_eq_zero_or {c : P.circles} (hP : ∀ a : P.Source, ∃ θ, circlePoint c θ = a)
    {x : Fin 4 → ℝ} (hx : IsCyclic x) (D : {D // IsGenerator P 2 D}) (hD : ∀ h, D.1.rot h = h) :
    classOf D = 0 ∨ classOf D = classOf (crossedAt c hx) := by
  have hfoot (h : D.1.HalfEdge) :
      ∃ θ ∈ Ico 0 (2 * Real.pi), D.1.foot h = some (circlePoint c θ) := by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (D.2.1.1 h (hD h))
    obtain ⟨φ, rfl⟩ := hP a
    obtain ⟨θ, hθ, hθ'⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos φ
    exact ⟨θ, hθ, by rw [ha, circlePoint, hθ']⟩
  choose θ hθ hf using hfoot
  have hinj : Function.Injective θ := fun h h' e => D.1.foot_injective _ _ _ (hf h) (e ▸ hf h')
  have hcard : Fintype.card D.1.HalfEdge = 4 := by
    have h1 := D.2.2.1
    have h2 := even_card_halfEdge D.1
    rw [degree, Finset.filter_true_of_mem fun h _ => hD h,
      Finset.filter_false_of_mem fun h _ => by simp [hD], Finset.card_univ, Finset.card_empty] at h1
    rw [Nat.even_iff] at h2
    omega
  let _ : LinearOrder D.1.HalfEdge := .lift' θ hinj
  let e : Fin 4 ≃o D.1.HalfEdge := Fintype.orderIsoFinOfCardEq _ hcard
  have hmono {i j : Fin 4} (hij : i < j) : θ (e i) < θ (e j) := e.strictMono hij
  have hy : IsCyclic fun i => θ (e i) := ⟨hmono (by decide), hmono (by decide), hmono (by decide),
    by linarith [(hθ (e 0)).1, (hθ (e 3)).2]⟩
  obtain ⟨h0, h1, h2, h3⟩ := id hy
  have isolated {i j : Fin 4} (hij : θ (e i) < θ (e j)) (hp : e.symm (D.1.pair (e i)) = j)
      (hfree : ∀ k, k ≠ i → k ≠ j → circlePoint c (θ (e k)) ∉ range (arc c (θ (e i)) (θ (e j)))) :
      classOf D = 0 := by
    have hp' : D.1.pair (e i) = e j := by rw [← hp, e.apply_symm_apply]
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.inl ⟨D, ⟨e i, _,
      continuous_arc c _ _, isOrientedArc_arc c hij (by linarith [(hθ (e i)).1, (hθ (e j)).2]),
      by simp [hf], by simp [hp', hf], fun h a ha hr => ?_⟩, rfl⟩))
    obtain ⟨k, rfl⟩ := e.surjective h
    rw [hf, Option.some_inj] at ha
    by_contra hk
    rw [not_or, hp'] at hk
    exact hfree k (fun h => hk.1 (congrArg e h)) (fun h => hk.2 (congrArg e h)) (ha ▸ hr)
  have hinv : Function.Involutive fun i => e.symm (D.1.pair (e i)) :=
    fun i => by simp [D.1.pair_pair]
  rcases (by decide : ∀ s : Equiv.Perm (Fin 4), (∀ i, s (s i) = i) → (∀ i, s i ≠ i) →
      s 0 = 1 ∨ (∀ i, s i = ![2, 3, 0, 1] i) ∨ s 1 = 2) hinv.toPerm hinv
      (fun i h => D.1.pair_ne (e i) (e.symm_apply_eq.1 h)) with hs | hs | hs
  · refine .inl (isolated (i := 0) (j := 1) h0 hs fun k hk hk' => ?_)
    fin_cases k
    · exact absurd rfl hk
    · exact absurd rfl hk'
    · exact circlePoint_notMem_arc h0 h1 (h2.trans h3)
    · exact circlePoint_notMem_arc h0 (h1.trans h2) h3
  · right
    rw [← classOf_crossedAt_eq hy hx, ← jacobiClass_eq_classOf, ← jacobiClass_eq_classOf]
    exact (jacobiClass_eq_of_equiv e.toEquiv fun i => ⟨e.symm_apply_eq.1 (hs i), hD _, hf _⟩).symm
  · refine .inl (isolated (i := 1) (j := 2) h1 hs fun k hk hk' => ?_)
    fin_cases k
    · rw [← circlePoint_add_two_pi]
      exact circlePoint_notMem_arc h1 (h2.trans h3) (by simpa using h0)
    · exact absurd rfl hk
    · exact absurd rfl hk'
    · exact circlePoint_notMem_arc h1 h2 (h3.trans (by simpa using h0))

/-- The four angles `0`, `1`, `2` and `3`. -/
theorem isCyclic_natCast : IsCyclic fun i => ((i : ℕ) : ℝ) :=
  ⟨by simp, by norm_num, by norm_num, by norm_num; linarith [Real.pi_gt_three]⟩

/-- Two crossing chords on the circle `c` with their ends at the angles `0`, `1`, `2` and `3`. -/
abbrev crossedPair (c : P.circles) : {D // IsGenerator P 2 D} := crossedAt c isCyclic_natCast

theorem natCast_mem_Ico (i : Fin 4) : ((i : ℕ) : ℝ) ∈ Ico 0 (2 * Real.pi) := by
  have : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Fin.is_le i
  exact ⟨Nat.cast_nonneg _, by linarith [Real.pi_gt_three]⟩

/-- The surface of two crossing chords has one boundary component, so their Conway weight is `1`. -/
theorem conwayWeight_crossedPair (c : P.circles) :
    (crossedPair c).1.conwayWeight LinkPattern.angle = 1 := by
  have hd (i j : Fin 4) : Circle.angleDiff (Circle.exp (i : ℕ)) (Circle.exp (j : ℕ)) =
      if (i : ℕ) ≤ j then ((j : ℕ) : ℝ) - (i : ℕ) else (j : ℕ) + 2 * Real.pi - (i : ℕ) := by
    have hi := natCast_mem_Ico i
    have hj := natCast_mem_Ico j
    split_ifs with h
    · exact Circle.angleDiff_exp (by exact_mod_cast h) (by linarith [hi.1, hj.2])
    · exact Circle.angleDiff_exp_of_lt (by exact_mod_cast not_le.1 h) (by linarith [hi.2, hj.1])
  have hn (i : Fin 4) : (crossedPair c).1.IsNext LinkPattern.angle i (![1, 2, 3, 0] i : Fin 4) := by
    refine ⟨_, _, rfl, rfl, rfl, fun k a hk _ => ?_⟩
    rw [← Option.some_injective _ hk]
    refine (hd k i).trans_le (le_of_le_of_eq ?_ (hd _ i).symm)
    have hπ := Real.pi_gt_three
    fin_cases i <;> fin_cases k <;> norm_num <;> linarith
  have hs (i j : Fin 4) (h : (![1, 2, 3, 0] (![2, 3, 0, 1] i : Fin 4) : Fin 4) = j) :
      Relation.EqvGen ((crossedPair c).1.Step LinkPattern.angle fun _ => true) i j :=
    .rel _ _ (.inl (h ▸ hn _))
  refine conwayWeight_eq_one (fun _ => rfl) fun i j => ?_
  have h0 (i : Fin 4) :
      Relation.EqvGen ((crossedPair c).1.Step LinkPattern.angle fun _ => true) i (0 : Fin 4) := by
    have h1 := hs 1 0 (by decide)
    have h2 := (hs 2 1 (by decide)).trans _ _ _ h1
    fin_cases i
    exacts [.refl _, h1, h2, (hs 3 2 (by decide)).trans _ _ _ h2]
  exact (h0 i).trans _ _ _ (h0 j).symm

/-- The Conway weight is a homomorphism on `A_2` that is `1` on two crossing chords. -/
theorem exists_hom_crossedPair (c : P.circles) :
    ∃ φ : JacobiGroup P 2 →+ ℤ, φ (classOf (crossedPair c)) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_conwayHom (P := P) (k := 2)
  exact ⟨φ, by rw [← jacobiClass_eq_classOf, hφ _ (crossedPair c).2, conwayWeight_crossedPair]⟩

/-- Two crossing chords on a circle have infinite order in `A_2`. -/
theorem crossedPair_infinite_order (c : P.circles) {n : ℤ} (hn : n • classOf (crossedPair c) = 0) :
    n = 0 := by
  obtain ⟨φ, hφ⟩ := exists_hom_crossedPair c
  simpa [map_zsmul, hφ] using congrArg φ hn

/-- For a knot the group in degree `2` is infinite cyclic, generated by two crossing chords. -/
theorem nonempty_addEquiv_int_two [Unique P.circles] [IsEmpty P.arcs] :
    Nonempty (JacobiGroup P 2 ≃+ ℤ) := by
  obtain ⟨φ, hφ⟩ := exists_hom_crossedPair (P := P) default
  refine nonempty_addEquiv_of_generator φ hφ fun x => ?_
  have hP (a : P.Source) : ∃ θ, circlePoint default θ = a := by
    rcases a with ⟨c, z⟩ | ⟨a, -⟩
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ, by rw [Subsingleton.elim c default]⟩
    · exact isEmptyElim a
  rw [← AddSubgroup.mem_zmultiples_iff]
  refine (closure_chordDiagrams.ge.trans ((AddSubgroup.closure_le _).2 ?_)) (AddSubgroup.mem_top x)
  rintro _ ⟨D, hD, rfl⟩
  rcases classOf_eq_zero_or hP isCyclic_natCast D hD with h | h
  · exact h ▸ zero_mem _
  · exact h ▸ AddSubgroup.mem_zmultiples _

end Group

end Sanity

end UniTrivalentGraph

/-!
## The homomorphism from graph claspers to Jacobi diagrams
-/

namespace GraphToJacobiSanity

open Set UniTrivalentGraph Clasper
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 1 M] {P : LinkPattern 𝓜 M}

/-- A class whose representative is not connected goes to `0`. -/
theorem graphToJacobi_of_not_isConnected (o : Manifold.Orientation 𝓜 M) (γ : P.Link) (k : ℕ)
    (c : Quot fun G G' : GraphClasper.simpleStrictOfDegree o (range γ.toFun) k =>
      G.1.toBoxedClasper.IsDeformationRel false G'.1.toBoxedClasper)
    (hc : ¬ IsConnected (Quot.out c).1.carrier) :
    graphToJacobi o γ k (FreeAbelianGroup.of c) = 0 := by
  exact (FreeAbelianGroup.lift_apply_of _ _).trans (dif_neg fun h => hc h.1)

/-- A class whose connected representative reads as a graph goes to a signed multiple of the
class of such a graph. -/
theorem exists_graphToJacobi_eq (o : Manifold.Orientation 𝓜 M) (γ : P.Link) (k : ℕ)
    (c : Quot fun G G' : GraphClasper.simpleStrictOfDegree o (range γ.toFun) k =>
      G.1.toBoxedClasper.IsDeformationRel false G'.1.toBoxedClasper)
    (hc : IsConnected (Quot.out c).1.carrier)
    (hD : ∃ (D : {D // UniTrivalentGraph.IsGenerator P k D}) (ε : ℤ),
      (Quot.out c).1.IsSignedGraphOf D.1 ε) :
    ∃ (D : {D // UniTrivalentGraph.IsGenerator P k D}) (ε : ℤ),
      (Quot.out c).1.IsSignedGraphOf D.1 ε ∧ graphToJacobi o γ k (FreeAbelianGroup.of c) =
        ε • QuotientAddGroup.mk (.of (Quot.mk _ D)) := by
  refine ⟨hD.choose, hD.choose_spec.choose, hD.choose_spec.choose_spec, ?_⟩
  exact (FreeAbelianGroup.lift_apply_of _ _).trans (dif_pos ⟨hc, hD⟩)

end GraphToJacobiSanity
