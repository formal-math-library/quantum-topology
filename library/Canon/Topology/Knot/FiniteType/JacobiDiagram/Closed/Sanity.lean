import Canon.Topology.Knot.FiniteType.JacobiDiagram.Closed
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Symmetrization
import Canon.Lemmas.JacobiDiagram.CircleTripod
import Canon.Lemmas.JacobiDiagram.ClosedCount
import Canon.Lemmas.JacobiDiagram.IHXDistinct
import Canon.Lemmas.JacobiDiagram.IHXTriple
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace JacobiDiagram.ClosedSanity

open JacobiDiagram (HalfEdge)

variable {X : TangleSkeleton} {Y : Type*}

/-! ### Legs (external vertices) and internal vertices -/

/-- A half-edge is a leg exactly when it is an end of the diagram that is not at a trivalent
vertex. -/
theorem mem_legs (D : JacobiDiagram X Y) (e : HalfEdge X Y) :
    e ∈ D.legs ↔ e ∈ D.ends ∧ e.isInner = false := by
  simp [legs]

/-- The source's notion: the legs of a closed diagram are its vertices on the Wilson loop. -/
theorem mem_legs_closed (D : JacobiDiagram WilsonLoop Empty) (e : HalfEdge WilsonLoop Empty) :
    e ∈ D.legs ↔ e ∈ D.ends ∧ ∃ t, e = .foot WilsonLoop.circle t := by
  rw [mem_legs]
  refine and_congr_right fun _ => ?_
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · simp [HalfEdge.isInner]
  · exact y.elim
  · obtain rfl := WilsonLoop.eq_circle j
    simp [HalfEdge.isInner]

/-- A trivalent vertex is internal as soon as one of its three half-edges belongs to the
diagram. -/
theorem mem_internalVertices (D : JacobiDiagram X Y) (v : ℕ) (k : Fin 3) :
    v ∈ D.internalVertices ↔ HalfEdge.inner v k ∈ D.ends :=
  ⟨D.inner_mem v 0 k, D.inner_mem v k 0⟩

/-- Every vertex is external or internal: an end of the diagram is a leg or one of the three
half-edges at an internal vertex. -/
theorem mem_ends_iff (D : JacobiDiagram X Y) (e : HalfEdge X Y) :
    e ∈ D.ends ↔ e ∈ D.legs ∨ ∃ v ∈ D.internalVertices, ∃ k, e = .inner v k := by
  constructor
  · intro he
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · exact .inr ⟨v, (mem_internalVertices D v k).2 he, k, rfl⟩
    · exact .inl ((mem_legs D _).2 ⟨he, rfl⟩)
    · exact .inl ((mem_legs D _).2 ⟨he, rfl⟩)
  · rintro (h | ⟨v, hv, k, rfl⟩)
    · exact ((mem_legs D e).1 h).1
    · exact (mem_internalVertices D v k).1 hv

/-- No vertex is both external and internal: a leg is not a half-edge at a trivalent vertex. -/
theorem inner_notMem_legs (D : JacobiDiagram X Y) (v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∉ D.legs := fun h => by
  simpa [HalfEdge.isInner] using ((mem_legs D _).1 h).2

/-- The index of the trivalent vertex of a half-edge. -/
def vertexOf : HalfEdge X Y → ℕ
  | .inner v _ => v
  | _ => 0

/-- The internal vertices form a finite set. -/
theorem internalVertices_eq [DecidableEq Y] (D : JacobiDiagram X Y) :
    D.internalVertices = ↑((D.ends.filter (·.isInner)).image vertexOf) := by
  ext v
  simp only [internalVertices, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter,
    Set.mem_image]
  constructor
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨e, ⟨he, hi⟩, rfl⟩
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · exact D.inner_mem v k 0 he
    · simp [HalfEdge.isInner] at hi
    · simp [HalfEdge.isInner] at hi

/-- Counting half-edges: one for each leg and three for each internal vertex. -/
theorem card_ends [DecidableEq Y] (D : JacobiDiagram X Y) :
    D.ends.card = D.legs.card + 3 * D.internalVertices.ncard := by
  have h1 : (D.ends.filter (·.isInner)).card + D.legs.card = D.ends.card := by
    rw [legs, ← Finset.card_filter_add_card_filter_not (s := D.ends) (p := fun e => e.isInner)]
    congr 2
    ext e
    simp
  have hinj : Function.Injective fun p : ℕ × Fin 3 => (HalfEdge.inner p.1 p.2 : HalfEdge X Y) :=
    fun p q h => Prod.ext (HalfEdge.inner.inj h).1 (HalfEdge.inner.inj h).2
  have h2 : D.ends.filter (·.isInner) =
      (((D.ends.filter (·.isInner)).image vertexOf) ×ˢ (Finset.univ : Finset (Fin 3))).map
        ⟨_, hinj⟩ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, and_true, Function.Embedding.coeFn_mk, Prod.exists]
    constructor
    · rintro ⟨he, hi⟩
      rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · exact ⟨v, k, ⟨_, ⟨he, rfl⟩, rfl⟩, rfl⟩
      · simp [HalfEdge.isInner] at hi
      · simp [HalfEdge.isInner] at hi
    · rintro ⟨v, k, ⟨e', ⟨he', hi'⟩, rfl⟩, rfl⟩
      rcases e' with ⟨v, k'⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · exact ⟨D.inner_mem v k' k he', rfl⟩
      · simp [HalfEdge.isInner] at hi'
      · simp [HalfEdge.isInner] at hi'
  rw [internalVertices_eq, Set.ncard_coe_finset, ← h1, h2, Finset.card_map,
    Finset.card_product, Finset.card_univ, Fintype.card_fin, ← h2]
  ring

/-- The degree of a diagram is half the number of its vertices, external and internal. -/
theorem degree_eq [DecidableEq Y] (D : JacobiDiagram X Y) :
    D.degree = (D.internalVertices.ncard + D.legs.card) / 2 := by
  have h1 : (D.ends.filter (·.isInner)).card + D.legs.card = D.ends.card := by
    rw [legs, ← Finset.card_filter_add_card_filter_not (s := D.ends) (p := fun e => e.isInner)]
    congr 2
    ext e
    simp
  have h2 := card_ends D
  have h3 : (D.ends.filter (·.isInner)).card = 3 * D.internalVertices.ncard := by omega
  rw [degree, h3, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  rfl

/-- The number of legs is the number of external vertices used for the filtration of the space
of diagrams. -/
theorem card_legs_eq_externalCount (D : JacobiDiagram X Y) : D.legs.card = D.externalCount :=
  rfl

/-- Example: the tripod on the circle has the three legs on the Wilson loop. -/
theorem circleTripod_legs :
    circleTripod.legs = {.foot WilsonLoop.circle 0, .foot WilsonLoop.circle 1,
      .foot WilsonLoop.circle 2} := by
  decide

/-- Example: the tripod on the circle has one internal vertex, the vertex `0`. -/
theorem circleTripod_internalVertices : circleTripod.internalVertices = {0} := by
  ext v
  rcases v with _ | v <;> simp [internalVertices, circleTripod]

/-- The tripod on the circle has degree `2`: four vertices, three of them external. -/
theorem circleTripod_degree : circleTripod.degree = 2 := by
  decide

/-- A chord diagram closed up on the Wilson loop has `2n` legs and no internal vertex. -/
theorem toClosed_legs (C : LinearChordDiagram) :
    C.toClosed.1.legs.card = 2 * C.degree ∧ C.toClosed.1.internalVertices = ∅ := by
  have hinj : Function.Injective (HalfEdge.foot (X := WilsonLoop) (Y := Empty)
      WilsonLoop.circle) := fun a b h => (HalfEdge.foot.inj h).2
  constructor
  · have h : C.toClosed.1.legs = C.toClosed.1.ends :=
      Finset.filter_true_of_mem fun e he => by
        simp only [LinearChordDiagram.toClosed, LinearChordDiagram.toJacobiDiagram,
          Finset.mem_image] at he
        obtain ⟨t, -, rfl⟩ := he
        rfl
    rw [h]
    simp [LinearChordDiagram.toClosed, LinearChordDiagram.toJacobiDiagram,
      Finset.card_image_of_injective _ hinj]
  · ext v
    simp [internalVertices, LinearChordDiagram.toClosed, LinearChordDiagram.toJacobiDiagram]

/-! ### The internal graph of a closed diagram -/

/-- Stripping off the Wilson loop turns its point number `t` into the univalent vertex number
`t`. -/
theorem loopLegEquiv_foot (t : ℕ) :
    loopLegEquiv (.foot WilsonLoop.circle t) = .leg () t :=
  rfl

/-- Stripping off the Wilson loop does not move the half-edges at the trivalent vertices. -/
theorem loopLegEquiv_inner (v : ℕ) (k : Fin 3) : loopLegEquiv (.inner v k) = .inner v k :=
  rfl

/-- Every univalent vertex of a diagram without skeleton comes from one point of the Wilson
loop. -/
theorem loopLegEquiv_symm_leg (t : ℕ) :
    loopLegEquiv.symm (.leg () t) = .foot WilsonLoop.circle t :=
  rfl

/-- The half-edges of the internal graph are those of the closed diagram, relabelled. -/
theorem mem_internalGraph_ends (D : JacobiDiagram WilsonLoop Empty)
    (e : HalfEdge WilsonLoop Empty) :
    loopLegEquiv e ∈ D.internalGraph.ends ↔ e ∈ D.ends := by
  simp [internalGraph, rename]

/-- The edges of the internal graph are those of the closed diagram. -/
theorem internalGraph_pair (D : JacobiDiagram WilsonLoop Empty) (e : HalfEdge WilsonLoop Empty) :
    D.internalGraph.pair (loopLegEquiv e) = loopLegEquiv (D.pair e) := by
  simp [internalGraph, rename]

/-- The vertices on the Wilson loop stay in the internal graph as univalent vertices. -/
theorem leg_mem_internalGraph (D : JacobiDiagram WilsonLoop Empty) (t : ℕ) :
    .leg () t ∈ D.internalGraph.ends ↔ .foot WilsonLoop.circle t ∈ D.ends :=
  mem_internalGraph_ends D (.foot WilsonLoop.circle t)

/-- The trivalent vertices of the internal graph are those of the closed diagram. -/
theorem internalGraph_internalVertices (D : JacobiDiagram WilsonLoop Empty) :
    D.internalGraph.internalVertices = D.internalVertices :=
  Set.ext fun v => mem_internalGraph_ends D (.inner v 0)

/-- Example: the internal graph of the tripod on the circle is the tripod, one trivalent vertex
with three univalent vertices. -/
theorem circleTripod_internalGraph_ends :
    circleTripod.internalGraph.ends =
      {.inner 0 0, .inner 0 1, .inner 0 2, .leg () 0, .leg () 1, .leg () 2} := by
  decide

/-- Example: in the internal graph of the tripod on the circle, the edge number `k` at the
trivalent vertex ends at the univalent vertex number `k`. -/
theorem circleTripod_internalGraph_pair (k : Fin 3) :
    circleTripod.internalGraph.pair (.inner 0 k) = .leg () k.1 ∧
      circleTripod.internalGraph.pair (.leg () k.1) = .inner 0 k := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

/-- The vertices on the Wilson loop stay in the internal graph as its univalent vertices. -/
theorem internalGraph_legs (D : JacobiDiagram WilsonLoop Empty) :
    D.internalGraph.legs = D.legs.map loopLegEquiv.toEmbedding := by
  ext e
  obtain ⟨e, rfl⟩ := loopLegEquiv.surjective e
  have h : (loopLegEquiv e).isInner = e.isInner := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rfl
    · exact y.elim
    · rfl
  simp only [legs, Finset.mem_filter, mem_internalGraph_ends, h, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]

/-- The internal graph has as many univalent vertices as the closed diagram has vertices on the
Wilson loop. -/
theorem internalGraph_legs_card (D : JacobiDiagram WilsonLoop Empty) :
    D.internalGraph.legs.card = D.legs.card := by
  rw [internalGraph_legs, Finset.card_map]

/-! ### Connected components and connected diagrams -/

/-- The partner of a half-edge of the diagram is a half-edge of the diagram. -/
theorem pair_mem (D : JacobiDiagram X Y) {a : HalfEdge X Y} (ha : a ∈ D.ends) :
    D.pair a ∈ D.ends := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair a)).2 h
  rw [D.pair_pair] at h1
  exact (D.pair_eq_self a).1 h1.symm ha

/-- Adjacent half-edges are the two halves of one edge or lie at one trivalent vertex, and
adjacency is symmetric. -/
theorem adj_symm (D : JacobiDiagram X Y) {a b : HalfEdge X Y} (h : D.Adj a b) : D.Adj b a := by
  rcases h with rfl | ⟨v, k, k', rfl, rfl⟩
  · exact .inl (D.pair_pair a).symm
  · exact .inr ⟨v, k', k, rfl, rfl⟩

/-- Adjacency does not leave the diagram. -/
theorem adj_mem (D : JacobiDiagram X Y) {a b : HalfEdge X Y} (h : D.Adj a b) (ha : a ∈ D.ends) :
    b ∈ D.ends := by
  rcases h with rfl | ⟨v, k, k', rfl, rfl⟩
  · exact pair_mem D ha
  · exact D.inner_mem v k k' ha

/-- Being joined by a path is symmetric. -/
theorem joined_symm (D : JacobiDiagram X Y) {a b : HalfEdge X Y}
    (h : Relation.ReflTransGen D.Adj a b) : Relation.ReflTransGen D.Adj b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm D hbc) ih

/-- A path from a half-edge of the diagram stays in the diagram. -/
theorem joined_mem (D : JacobiDiagram X Y) {a b : HalfEdge X Y}
    (h : Relation.ReflTransGen D.Adj a b) (ha : a ∈ D.ends) : b ∈ D.ends := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact adj_mem D hbc ih

/-- A set of half-edges is closed when it contains the other half of each of its edges
and all three half-edges at each of its trivalent vertices. -/
def IsClosed (D : JacobiDiagram X Y) (S : Set (HalfEdge X Y)) : Prop :=
  (∀ e ∈ S, D.pair e ∈ S) ∧ ∀ v k k', HalfEdge.inner v k ∈ S → HalfEdge.inner v k' ∈ S

/-- A closed set contains everything joined to one of its members. -/
theorem IsClosed.joined_mem {D : JacobiDiagram X Y} {S : Set (HalfEdge X Y)} (hS : IsClosed D S)
    {a b : HalfEdge X Y} (h : Relation.ReflTransGen D.Adj a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · exact hS.1 _ ih
    · exact hS.2 v k k' ih

/-- The connected components are the minimal nonempty sets of half-edges of the diagram that
contain, with a half-edge, the other half of its edge and the whole vertex it is attached to. -/
theorem mem_components_iff_minimal (D : JacobiDiagram X Y) (S : Set (HalfEdge X Y)) :
    S ∈ D.components ↔ S.Nonempty ∧ S ⊆ ↑D.ends ∧ IsClosed D S ∧
      ∀ T ⊆ S, T.Nonempty → IsClosed D T → T = S := by
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨⟨e, .refl⟩, fun b hb => joined_mem D hb he, ⟨fun b hb => hb.tail (.inl rfl), ?_⟩, ?_⟩
    · intro v k k' (h : Relation.ReflTransGen D.Adj e (.inner v k))
      exact h.tail (.inr ⟨v, k, k', rfl, rfl⟩)
    · rintro T hT ⟨t, ht⟩ hcl
      refine Set.Subset.antisymm hT fun b hb => ?_
      exact hcl.joined_mem ((joined_symm D (hT ht)).trans hb) ht
  · rintro ⟨⟨e, he⟩, hsub, hcl, hmin⟩
    refine ⟨e, hsub he, (hmin _ (fun b hb => hcl.joined_mem hb he) ⟨e, .refl⟩ ⟨?_, ?_⟩).symm⟩
    · exact fun b hb => Relation.ReflTransGen.tail hb (.inl rfl)
    · intro v k k' (h : Relation.ReflTransGen D.Adj e (.inner v k))
      exact h.tail (.inr ⟨v, k, k', rfl, rfl⟩)

/-- Every half-edge of the diagram lies in exactly one connected component. -/
theorem existsUnique_component (D : JacobiDiagram X Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    ∃! S, S ∈ D.components ∧ e ∈ S := by
  refine ⟨{b | Relation.ReflTransGen D.Adj e b}, ⟨⟨e, he, rfl⟩, .refl⟩, ?_⟩
  rintro _ ⟨⟨a, -, rfl⟩, hae : Relation.ReflTransGen D.Adj a e⟩
  ext b
  exact ⟨fun h => (joined_symm D hae).trans h, fun h => hae.trans h⟩

/-- A diagram is connected exactly when it is not empty and any two of its half-edges are joined
by a path running along edges and through trivalent vertices. -/
theorem hasOneComponent_iff (D : JacobiDiagram X Y) :
    D.HasOneComponent ↔ D.ends.Nonempty ∧
      ∀ a ∈ D.ends, ∀ b ∈ D.ends, Relation.ReflTransGen D.Adj a b := by
  rw [HasOneComponent, Set.ncard_eq_one]
  constructor
  · rintro ⟨S, hS⟩
    have hS' : S ∈ D.components := hS ▸ rfl
    obtain ⟨e, he, rfl⟩ := hS'
    refine ⟨⟨e, he⟩, fun a ha b hb => ?_⟩
    have h1 : {c | Relation.ReflTransGen D.Adj a c} ∈ D.components := ⟨a, ha, rfl⟩
    have h2 : {c | Relation.ReflTransGen D.Adj b c} ∈ D.components := ⟨b, hb, rfl⟩
    rw [hS] at h1 h2
    have h3 : Relation.ReflTransGen D.Adj e a := by
      have : a ∈ {c | Relation.ReflTransGen D.Adj a c} := Relation.ReflTransGen.refl
      rwa [Set.mem_singleton_iff.1 h1] at this
    have h4 : Relation.ReflTransGen D.Adj e b := by
      have : b ∈ {c | Relation.ReflTransGen D.Adj b c} := Relation.ReflTransGen.refl
      rwa [Set.mem_singleton_iff.1 h2] at this
    exact (joined_symm D h3).trans h4
  · rintro ⟨⟨e, he⟩, h⟩
    refine ⟨{b | Relation.ReflTransGen D.Adj e b}, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨e, he, rfl⟩, ?_⟩⟩
    rintro _ ⟨a, ha, rfl⟩
    ext b
    exact ⟨fun hb => (h e he a ha).trans hb, fun hb => (h a ha e he).trans hb⟩

/-- A diagram without half-edges has no connected component, so it is not connected. -/
theorem not_hasOneComponent_of_ends_eq_empty (D : JacobiDiagram X Y) (h : D.ends = ∅) :
    ¬ D.HasOneComponent := fun hD => by
  simpa [h] using ((hasOneComponent_iff D).1 hD).1

/-- Example: the tripod on the circle is connected. -/
theorem circleTripod_hasOneComponent : circleTripod.HasOneComponent := by
  rw [hasOneComponent_iff]
  have key : ∀ a ∈ circleTripod.ends,
      Relation.ReflTransGen circleTripod.Adj a (.inner 0 0) := by
    intro a ha
    simp only [circleTripod, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single (.inr ⟨0, 1, 0, rfl, rfl⟩)
    · exact .single (.inr ⟨0, 2, 0, rfl, rfl⟩)
    · exact .single (.inl rfl)
    · exact (Relation.ReflTransGen.single (.inl rfl)).tail (.inr ⟨0, 1, 0, rfl, rfl⟩)
    · exact (Relation.ReflTransGen.single (.inl rfl)).tail (.inr ⟨0, 2, 0, rfl, rfl⟩)
  exact ⟨⟨.inner 0 0, by decide⟩, fun a ha b hb => (key a ha).trans (joined_symm _ (key b hb))⟩

/-! ### Chord diagrams: one connected component for each chord -/

/-- The edges of a chord diagram closed up on the Wilson loop are its chords. -/
theorem toClosed_pair (C : LinearChordDiagram) (t : ℕ) :
    C.toClosed.1.pair (.foot WilsonLoop.circle t) = .foot WilsonLoop.circle (C.pair t) := by
  simp [LinearChordDiagram.toClosed, LinearChordDiagram.toJacobiDiagram]

/-- The points of a chord diagram closed up on the Wilson loop. -/
theorem mem_toClosed_ends (C : LinearChordDiagram) (e : HalfEdge WilsonLoop Empty) :
    e ∈ C.toClosed.1.ends ↔ ∃ t < 2 * C.degree, e = .foot WilsonLoop.circle t := by
  simp only [LinearChordDiagram.toClosed, LinearChordDiagram.toJacobiDiagram, Finset.mem_image,
    Finset.mem_range]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩⟩

/-- In a chord diagram closed up on the Wilson loop, an end of a chord is joined to
itself and to the other end of its chord only. -/
theorem toClosed_joined (C : LinearChordDiagram) (t : ℕ) (b : HalfEdge WilsonLoop Empty) :
    Relation.ReflTransGen C.toClosed.1.Adj (.foot WilsonLoop.circle t) b ↔
      b = .foot WilsonLoop.circle t ∨ b = .foot WilsonLoop.circle (C.pair t) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ hbc ih =>
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · rcases ih with rfl | rfl
        · exact .inr (toClosed_pair C t)
        · exact .inl (by rw [toClosed_pair, C.pair_pair])
      · rcases ih with h | h <;> cases h
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single (.inl (toClosed_pair C t).symm)

/-- The chords of a chord diagram, each counted once by its first end. -/
theorem card_firstEnds (C : LinearChordDiagram) :
    ((Finset.range (2 * C.degree)).filter fun t => t < C.pair t).card = C.degree := by
  have hlt : ∀ t, t < 2 * C.degree → C.pair t < 2 * C.degree := fun t ht => by
    by_contra h
    have h1 := (C.pair_eq_self (C.pair t)).2 (not_lt.1 h)
    rw [C.pair_pair] at h1
    have := (C.pair_eq_self t).1 h1.symm
    omega
  have hne : ∀ t, t < 2 * C.degree → C.pair t ≠ t := fun t ht h => by
    have := (C.pair_eq_self t).1 h
    omega
  have h1 : ((Finset.range (2 * C.degree)).filter fun t => ¬ t < C.pair t) =
      ((Finset.range (2 * C.degree)).filter fun t => t < C.pair t).image C.pair := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hs, hs'⟩
      refine ⟨C.pair s, ⟨hlt s hs, ?_⟩, C.pair_pair s⟩
      rw [C.pair_pair]
      exact lt_of_le_of_ne (not_lt.1 hs') (hne s hs)
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
      refine ⟨hlt t ht, ?_⟩
      rw [C.pair_pair]
      omega
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * C.degree))
    (p := fun t => t < C.pair t)
  rw [h1, Finset.card_image_of_injective _ (Function.LeftInverse.injective C.pair_pair),
    Finset.card_range] at h2
  omega

/-- The source's remark: a chord diagram of order `n` has `n` connected components, one for each
chord. -/
theorem toClosed_components_ncard (C : LinearChordDiagram) :
    C.toClosed.1.components.ncard = C.degree := by
  have hinj : ∀ s t : ℕ, (HalfEdge.foot WilsonLoop.circle s : HalfEdge WilsonLoop Empty) =
      .foot WilsonLoop.circle t → s = t := fun s t h => (HalfEdge.foot.inj h).2
  have hlt : ∀ t, t < 2 * C.degree → C.pair t < 2 * C.degree := fun t ht => by
    by_contra h
    have h1 := (C.pair_eq_self (C.pair t)).2 (not_lt.1 h)
    rw [C.pair_pair] at h1
    have := (C.pair_eq_self t).1 h1.symm
    omega
  have hne : ∀ t, t < 2 * C.degree → C.pair t ≠ t := fun t ht h => by
    have := (C.pair_eq_self t).1 h
    omega
  have hcomp : C.toClosed.1.components =
      (fun t => {b | Relation.ReflTransGen C.toClosed.1.Adj (.foot WilsonLoop.circle t) b}) ''
        ↑((Finset.range (2 * C.degree)).filter fun t => t < C.pair t) := by
    ext S
    simp only [components, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_toClosed_ends C e).1 he
      rcases lt_or_gt_of_ne (hne t ht) with h | h
      · refine ⟨C.pair t, ⟨hlt t ht, by rwa [C.pair_pair]⟩, ?_⟩
        ext b
        simp only [Set.mem_ofPred_eq, toClosed_joined, C.pair_pair]
        exact or_comm
      · exact ⟨t, ⟨ht, h⟩, rfl⟩
    · rintro ⟨t, ⟨ht, -⟩, rfl⟩
      exact ⟨_, (mem_toClosed_ends C _).2 ⟨t, ht, rfl⟩, rfl⟩
  rw [hcomp, Set.InjOn.ncard_image ?_, Set.ncard_coe_finset, card_firstEnds]
  intro s hs t ht h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs ht
  have h1 : (HalfEdge.foot WilsonLoop.circle s : HalfEdge WilsonLoop Empty) ∈
      {b | Relation.ReflTransGen C.toClosed.1.Adj (.foot WilsonLoop.circle t) b} :=
    (congrArg (fun S => (HalfEdge.foot WilsonLoop.circle s : HalfEdge WilsonLoop Empty) ∈ S) h).mp
      Relation.ReflTransGen.refl
  have h2 : (HalfEdge.foot WilsonLoop.circle t : HalfEdge WilsonLoop Empty) ∈
      {b | Relation.ReflTransGen C.toClosed.1.Adj (.foot WilsonLoop.circle s) b} :=
    (congrArg (fun S => (HalfEdge.foot WilsonLoop.circle t : HalfEdge WilsonLoop Empty) ∈ S) h).mpr
      Relation.ReflTransGen.refl
  rw [Set.mem_ofPred_eq, toClosed_joined] at h1 h2
  rcases h1 with h1 | h1
  · exact hinj _ _ h1
  · rcases h2 with h2 | h2
    · exact (hinj _ _ h2).symm
    · have e1 := hinj _ _ h1
      have e2 := hinj _ _ h2
      omega

/-- A chord diagram closed up on the Wilson loop is connected only if it has exactly one
chord. -/
theorem toClosed_hasOneComponent_iff (C : LinearChordDiagram) :
    C.toClosed.1.HasOneComponent ↔ C.degree = 1 := by
  rw [HasOneComponent, toClosed_components_ncard]

/-! ### The connected components of the internal graph -/

/-- Relabelling the half-edges does not change which of them are adjacent. -/
theorem rename_adj {X' : TangleSkeleton} {Y' : Type*} (e : HalfEdge X Y ≃ HalfEdge X' Y')
    (he : ∀ v k, e (.inner v k) = .inner v k) (D : JacobiDiagram X Y) (a b : HalfEdge X Y) :
    (D.rename e he).Adj (e a) (e b) ↔ D.Adj a b := by
  have h : ∀ (c : HalfEdge X Y) v k, e c = .inner v k ↔ c = .inner v k := fun c v k => by
    rw [← he v k, e.apply_eq_iff_eq]
  simp only [Adj, rename, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, h]

/-- Relabelling the half-edges does not change which of them are joined by a path. -/
theorem rename_joined {X' : TangleSkeleton} {Y' : Type*} (e : HalfEdge X Y ≃ HalfEdge X' Y')
    (he : ∀ v k, e (.inner v k) = .inner v k) (D : JacobiDiagram X Y) (a b : HalfEdge X Y) :
    Relation.ReflTransGen (D.rename e he).Adj (e a) (e b) ↔ Relation.ReflTransGen D.Adj a b := by
  constructor
  · intro h
    have := Relation.ReflTransGen.lift (r := (D.rename e he).Adj) (p := D.Adj) e.symm
      (fun x y hxy => (rename_adj e he D _ _).1 (by simpa using hxy)) _ _ h
    simpa [Function.onFun] using this
  · exact Relation.ReflTransGen.lift e (fun x y hxy => (rename_adj e he D x y).2 hxy) a b

/-- The half-edges joined to a relabelled half-edge are the relabelled half-edges joined
to it. -/
theorem rename_joined_set {X' : TangleSkeleton} {Y' : Type*} (e : HalfEdge X Y ≃ HalfEdge X' Y')
    (he : ∀ v k, e (.inner v k) = .inner v k) (D : JacobiDiagram X Y) (a : HalfEdge X Y) :
    {y | Relation.ReflTransGen (D.rename e he).Adj (e a) y} =
      e '' {b | Relation.ReflTransGen D.Adj a b} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [← rename_joined e he D]
    simpa using hy
  · rintro ⟨b, hb, rfl⟩
    exact (rename_joined e he D a b).2 hb

/-- Relabelling the half-edges relabels the connected components. -/
theorem rename_components {X' : TangleSkeleton} {Y' : Type*} (e : HalfEdge X Y ≃ HalfEdge X' Y')
    (he : ∀ v k, e (.inner v k) = .inner v k) (D : JacobiDiagram X Y) :
    (D.rename e he).components = (fun S => e '' S) '' D.components := by
  ext S
  simp only [components, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨e.symm x, by simpa [rename] using hx, rfl⟩, ?_⟩
    rw [← rename_joined_set e he D, e.apply_symm_apply]
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨e a, by simpa [rename] using ha, (rename_joined_set e he D a).symm⟩

/-- The connected components of a closed diagram are those of its internal graph: stripping off
the Wilson loop neither joins nor separates anything. -/
theorem internalGraph_components (D : JacobiDiagram WilsonLoop Empty) :
    D.internalGraph.components = (fun S => loopLegEquiv '' S) '' D.components :=
  rename_components _ _ D

/-- A closed diagram has as many connected components as its internal graph. -/
theorem internalGraph_components_ncard (D : JacobiDiagram WilsonLoop Empty) :
    D.internalGraph.components.ncard = D.components.ncard := by
  rw [internalGraph_components]
  exact Set.ncard_image_of_injective _ (Set.image_injective.2 loopLegEquiv.injective)

/-- A closed diagram is connected exactly when its internal graph is. -/
theorem internalGraph_hasOneComponent (D : JacobiDiagram WilsonLoop Empty) :
    D.internalGraph.HasOneComponent ↔ D.HasOneComponent := by
  rw [HasOneComponent, HasOneComponent, internalGraph_components_ncard]

/-! ### Connectedness as connectedness of a graph -/

/-- The vertex at which a half-edge is attached: a trivalent vertex, or the univalent
vertex that the half-edge itself stands for. -/
def vertex : HalfEdge X Y → ℕ ⊕ HalfEdge X Y
  | .inner v _ => .inl v
  | e => .inr e

/-- The graph of a diagram with its skeleton deleted. Its vertices are the trivalent and
the univalent vertices of the diagram, and two distinct vertices are adjacent when an edge of the
diagram joins them. -/
def graph (D : JacobiDiagram X Y) :
    SimpleGraph {x : ℕ ⊕ HalfEdge X Y // x ∈ vertex '' (D.ends : Set (HalfEdge X Y))} :=
  SimpleGraph.fromRel fun x y => ∃ a ∈ D.ends, vertex a = x.1 ∧ vertex (D.pair a) = y.1

/-- Half-edges at one vertex are equal or adjacent. -/
theorem joined_of_vertex_eq (D : JacobiDiagram X Y) {a b : HalfEdge X Y}
    (h : vertex a = vertex b) : Relation.ReflTransGen D.Adj a b := by
  rcases a with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rcases b with ⟨v', k'⟩ | ⟨y', n'⟩ | ⟨j', t'⟩ <;>
    simp only [vertex, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · subst h
    exact .single (.inr ⟨v, k, k', rfl, rfl⟩)
  · rw [h]
  · rw [h]

/-- The vertex of a half-edge of the diagram, as a vertex of its graph. -/
def vertexOfEnd (D : JacobiDiagram X Y) {a : HalfEdge X Y} (ha : a ∈ D.ends) :
    {x : ℕ ⊕ HalfEdge X Y // x ∈ vertex '' (D.ends : Set (HalfEdge X Y))} :=
  ⟨vertex a, a, ha, rfl⟩

/-- Half-edges joined in the diagram are attached to vertices joined in the graph. -/
theorem reachable_of_joined (D : JacobiDiagram X Y) {a b : HalfEdge X Y}
    (h : Relation.ReflTransGen D.Adj a b) (ha : a ∈ D.ends) (hb : b ∈ D.ends) :
    (graph D).Reachable (vertexOfEnd D ha) (vertexOfEnd D hb) := by
  induction h with
  | refl => exact .refl _
  | @tail c d hac hcd ih =>
    have hc : c ∈ D.ends := by
      rcases hcd with rfl | ⟨v, k, k', rfl, rfl⟩
      · have := pair_mem D hb
        rwa [D.pair_pair] at this
      · exact D.inner_mem v k' k hb
    refine (ih hc).trans ?_
    by_cases hv : vertex c = vertex d
    · have : vertexOfEnd D hc = vertexOfEnd D hb := Subtype.ext hv
      rw [this]
    · rcases hcd with rfl | ⟨v, k, k', rfl, rfl⟩
      · refine SimpleGraph.Adj.reachable ?_
        rw [graph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => hv (congrArg Subtype.val h), .inl ⟨c, hc, rfl, rfl⟩⟩
      · exact absurd rfl hv

/-- Half-edges attached to vertices joined in the graph are joined in the diagram. -/
theorem joined_of_reachable (D : JacobiDiagram X Y)
    {x y : {x : ℕ ⊕ HalfEdge X Y // x ∈ vertex '' (D.ends : Set (HalfEdge X Y))}}
    (h : (graph D).Reachable x y) {a b : HalfEdge X Y} (ha : vertex a = x.1)
    (hb : vertex b = y.1) : Relation.ReflTransGen D.Adj a b := by
  obtain ⟨w⟩ := h
  induction w generalizing a with
  | nil => exact joined_of_vertex_eq D (ha.trans hb.symm)
  | @cons u v w huv _ ih =>
    rw [graph, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with ⟨c, -, hc, hc'⟩ | ⟨c, -, hc, hc'⟩
    · exact ((joined_of_vertex_eq D (ha.trans hc.symm)).tail (.inl rfl)).trans (ih hc' hb)
    · exact ((joined_of_vertex_eq D (ha.trans hc'.symm)).tail
        (.inl (D.pair_pair c).symm)).trans (ih hc hb)

/-- Two half-edges of a diagram lie in a common connected component exactly when the vertices
they are attached to are joined by a walk in the graph of the diagram. -/
theorem exists_component_iff_reachable (D : JacobiDiagram X Y) {a b : HalfEdge X Y}
    (ha : a ∈ D.ends) (hb : b ∈ D.ends) :
    (∃ S ∈ D.components, a ∈ S ∧ b ∈ S) ↔
      (graph D).Reachable (vertexOfEnd D ha) (vertexOfEnd D hb) := by
  constructor
  · rintro ⟨_, ⟨e, -, rfl⟩, hea, heb⟩
    exact reachable_of_joined D ((joined_symm D hea).trans heb) ha hb
  · intro h
    exact ⟨_, ⟨a, ha, rfl⟩, .refl, joined_of_reachable D h rfl rfl⟩

/-- A diagram is connected exactly when its graph, with the skeleton deleted, is a connected
graph in Mathlib's sense. -/
theorem hasOneComponent_iff_connected (D : JacobiDiagram X Y) :
    D.HasOneComponent ↔ (graph D).Connected := by
  rw [hasOneComponent_iff, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨⟨e, he⟩, h⟩
    refine ⟨?_, ⟨vertexOfEnd D he⟩⟩
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    exact reachable_of_joined D (h a ha b hb) ha hb
  · rintro ⟨h, ⟨_, e, he, -⟩⟩
    exact ⟨⟨e, he⟩, fun a ha b hb =>
      joined_of_reachable D (h (vertexOfEnd D ha) (vertexOfEnd D hb)) rfl rfl⟩

/-- The source's definition: a closed diagram is connected exactly when its internal graph, the
graph left after stripping off the Wilson loop, is a connected graph. -/
theorem hasOneComponent_iff_internalGraph_connected (D : JacobiDiagram WilsonLoop Empty) :
    D.HasOneComponent ↔ (graph D.internalGraph).Connected := by
  rw [← internalGraph_hasOneComponent, hasOneComponent_iff_connected]

end JacobiDiagram.ClosedSanity

namespace JacobiDiagram.ASRelatorsSanity

open JacobiDiagram (HalfEdge)

variable {X : TangleSkeleton} {Y : Type*}

/-! ### The AS relation

The diagram `reverseAt D v` is `D` with the cyclic order at the vertex `v` reversed. The AS
relators are the sums `D + reverseAt D v` over the internal vertices `v` of `D`, so that in the
quotient by them the reversed diagram is minus the diagram. The tripod on the circle gives a
relator; its difference with its reversal and twice the tripod are not relators. -/

open Classical in
/-- Exchanging slots `1` and `2` of the vertex `v` sends a half-edge at a vertex `w` to a
half-edge at `w`. -/
theorem swap_inner (v w : ℕ) (k : Fin 3) :
    ∃ k' : Fin 3, Equiv.swap (HalfEdge.inner (X := X) (Y := Y) v 1) (.inner v 2) (.inner w k) =
      .inner w k' := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · exact ⟨2, by rw [(HalfEdge.inner.injEq .. ▸ h1 : w = v ∧ k = 1).1]⟩
  · exact ⟨1, by rw [(HalfEdge.inner.injEq .. ▸ h2 : w = v ∧ k = 2).1]⟩
  · exact ⟨k, rfl⟩

open Classical in
/-- The diagram that coincides with `D` except that the cyclic order of the three half-edges at
the vertex `v` is reversed: the half-edges in slots `1` and `2` of `v` are exchanged. -/
noncomputable def reverseAt (D : JacobiDiagram X Y) (v : ℕ) : JacobiDiagram X Y where
  ends := D.ends.map (Equiv.swap (HalfEdge.inner v 1) (HalfEdge.inner v 2)).toEmbedding
  pair x := Equiv.swap (HalfEdge.inner v 1) (HalfEdge.inner v 2)
    (D.pair (Equiv.swap (HalfEdge.inner v 1) (HalfEdge.inner v 2) x))
  pair_pair x := by rw [Equiv.swap_apply_self, D.pair_pair, Equiv.swap_apply_self]
  pair_eq_self x := by
    rw [Finset.mem_map_equiv, Equiv.symm_swap, ← D.pair_eq_self, Equiv.swap_apply_eq_iff]
  inner_mem w k k' h := by
    rw [Finset.mem_map_equiv, Equiv.symm_swap] at h ⊢
    obtain ⟨k₁, h₁⟩ := swap_inner (X := X) (Y := Y) v w k
    obtain ⟨k₂, h₂⟩ := swap_inner (X := X) (Y := Y) v w k'
    rw [h₁] at h
    rw [h₂]
    exact D.inner_mem w k₁ k₂ h

open Classical in
/-- Reversing the cyclic order at an internal vertex is an instance of the relation `IsAS`. -/
theorem isAS_reverseAt (D : JacobiDiagram X Y) {v : ℕ} (hv : .inner v 0 ∈ D.ends) :
    IsAS D (reverseAt D v) :=
  ⟨v, hv, fun e => by
    show Equiv.swap (HalfEdge.inner v 1) (HalfEdge.inner v 2) (D.pair (Equiv.swap
      (HalfEdge.inner v 1) (HalfEdge.inner v 2) (Equiv.swap (HalfEdge.inner v 1)
        (HalfEdge.inner v 2) e))) = _
    rw [Equiv.swap_apply_self]⟩

open Classical in
/-- Two diagrams are related by `IsAS` exactly when the second is the first with the cyclic order
reversed at one of its internal vertices. -/
theorem isAS_iff (D D' : JacobiDiagram X Y) :
    IsAS D D' ↔ ∃ v, .inner v 0 ∈ D.ends ∧ D' = reverseAt D v := by
  refine ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, ?_⟩, fun ⟨v, hv, h⟩ => h ▸ isAS_reverseAt D hv⟩
  have hp : ∀ x, D'.pair x = (reverseAt D v).pair x := fun x => by
    have := h (Equiv.swap (HalfEdge.inner v 1) (HalfEdge.inner v 2) x)
    rwa [Equiv.swap_apply_self] at this
  refine JacobiDiagram.ext (Finset.ext fun x => ?_) (funext hp)
  rw [← not_iff_not, ← D'.pair_eq_self, ← (reverseAt D v).pair_eq_self, hp]

/-- The AS relators are the sums `D + D'`, where `D'` is `D` with the cyclic order reversed at
one internal vertex. -/
theorem mem_asRelators_iff (R : Type*) [CommRing R] (r : JacobiDiagram X Y →₀ R) :
    r ∈ asRelators R ↔
      ∃ D v, .inner v 0 ∈ D.ends ∧ r = .single D 1 + .single (reverseAt D v) 1 := by
  constructor
  · rintro ⟨D, D', h, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (isAS_iff D D').1 h
    exact ⟨D, v, hv, rfl⟩
  · rintro ⟨D, v, hv, rfl⟩
    exact ⟨D, _, isAS_reverseAt D hv, rfl⟩

/-- In the quotient by the AS relators the diagram with the cyclic order reversed at one internal
vertex is minus the diagram: `D' = -D`. -/
theorem mkQ_single_reverseAt (R : Type*) [CommRing R] (D : JacobiDiagram X Y) {v : ℕ}
    (hv : .inner v 0 ∈ D.ends) :
    (Submodule.span R (asRelators R)).mkQ (.single (reverseAt D v) 1) =
      -(Submodule.span R (asRelators R)).mkQ (.single D 1) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨D, _, isAS_reverseAt D hv, rfl⟩

/-- The AS relators are relators of the space of Jacobi diagrams. -/
theorem relator_of_mem_asRelators (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : r ∈ asRelators R) : Relator R true r := by
  obtain ⟨D, D', h, rfl⟩ := hr
  exact Relator.as rfl h

/-- The sum of the coefficients of an AS relator is `2`. -/
theorem sum_asRelators (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : r ∈ asRelators R) : Finsupp.linearCombination R (fun _ => (1 : R)) r = 2 := by
  obtain ⟨D, D', -, rfl⟩ := hr
  rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul,
    mul_one]
  norm_num

/-- The half-edge in slot `k` of the vertex of the tripod on the circle ends at the point `k` of
the Wilson loop. -/
theorem circleTripod_pair (k : Fin 3) :
    circleTripod.pair (.inner 0 k) = .foot WilsonLoop.circle k.1 :=
  rfl

/-- The tripod on the circle with the cyclic order at its vertex reversed: the half-edges in
slots `1` and `2` now end at the points `2` and `1` of the Wilson loop. -/
theorem reverseAt_circleTripod_pair :
    (reverseAt circleTripod 0).pair (.inner 0 0) = .foot WilsonLoop.circle 0 ∧
      (reverseAt circleTripod 0).pair (.inner 0 1) = .foot WilsonLoop.circle 2 ∧
      (reverseAt circleTripod 0).pair (.inner 0 2) = .foot WilsonLoop.circle 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [reverseAt, Equiv.swap_apply_def, circleTripod_pair]

/-- Reversing the cyclic order at the vertex changes the tripod on the circle. -/
theorem reverseAt_circleTripod_ne : reverseAt circleTripod 0 ≠ circleTripod := by
  intro h
  have h1 := reverseAt_circleTripod_pair.2.1
  rw [h, circleTripod_pair] at h1
  exact absurd h1 (by simp)

/-- The tripod on the circle plus the tripod with the cyclic order at its vertex reversed is an
AS relator. -/
theorem circleTripod_add_reverseAt_mem (R : Type*) [CommRing R] :
    (.single circleTripod 1 + .single (reverseAt circleTripod 0) 1 :
      JacobiDiagram WilsonLoop Empty →₀ R) ∈ asRelators R :=
  ⟨circleTripod, _, isAS_reverseAt circleTripod (by simp [circleTripod]), rfl⟩

/-- The difference of the tripod on the circle and its reversal is not an AS relator: the
relation is `D' = -D`, not `D' = D`. -/
theorem circleTripod_sub_reverseAt_notMem :
    (.single circleTripod 1 - .single (reverseAt circleTripod 0) 1 :
      JacobiDiagram WilsonLoop Empty →₀ ℚ) ∉ asRelators ℚ := by
  intro h
  have h2 := sum_asRelators ℚ h
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single] at h2
  norm_num at h2

/-- Twice the tripod on the circle is not an AS relator: the tripod is not its own reversal. -/
theorem circleTripod_add_self_notMem :
    (.single circleTripod 1 + .single circleTripod 1 : JacobiDiagram WilsonLoop Empty →₀ ℚ) ∉
      asRelators ℚ := by
  classical
  rintro ⟨D, D', h, hr⟩
  have hD : D = circleTripod := by
    by_contra hne
    have h1 := congrArg (fun f => f D) hr
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne), if_pos] at h1
    split_ifs at h1 <;> norm_num at h1
  have hD' : D' = circleTripod := by
    by_contra hne
    have h1 := congrArg (fun f => f D') hr
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne), if_pos] at h1
    split_ifs at h1 <;> norm_num at h1
  subst hD hD'
  obtain ⟨v, hv, hv'⟩ := (isAS_iff _ _).1 h
  obtain rfl : v = 0 := by
    simp only [circleTripod, Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq,
      reduceCtorEq, or_false] at hv
    omega
  exact reverseAt_circleTripod_ne hv'.symm

end JacobiDiagram.ASRelatorsSanity

namespace JacobiDiagram.IHXRelatorsSanity

open JacobiDiagram (HalfEdge)

variable {X : TangleSkeleton} {Y : Type*}

/-! ### The IHX relation

In an IHX triple the three diagrams share one edge, between the slots `0` of two vertices `u`
and `w`, and differ by moving the three half-edges in the slots `1, 2` of `u` and `1` of `w`
cyclically; the IHX relators are the sums of such triples. The planar form takes the diagrams
`I`, `H` and `X` of the picture, with relator `I - H + X`. The diagrams with four legs of
`Canon.Lemmas.JacobiDiagram.IHXTriple` give a relator of each kind; there the planar relator is
the cyclic one up to a reversal of the cyclic order at one vertex and an isomorphism. -/

/-- The IHX relators are relators of the space of Jacobi diagrams. -/
theorem relator_of_mem_ihxRelators (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : r ∈ ihxRelators R) : Relator R true r := by
  obtain ⟨D₁, D₂, D₃, h, rfl⟩ := hr
  exact Relator.ihx rfl h

/-- The sum of the coefficients of an IHX relator is `3`: the three diagrams enter with the
same sign. -/
theorem sum_ihxRelators (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : r ∈ ihxRelators R) : Finsupp.linearCombination R (fun _ => (1 : R)) r = 3 := by
  obtain ⟨D₁, D₂, D₃, -, rfl⟩ := hr
  rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  norm_num

/-- The sum of the coefficients of a planar IHX relator is `1`: the relation reads
`I = H - X`. -/
theorem sum_planarIHXRelators (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : r ∈ planarIHXRelators R) : Finsupp.linearCombination R (fun _ => (1 : R)) r = 1 := by
  obtain ⟨I, H, Xd, -, rfl⟩ := hr
  rw [map_add, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  norm_num

/-- A relabelling by a permutation that preserves the half-edges of a diagram does not change
the set of half-edges. -/
theorem ends_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hσ : ∀ e, σ e ∈ D.ends ↔ e ∈ D.ends) : D'.ends = D.ends := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h e, σ.apply_eq_iff_eq]
  ext x
  rw [← σ.apply_symm_apply x, hmem, ← hσ (σ.symm x), σ.apply_symm_apply]

open Classical in
/-- The cyclic move of the half-edges in the slots `1, 2` of `u` and `1` of `w` preserves every
set of half-edges that contains these three. -/
theorem move_mem_iff (u w : ℕ) (S : Finset (HalfEdge X Y)) (h1 : HalfEdge.inner u 1 ∈ S)
    (h2 : HalfEdge.inner u 2 ∈ S) (h3 : HalfEdge.inner w 1 ∈ S) (e : HalfEdge X Y) :
    (Equiv.swap (HalfEdge.inner u 1) (HalfEdge.inner u 2) *
      Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1) : Equiv.Perm (HalfEdge X Y)) e ∈ S ↔
      e ∈ S := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- The three diagrams of an IHX triple have the same half-edges. -/
theorem ends_eq_of_isIHX {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) :
    D₂.ends = D₁.ends ∧ D₃.ends = D₁.ends := by
  classical
  obtain ⟨u, w, huw, hp, h12, h23⟩ := h
  have hu : HalfEdge.inner u 0 ∈ D₁.ends := by
    by_contra hn
    rw [(D₁.pair_eq_self _).2 hn] at hp
    exact huw (HalfEdge.inner.inj hp).1
  have hw : HalfEdge.inner w 0 ∈ D₁.ends := by
    by_contra hn
    have h' := congrArg D₁.pair hp
    rw [D₁.pair_pair, (D₁.pair_eq_self _).2 hn] at h'
    exact huw (HalfEdge.inner.inj h').1
  have e12 : D₂.ends = D₁.ends :=
    ends_eq_of_isRelabel h12 (move_mem_iff u w _ (D₁.inner_mem u 0 1 hu) (D₁.inner_mem u 0 2 hu)
      (D₁.inner_mem w 0 1 hw))
  refine ⟨e12, ?_⟩
  rw [← e12]
  exact ends_eq_of_isRelabel h23 (move_mem_iff u w _ (e12 ▸ D₁.inner_mem u 0 1 hu)
    (e12 ▸ D₁.inner_mem u 0 2 hu) (e12 ▸ D₁.inner_mem w 0 1 hw))

/-- The diagrams of an IHX relator coincide outside the disc: in particular they all have the
same half-edges. -/
theorem ends_eq_of_mem_ihxRelators (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : r ∈ ihxRelators R) {D D' : JacobiDiagram X Y} (hD : D ∈ r.support)
    (hD' : D' ∈ r.support) : D.ends = D'.ends := by
  classical
  obtain ⟨D₁, D₂, D₃, h, rfl⟩ := hr
  obtain ⟨e2, e3⟩ := ends_eq_of_isIHX h
  have key : ∀ E ∈ (Finsupp.single D₁ (1 : R) + .single D₂ 1 + .single D₃ 1).support,
      E.ends = D₁.ends := by
    intro E hE
    have hE' := Finsupp.support_add hE
    rw [Finset.mem_union] at hE'
    rcases hE' with hE' | hE'
    · have hE'' := Finsupp.support_add hE'
      rw [Finset.mem_union] at hE''
      rcases hE'' with hE'' | hE''
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hE'')]
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hE''), e2]
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hE'), e3]
  rw [key D hD, key D' hD']

/-! ### The diagrams with four legs -/

/-- The diagrams `I`, `X` and the third diagram of the cyclic form give an IHX relator. -/
theorem ihxI_add_ihxX_add_ihxY_mem (R : Type*) [CommRing R] :
    (.single ihxI 1 + .single ihxX 1 + .single ihxY 1 : JacobiDiagram (.twist 0) Unit →₀ R) ∈
      ihxRelators R :=
  ⟨ihxI, ihxX, ihxY, isIHX_ihxI, rfl⟩

/-- With a minus sign at one diagram the three diagrams do not give an IHX relator. -/
theorem ihxI_sub_ihxX_add_ihxY_notMem :
    (.single ihxI 1 - .single ihxX 1 + .single ihxY 1 : JacobiDiagram (.twist 0) Unit →₀ ℚ) ∉
      ihxRelators ℚ := by
  intro h
  have h2 := sum_ihxRelators ℚ h
  rw [map_add, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single] at h2
  norm_num at h2

/-- Two of the three diagrams do not give an IHX relator. -/
theorem ihxI_add_ihxX_notMem :
    (.single ihxI 1 + .single ihxX 1 : JacobiDiagram (.twist 0) Unit →₀ ℚ) ∉ ihxRelators ℚ := by
  intro h
  have h2 := sum_ihxRelators ℚ h
  rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single] at h2
  norm_num at h2

/-- The diagrams `I`, `H` and `X` on four legs form a planar IHX triple. -/
theorem isPlanarIHX_ihxI : IsPlanarIHX ihxI ihxH ihxX :=
  ⟨0, 1, by decide, rfl, isRelabel_ihxI_ihxH _, isRelabel_ihxI_ihxX _⟩

/-- The planar IHX relator of the picture: `I - H + X`. -/
theorem ihxI_sub_ihxH_add_ihxX_mem (R : Type*) [CommRing R] :
    (.single ihxI 1 - .single ihxH 1 + .single ihxX 1 : JacobiDiagram (.twist 0) Unit →₀ R) ∈
      planarIHXRelators R :=
  ⟨ihxI, ihxH, ihxX, isPlanarIHX_ihxI, rfl⟩

/-- With all signs plus the diagrams `I`, `H`, `X` do not give a planar IHX relator. -/
theorem ihxI_add_ihxH_add_ihxX_notMem :
    (.single ihxI 1 + .single ihxH 1 + .single ihxX 1 : JacobiDiagram (.twist 0) Unit →₀ ℚ) ∉
      planarIHXRelators ℚ := by
  intro h
  have h2 := sum_planarIHXRelators ℚ h
  rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single] at h2
  norm_num at h2

/-- The diagrams `I`, `X`, `H` in this order, with `X` in the place of `H`, are not a planar IHX
triple. -/
theorem not_isPlanarIHX_ihxI_ihxX_ihxH : ¬IsPlanarIHX ihxI ihxX ihxH := by
  rintro ⟨u, w, huw, hp, -, h2⟩
  rcases u with _ | _ | u
  · obtain rfl : w = 1 := by simpa [ihxI, ihxPair] using hp.symm
    have h3 := h2 (.leg () 3)
    simp [ihxI, ihxH, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply] at h3
  · obtain rfl : w = 0 := by simpa [ihxI, ihxPair] using hp.symm
    have h3 := h2 (.leg () 0)
    simp [ihxI, ihxH, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply] at h3
  · simp [ihxI, ihxPair] at hp
    omega

/-- The diagrams `H`, `X`, `I` in this order are not a planar IHX triple. -/
theorem not_isPlanarIHX_ihxH_ihxX_ihxI : ¬IsPlanarIHX ihxH ihxX ihxI := by
  rintro ⟨u, w, huw, hp, -, h2⟩
  rcases u with _ | _ | u
  · obtain rfl : w = 1 := by simpa [ihxH, ihxPair] using hp.symm
    have h3 := h2 (.leg () 0)
    simp [ihxI, ihxH, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply] at h3
  · obtain rfl : w = 0 := by simpa [ihxH, ihxPair] using hp.symm
    have h3 := h2 (.leg () 0)
    simp [ihxI, ihxH, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply] at h3
  · simp [ihxH, ihxPair] at hp
    omega

/-- The sign convention is `I = H - X` and not `I = X - H`: with the signs of `H` and `X`
exchanged the three diagrams do not give a planar IHX relator. -/
theorem ihxI_sub_ihxX_add_ihxH_notMem :
    (.single ihxI 1 - .single ihxX 1 + .single ihxH 1 : JacobiDiagram (.twist 0) Unit →₀ ℚ) ∉
      planarIHXRelators ℚ := by
  classical
  rintro ⟨I, H, Xd, h, hr⟩
  have c := fun D => congrArg (fun f : JacobiDiagram (.twist 0) Unit →₀ ℚ => f D) hr
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply] at c
  have hH : H = ihxX := by
    by_contra hne
    have cX := c ihxX
    rw [if_neg ihxI_ne_ihxX, if_pos rfl, if_neg ihxX_ne_ihxH.symm, if_neg hne] at cX
    split_ifs at cX <;> norm_num at cX
  subst hH
  have cI := c ihxI
  have cH := c ihxH
  rw [if_pos rfl, if_neg ihxI_ne_ihxX.symm, if_neg ihxI_ne_ihxH.symm] at cI
  rw [if_neg ihxI_ne_ihxH, if_neg ihxX_ne_ihxH, if_pos rfl] at cH
  by_cases hI : I = ihxI
  · subst hI
    have hX : Xd = ihxH := by
      by_contra hne
      rw [if_neg ihxI_ne_ihxH, if_neg hne] at cH
      norm_num at cH
    subst hX
    exact not_isPlanarIHX_ihxI_ihxX_ihxH h
  · have hX : Xd = ihxI := by
      by_contra hne
      rw [if_neg hI, if_neg hne] at cI
      norm_num at cI
    subst hX
    have hI' : I = ihxH := by
      by_contra hne
      rw [if_neg hne, if_neg ihxI_ne_ihxH] at cH
      norm_num at cH
    subst hI'
    exact not_isPlanarIHX_ihxH_ihxX_ihxI h

/-- On the diagrams with four legs the planar relator `I - H + X` is a combination of the
cyclic IHX relator `I + X + Y`, of an AS relator and of an isomorphism: `H` is, up to the names
of its vertices, the third diagram `Y` with the cyclic order at one vertex reversed. -/
theorem ihxI_sub_ihxH_add_ihxX_mem_span :
    (.single ihxI 1 - .single ihxH 1 + .single ihxX 1 : JacobiDiagram (.twist 0) Unit →₀ ℚ) ∈
      Submodule.span ℚ (ihxRelators ℚ ∪ asRelators ℚ ∪
        {r | ∃ D D', IsIso D D' ∧ r = .single D 1 - .single D' 1}) := by
  have h1 : (.single ihxI 1 + .single ihxX 1 + .single ihxY 1 :
      JacobiDiagram (.twist 0) Unit →₀ ℚ) ∈ Submodule.span ℚ (ihxRelators ℚ ∪ asRelators ℚ ∪
        {r | ∃ D D', IsIso D D' ∧ r = .single D 1 - .single D' 1}) :=
    Submodule.subset_span (Or.inl (Or.inl (ihxI_add_ihxX_add_ihxY_mem ℚ)))
  have h2 : (.single ihxY 1 + .single ihxZ 1 :
      JacobiDiagram (.twist 0) Unit →₀ ℚ) ∈ Submodule.span ℚ (ihxRelators ℚ ∪ asRelators ℚ ∪
        {r | ∃ D D', IsIso D D' ∧ r = .single D 1 - .single D' 1}) :=
    Submodule.subset_span (Or.inl (Or.inr ⟨ihxY, ihxZ, isAS_ihxY_ihxZ, rfl⟩))
  have h3 : (.single ihxZ 1 - .single ihxH 1 :
      JacobiDiagram (.twist 0) Unit →₀ ℚ) ∈ Submodule.span ℚ (ihxRelators ℚ ∪ asRelators ℚ ∪
        {r | ∃ D D', IsIso D D' ∧ r = .single D 1 - .single D' 1}) :=
    Submodule.subset_span (Or.inr ⟨ihxZ, ihxH, isIso_ihxZ_ihxH, rfl⟩)
  have e : (.single ihxI 1 - .single ihxH 1 + .single ihxX 1 :
      JacobiDiagram (.twist 0) Unit →₀ ℚ) = (.single ihxI 1 + .single ihxX 1 + .single ihxY 1) -
        (.single ihxY 1 + .single ihxZ 1) + (.single ihxZ 1 - .single ihxH 1) := by
    abel
  rw [e]
  exact add_mem (sub_mem h1 h2) h3

/-- The three diagrams of an IHX relator are pairwise different: over `ℚ` a relator is a sum of
exactly three diagrams. In particular no multiple of a single diagram is an IHX relator. -/
theorem card_support_of_mem_ihxRelators {r : JacobiDiagram X Y →₀ ℚ} (hr : r ∈ ihxRelators ℚ) :
    r.support.card = 3 := by
  classical
  obtain ⟨D₁, D₂, D₃, h, rfl⟩ := hr
  obtain ⟨h12, h23, h13⟩ := h.ne
  have hs : (Finsupp.single D₁ (1 : ℚ) + .single D₂ 1 + .single D₃ 1).support = {D₁, D₂, D₃} := by
    ext E
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hE
      by_contra hn
      rw [not_or, not_or] at hn
      rw [if_neg (Ne.symm hn.1), if_neg (Ne.symm hn.2.1), if_neg (Ne.symm hn.2.2)] at hE
      norm_num at hE
    · rintro (rfl | rfl | rfl)
      · rw [if_pos rfl, if_neg h12.symm, if_neg h13.symm]
        norm_num
      · rw [if_neg h12, if_pos rfl, if_neg h23.symm]
        norm_num
      · rw [if_neg h13, if_neg h23, if_pos rfl]
        norm_num
  rw [hs, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

end JacobiDiagram.IHXRelatorsSanity

namespace JacobiDiagram.ClosedSpaceSanity

open JacobiDiagram (HalfEdge)

variable (R : Type*) [CommRing R]

/-! ### The space of closed diagrams modulo the STU relation, classes and degrees -/

/-- Isomorphic closed diagrams have the same class. -/
theorem mk_eq_mk_of_isIso {D D' : NamedChineseCharacterDiagram} (h : D.1.IsIso D'.1) :
    ClosedJacobiSpace.mk R D = ClosedJacobiSpace.mk R D' := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ?_)
  show Relator R false (Finsupp.lmapDomain R R Subtype.val (.single D 1 - .single D' 1))
  rw [map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]
  exact Relator.iso h

/-- The STU relation `S = T - U` holds between the classes of the diagrams of an STU triple. -/
theorem mk_eq_sub_of_isSTU {S T U : NamedChineseCharacterDiagram} (h : IsSTU S.1 T.1 U.1) :
    ClosedJacobiSpace.mk R S = ClosedJacobiSpace.mk R T - ClosedJacobiSpace.mk R U := by
  have hr : Finsupp.lmapDomain R R Subtype.val
      (Finsupp.single S (1 : R) - Finsupp.single T 1 + Finsupp.single U 1) =
        Finsupp.single S.1 1 - Finsupp.single T.1 1 + Finsupp.single U.1 1 := by
    rw [map_add, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single]
  have hmem : Finsupp.single S (1 : R) - Finsupp.single T 1 + Finsupp.single U 1 ∈
      Submodule.span R {r : NamedChineseCharacterDiagram →₀ R |
        Relator R false (r.mapDomain Subtype.val)} := by
    refine Submodule.subset_span ?_
    rw [Set.mem_ofPred_eq, ← Finsupp.lmapDomain_apply (M := R) (R := R), hr]
    exact Relator.stu h
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub] at h0
  rw [ClosedJacobiSpace.mk, ClosedJacobiSpace.mk, ClosedJacobiSpace.mk, eq_sub_iff_add_eq,
    ← sub_eq_zero, ← h0]
  abel

/-- The class of the tripod on the circle is the class of the chord diagram with two nested
chords minus the class of the chord diagram with two crossing chords: the two resolutions of its
vertex at the foot `0`. -/
theorem mk_stuTripod :
    ClosedJacobiSpace.mk R stuTripodClosed =
      ClosedJacobiSpace.mk R LinearChordDiagram.nestedChords.toClosed -
        ClosedJacobiSpace.mk R LinearChordDiagram.crossedChords.toClosed :=
  mk_eq_sub_of_isSTU R (S := stuTripodClosed) (T := LinearChordDiagram.nestedChords.toClosed)
    (U := LinearChordDiagram.crossedChords.toClosed) isSTU_stuTripod

/-- The tripod with feet at the positions `0, 1, 2` of the Wilson loop has the same class as the
tripod with feet at the positions `0, 2, 3`: only the cyclic order of the feet counts. -/
theorem mk_circleTripod :
    ClosedJacobiSpace.mk R circleTripodClosed =
      ClosedJacobiSpace.mk R LinearChordDiagram.nestedChords.toClosed -
        ClosedJacobiSpace.mk R LinearChordDiagram.crossedChords.toClosed := by
  rw [← mk_stuTripod]
  exact (mk_eq_mk_of_isIso R (D := stuTripodClosed) (D' := circleTripodClosed)
    isIso_stuTripod_circleTripod).symm

/-- A closed diagram whose two resolutions at a vertex coincide has class zero. -/
theorem mk_eq_zero_of_isSTU_self {S T : NamedChineseCharacterDiagram} (h : IsSTU S.1 T.1 T.1) :
    ClosedJacobiSpace.mk R S = 0 := by
  rw [mk_eq_sub_of_isSTU R h, sub_self]

/-- The class of a diagram with a looped vertex joined to the Wilson loop is zero, with or
without a chord beside it: both resolutions of the vertex turn the loop into the same chord. -/
theorem mk_loopClosed (b : Bool) : ClosedJacobiSpace.mk R (loopClosed b) = 0 :=
  mk_eq_zero_of_isSTU_self R (S := loopClosed b) (T := loopResolutionClosed b)
    (isSTU_loopDiagram b)

/-- The diagram with a looped vertex and the same diagram with a chord beside it, which has a
different degree, have the same class. -/
theorem mk_loopClosed_eq_mk_loopClosed :
    ClosedJacobiSpace.mk R (loopClosed false) = ClosedJacobiSpace.mk R (loopClosed true) := by
  rw [mk_loopClosed, mk_loopClosed]

/-- The classes of the closed diagrams span the space. -/
theorem span_range_mk : Submodule.span R (Set.range (ClosedJacobiSpace.mk R)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction x using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy =>
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hx hy
    | single D c =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)

/-- The augmentation: exactly one linear functional on the space of closed diagrams takes the
class of the diagram without vertices to `1` and the class of every other diagram to `0`. -/
theorem existsUnique_augmentation :
    ∃! ε : ClosedJacobiSpace R →ₗ[R] R, ∀ D : NamedChineseCharacterDiagram,
      ε (ClosedJacobiSpace.mk R D) = if D.1.ends = ∅ then 1 else 0 := by
  refine ⟨closedChordFunctional R fun m => if m = 0 then 1 else 0, fun D => ?_, fun ε hε => ?_⟩
  · rw [ClosedJacobiSpace.mk, closedChordFunctional_mk, chordWeight]
    by_cases h : D.1.ends = ∅
    · rw [if_pos h, if_pos ((ends_eq_empty_iff_card _).1 h).1,
        if_pos ((ends_eq_empty_iff_card _).1 h).2]
    · rw [if_neg h]
      split_ifs with h1 h2
      · exact absurd ((ends_eq_empty_iff_card _).2 ⟨h1, h2⟩) h
      · rfl
      · rfl
  · refine LinearMap.ext_on (span_range_mk R) ?_
    rintro _ ⟨D, rfl⟩
    rw [hε, ClosedJacobiSpace.mk, closedChordFunctional_mk, chordWeight]
    by_cases h : D.1.ends = ∅
    · rw [if_pos h, if_pos ((ends_eq_empty_iff_card _).1 h).1,
        if_pos ((ends_eq_empty_iff_card _).1 h).2]
    · rw [if_neg h]
      split_ifs with h1 h2
      · exact absurd ((ends_eq_empty_iff_card _).2 ⟨h1, h2⟩) h
      · rfl
      · rfl

/-- The class of a chord diagram is not zero: the space of closed diagrams is not zero in any
degree. -/
theorem mk_toClosed_ne_zero [Nontrivial R] (C : LinearChordDiagram) :
    ClosedJacobiSpace.mk R C.toClosed ≠ 0 := by
  intro h
  have h1 := congrArg (closedChordFunctional R fun _ => 1) h
  rw [ClosedJacobiSpace.mk, closedChordFunctional_mk, map_zero] at h1
  rw [show (C.toClosed : NamedChineseCharacterDiagram).1 =
    C.toJacobiDiagram WilsonLoop.circle from rfl,
    LinearChordDiagram.chordWeight_toJacobiDiagram] at h1
  exact one_ne_zero h1

/-- The class of a diagram lies in the part of its degree. -/
theorem mk_mem_gradedPart (D : NamedChineseCharacterDiagram) :
    ClosedJacobiSpace.mk R D ∈ ClosedJacobiSpace.gradedPart R D.1.degree :=
  Submodule.subset_span ⟨⟨D, rfl⟩, rfl⟩

/-- The class of a chord diagram with `n` chords lies in the part of degree `n` and in no other
part. -/
theorem mk_toClosed_mem_gradedPart_iff [Nontrivial R] (C : LinearChordDiagram) (n : ℕ) :
    ClosedJacobiSpace.mk R C.toClosed ∈ ClosedJacobiSpace.gradedPart R n ↔ n = C.degree := by
  have hdeg : (C.toClosed : NamedChineseCharacterDiagram).1.degree = C.degree :=
    LinearChordDiagram.degree_toJacobiDiagram C WilsonLoop.circle
  constructor
  · intro h
    by_contra hn
    have hle : ClosedJacobiSpace.gradedPart R n ≤ LinearMap.ker
        (closedChordFunctional R fun m => if m = 2 * C.degree then 1 else 0) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨D, hD⟩, rfl⟩
      show closedChordFunctional R _ (ClosedJacobiSpace.mk R D) = 0
      rw [ClosedJacobiSpace.mk, closedChordFunctional_mk, chordWeight]
      split_ifs with h1 h2
      · rw [degree_eq_innerCard_outerCard, h1, h2] at hD
        omega
      · rfl
      · rfl
    have h1 := LinearMap.mem_ker.1 (hle h)
    rw [ClosedJacobiSpace.mk, closedChordFunctional_mk,
      show (C.toClosed : NamedChineseCharacterDiagram).1 =
        C.toJacobiDiagram WilsonLoop.circle from rfl,
      LinearChordDiagram.chordWeight_toJacobiDiagram, if_pos rfl] at h1
    exact one_ne_zero h1
  · rintro rfl
    rw [← hdeg]
    exact mk_mem_gradedPart R _

/-- The part of degree `0` is free of rank one on the class of the diagram without vertices:
each of its elements is a unique multiple of that class. -/
theorem existsUnique_smul_of_mem_gradedPart_zero {x : ClosedJacobiSpace R}
    (hx : x ∈ ClosedJacobiSpace.gradedPart R 0) :
    ∃! r : R, x = r • ClosedJacobiSpace.mk R LinearChordDiagram.empty.toClosed := by
  have hε : closedChordFunctional R (fun _ => 1)
      (ClosedJacobiSpace.mk R LinearChordDiagram.empty.toClosed) = 1 := by
    rw [ClosedJacobiSpace.mk, closedChordFunctional_mk,
      show (LinearChordDiagram.empty.toClosed : NamedChineseCharacterDiagram).1 =
        LinearChordDiagram.empty.toJacobiDiagram WilsonLoop.circle from rfl,
      LinearChordDiagram.chordWeight_toJacobiDiagram]
  have hle : ClosedJacobiSpace.gradedPart R 0 ≤
      Submodule.span R {ClosedJacobiSpace.mk R LinearChordDiagram.empty.toClosed} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨D, hD⟩, rfl⟩
    have hends : D.1.ends = ∅ := ends_eq_empty_of_degree_eq_zero hD
    have hD' : D = LinearChordDiagram.empty.toClosed := by
      refine Subtype.ext (JacobiDiagram.ext ?_ (funext fun e => ?_))
      · rw [hends]
        rfl
      · rw [(D.1.pair_eq_self e).2 (by rw [hends]; exact Finset.notMem_empty e)]
        rcases e with ⟨v, k⟩ | ⟨y, m⟩ | ⟨j, t⟩
        · rfl
        · rfl
        · simp [LinearChordDiagram.toClosed, LinearChordDiagram.toJacobiDiagram,
            LinearChordDiagram.empty]
    subst hD'
    exact Submodule.subset_span rfl
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hle hx)
  refine ⟨r, rfl, fun s hs => ?_⟩
  have h1 := congrArg (closedChordFunctional R fun _ => 1) hs
  rw [map_smul, map_smul, hε, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
  exact h1.symm

/-- The space of closed diagrams is the direct sum of its parts of degree `n`, for `n ≥ 0`: the
STU relation relates diagrams of one degree only. -/
theorem isInternal_gradedPart : DirectSum.IsInternal (ClosedJacobiSpace.gradedPart R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : ClosedJacobiSpace.gradedPart R n ≤
        LinearMap.eqLocus (closedDegreeProjection R n) LinearMap.id := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨D, hD⟩, rfl⟩
      show closedDegreeProjection R n (ClosedJacobiSpace.mk R D) = ClosedJacobiSpace.mk R D
      rw [ClosedJacobiSpace.mk, closedDegreeProjection_mk, if_pos hD]
    have h2 : ⨆ (m) (_ : m ≠ n), ClosedJacobiSpace.gradedPart R m ≤
        LinearMap.ker (closedDegreeProjection R n) := by
      refine iSup₂_le fun m hm => Submodule.span_le.2 ?_
      rintro _ ⟨⟨D, hD⟩, rfl⟩
      show closedDegreeProjection R n (ClosedJacobiSpace.mk R D) = 0
      rw [ClosedJacobiSpace.mk, closedDegreeProjection_mk, if_neg (by rw [hD]; exact hm)]
    have h3 : closedDegreeProjection R n x = x := h1 hx
    rw [← h3]
    exact LinearMap.mem_ker.1 (h2 hx')
  · rw [eq_top_iff, ← span_range_mk R]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, rfl⟩
    exact (le_iSup (ClosedJacobiSpace.gradedPart R) D.1.degree) (mk_mem_gradedPart R D)

end JacobiDiagram.ClosedSpaceSanity
