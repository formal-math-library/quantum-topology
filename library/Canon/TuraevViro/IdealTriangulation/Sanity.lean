/-
Tests of the ideal triangulations by glued tetrahedra.
-/
import Canon.TuraevViro.IdealTriangulation
import Canon.TuraevViro.GluedTetrahedra.Sanity
import Canon.TuraevViro.StateSum

/-!
# Tests of the ideal triangulations

An ideal triangulation has no vertices, and conversely; all four corners of each of its tetrahedra
are cut away, and conversely; the triangulations of the complement of the figure-eight knot by two
tetrahedra and of the Gieseking manifold by one tetrahedron are ideal; the doubled tetrahedron is
ideal exactly when all four vertices are cut off, so the triangulations of the 3-sphere and of the
closed ball by two tetrahedra, and the rotated tetrahedron, are not, and the 3-sphere and the
closed 3-ball themselves carry these triangulations; and in the Turaev–Viro state sum of an ideal
triangulation the factor of the vertices disappears.

Three more ideal triangulations by two tetrahedra follow, each with the number of its edges and
the number of edges of tetrahedra around each of them: the sister of the figure-eight knot
complement (two edges, six around each), a manifold of least volume with geodesic boundary of
genus two (one edge), and the complement of the unknot (two edges, one around the first and eleven
around the second).  A tetrahedron glued so that one edge returns to itself reversed is not an ideal
triangulation, though it has no vertices.
-/

namespace TuraevViro.IdealTriangulationSanity

open GluedTetrahedra GluedTetrahedraSanity

variable {M : Type*} [TopologicalSpace M]

/-- A choice of direction for every edge of a tetrahedron that the gluings respect shows that
no edge is glued to itself reversed. -/
theorem not_hasReversedEdge (T : GluedTetrahedra M) (g : T.Tet × Fin 4 × Fin 4 → Bool)
    (hg : ∀ x y, T.DirectedEdgeStep x y → g x = g y)
    (hswap : ∀ t b c, b ≠ c → g (t, b, c) ≠ g (t, c, b)) : ¬ T.HasReversedEdge := by
  rintro ⟨t, b, c, hbc, h⟩
  refine hswap t b c hbc ?_
  have key : ∀ x y, Relation.EqvGen T.DirectedEdgeStep x y → g x = g y := by
    intro x y hxy
    induction hxy with
    | rel _ _ h => exact hg _ _ h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ h

/-- No vertices. A triangulation without reversed edges is ideal exactly when it has no
vertices. -/
theorem isIdeal_iff_isEmpty_vertex (T : GluedTetrahedra M) (hT : ¬ T.HasReversedEdge) :
    T.IsIdeal ↔ IsEmpty T.Vertex := by
  rw [← not_nonempty_iff, nonempty_vertex_iff]
  unfold IsIdeal
  simp only [not_exists, not_not, hT, not_false_eq_true, and_true]

/-- Truncated tetrahedra. A triangulation without reversed edges is ideal exactly when, in each
of its tetrahedra, each of the four corners is cut away: the vertex `a` of the standard tetrahedron is not a point of the
truncated tetrahedron. -/
theorem isIdeal_iff_single_notMem (T : GluedTetrahedra M) (hT : ¬ T.HasReversedEdge) :
    T.IsIdeal ↔ ∀ (t : T.Tet) (a : Fin 4),
      (Pi.single a 1 : Fin 4 → ℝ) ∉ truncatedTetrahedron (T.ideal t) := by
  constructor
  · intro h t a
    exact single_not_mem_cell_of_ideal T (h.1 t a)
  · intro h
    refine ⟨fun t a => ?_, hT⟩
    by_contra hn
    exact h t a (single_mem_cell_of_not_ideal T hn)

/-- Example. The triangulation of the complement of the figure-eight knot by two tetrahedra is
ideal; it has two edges. -/
theorem isIdeal_figureEight : figureEight.IsIdeal ∧ Nat.card figureEight.Edge = 2 :=
  ⟨⟨fun _ _ => trivial, not_hasReversedEdge figureEight (fun x => decide (x ∈ ([(false, 0, 1), (false, 0, 2), (false, 0, 3), (false, 1, 2), (false, 3, 1), (false, 3, 2), (true, 0, 3), (true, 1, 0), (true, 1, 3), (true, 2, 0), (true, 2, 1), (true, 2, 3)] : List _))) (by
      unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel) (by decide +kernel)⟩, card_edge_figureEight⟩

/-- Example. The triangulation of the Gieseking manifold by one tetrahedron is ideal; all six
edges of the tetrahedron are glued to one edge; and its two gluing maps are even permutations of
the vertices, so that they glue the tetrahedron to itself keeping its orientation, where gluing
maps of an oriented manifold reverse it: the space is not orientable. -/
theorem isIdeal_gieseking :
    gieseking.IsIdeal ∧
      (∀ s : TetEdge, gieseking.edge () s = gieseking.edge () ⟨{0, 1}, rfl⟩) ∧
        ∀ f : Fin 2, Equiv.Perm.sign (giesekingPerm f) = 1 :=
  ⟨⟨fun _ _ => trivial, not_hasReversedEdge gieseking (fun x => decide (x ∈ ([((), 0, 1), ((), 0, 3), ((), 2, 0), ((), 2, 1), ((), 2, 3), ((), 3, 1)] : List _))) (by
      unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel) (by decide +kernel)⟩, edge_gieseking_eq, by decide⟩

/-- The doubled tetrahedron is ideal exactly when all four vertices are cut off. -/
theorem isIdeal_doubledTetrahedron_iff (I : Fin 4 → Prop) :
    (doubled I).IsIdeal ↔ ∀ a, I a :=
  ⟨fun h a => h.1 true a, fun h => ⟨fun _ a => h a,
    not_hasReversedEdge (doubled I) (fun x => decide (x.2.1 < x.2.2))
      (fun _ y ⟨_, _, _, _, hy⟩ => by subst hy; rfl)
      (fun _ b c hbc => show decide (b < c) ≠ decide (c < b) by revert b c; decide)⟩⟩

/-- Non-examples. The triangulation of the 3-sphere by two tetrahedra, which has four vertices,
is not ideal; nor is the triangulation of the closed ball by two tetrahedra with one vertex cut
off, a partially ideal triangulation with three vertices; nor is the rotated tetrahedron, with one
vertex. -/
theorem not_isIdeal :
    ¬ (doubled fun _ => False).IsIdeal ∧ ¬ (doubled fun a => a = 0).IsIdeal ∧
      ¬ rotated.IsIdeal :=
  ⟨fun h => h.1 true 0, fun h => absurd (show (1 : Fin 4) = 0 from h.1 true 1) (by decide),
    fun h => h.1 () 0⟩

/-- The 3-sphere: the unit sphere of the Euclidean space `ℝ⁴`. -/
abbrev ThreeSphere : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The closed 3-ball: the closed unit ball of the Euclidean space `ℝ³`. -/
abbrev ClosedThreeBall : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Degenerate case. The triangulation of the 3-sphere, a closed manifold, by two tetrahedra
glued along their whole boundaries is an ordinary triangulation with four vertices, not an ideal
one; and the triangulation of the closed 3-ball by the same two tetrahedra with one vertex cut
off, in which three vertices are left, is not ideal either. -/
theorem not_isIdeal_sphere_closedBall :
    (∃ T : GluedTetrahedra ThreeSphere,
      SameGluing (doubled fun _ => False) T ∧ Nat.card T.Vertex = 4 ∧ ¬ T.IsIdeal) ∧
    ∃ T : GluedTetrahedra ClosedThreeBall,
      SameGluing (doubled fun a => a = 0) T ∧ Nat.card T.Vertex = 3 ∧ ¬ T.IsIdeal := by
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  obtain ⟨e', -⟩ := exists_realization_doubled_homeomorph_closedBall
  exact ⟨⟨{ doubled fun _ => False with homeo := e }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
      card_vertex_doubled_of_forall_not, fun h => h.1 true 0⟩,
    { doubled fun a => a = 0 with homeo := e' }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
      card_vertex_doubled_eq_zero,
      fun h => absurd (show (1 : Fin 4) = 0 from h.1 true 1) (by decide)⟩

/-- The state sum. In the Turaev–Viro state sum of an ideal triangulation the factor
`η_r^(2|V|)` of the vertices is `1`: the state sum is the sum of the weights of the admissible
colourings. -/
theorem turaevViro_of_isIdeal {K : Type*} [Field K] (T : GluedTetrahedra M) (h : T.IsIdeal)
    (r : ℕ) (A : Kˣ) :
    T.turaevViro r A = ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c := by
  have : IsEmpty T.Vertex := (isIdeal_iff_isEmpty_vertex T h.2).1 h
  rw [turaevViro, Nat.card_of_isEmpty, pow_zero, one_mul]

/-! ### Telling the edges of a gluing apart -/

/-- Edges of tetrahedra listed so that each is glued to the next across a face, in one direction
or the other, all carry the same edge of the triangulation. -/
theorem edge_eq_of_isChain (T : GluedTetrahedra M) {l : List (T.Tet × TetEdge)}
    (hl : l.IsChain fun x y => T.EdgeStep x y ∨ T.EdgeStep y x) {x y : T.Tet × TetEdge}
    (hx : x ∈ l) (hy : y ∈ l) : T.edge x.1 x.2 = T.edge y.1 y.2 := by
  have key : ∀ l : List (T.Tet × TetEdge),
      (l.IsChain fun x y => T.EdgeStep x y ∨ T.EdgeStep y x) →
        ∀ a ∈ l, ∀ b ∈ l, (Quot.mk T.EdgeStep a : T.Edge) = Quot.mk T.EdgeStep b := by
    intro l
    induction l with
    | nil => intro _ a ha; cases ha
    | cons c l ih =>
      intro hc
      have hall : ∀ a ∈ c :: l, (Quot.mk T.EdgeStep a : T.Edge) = Quot.mk T.EdgeStep c := by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · rfl
        · cases l with
          | nil => cases ha
          | cons d l =>
            rw [List.isChain_cons_cons] at hc
            have hdc : (Quot.mk T.EdgeStep d : T.Edge) = Quot.mk T.EdgeStep c := by
              rcases hc.1 with h | h
              · exact (Quot.sound h).symm
              · exact Quot.sound h
            exact (ih hc.2 a ha d (List.mem_cons_self ..)).trans hdc
      intro a ha b hb
      exact (hall a ha).trans (hall b hb).symm
  exact key l hl x hx y hy

/-- Telling two edges of a triangulation apart: if the edges of tetrahedra in each of two lists
are glued each to the next, if every edge of a tetrahedron is in one of the two lists, and if no
gluing takes an edge of the first list out of it or into it, then two edges of tetrahedra carry
the same edge of the triangulation exactly when both or neither of them are in the first list. -/
theorem edge_eq_iff_of_isChain (T : GluedTetrahedra M) (la lb : List (T.Tet × TetEdge))
    (ha : la.IsChain fun x y => T.EdgeStep x y ∨ T.EdgeStep y x)
    (hb : lb.IsChain fun x y => T.EdgeStep x y ∨ T.EdgeStep y x)
    (hstep : ∀ x y, T.EdgeStep x y → (x ∈ la ↔ y ∈ la)) (hall : ∀ x, x ∈ la ∨ x ∈ lb)
    (x y : T.Tet × TetEdge) : T.edge x.1 x.2 = T.edge y.1 y.2 ↔ (x ∈ la ↔ y ∈ la) := by
  constructor
  · intro h
    exact QuotInvariant.iff_of_mk_eq (S := fun z => z ∈ la) hstep h
  · intro h
    by_cases hx : x ∈ la
    · exact edge_eq_of_isChain T ha hx (h.1 hx)
    · have hy : y ∉ la := fun hy => hx (h.2 hy)
      exact edge_eq_of_isChain T hb ((hall x).resolve_left hx) ((hall y).resolve_left hy)

/-- A triangulation in which two edges of tetrahedra carry the same edge exactly when both or
neither of them have a property, which some edge has and some edge has not, has two edges. -/
theorem card_edge_eq_two (T : GluedTetrahedra M) (S : T.Tet × TetEdge → Prop)
    (h : ∀ x y : T.Tet × TetEdge, T.edge x.1 x.2 = T.edge y.1 y.2 ↔ (S x ↔ S y))
    {a b : T.Tet × TetEdge} (ha : S a) (hb : ¬ S b) : Nat.card T.Edge = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨T.edge a.1 a.2, T.edge b.1 b.2, fun hab => hb (((h a b).1 hab).1 ha),
    Set.eq_univ_of_forall fun v => ?_⟩
  induction v using Quot.ind with
  | _ x =>
    by_cases hx : S x
    · exact Or.inl ((h x a).2 ⟨fun _ => ha, fun _ => hx⟩)
    · exact Or.inr ((h x b).2 ⟨fun hx' => absurd hx' hx, fun hb' => absurd hb' hb⟩)

/-! ### The sister of the figure-eight knot complement -/

/-- The gluing maps of the four faces of the triangulation of the figure-eight sister: the
transpositions of `2` and `3`, of `0` and `2`, of `1` and `3`, and of `0` and `1`. -/
def figureEightSisterPerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![0, 1, 3, 2], ![2, 1, 0, 3], ![0, 3, 2, 1], ![1, 0, 2, 3]] f
  invFun := ![![0, 1, 3, 2], ![2, 1, 0, 3], ![0, 3, 2, 1], ![1, 0, 2, 3]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The ideal triangulation of the sister of the figure-eight knot complement by two
tetrahedra, as a triangulation of the space that they glue: the side of the first tetrahedron
opposite to the vertex `f` is glued to the side of the second tetrahedron opposite to its vertex
`f`, by a transposition of two of the three vertices of the side, and all vertices are ideal. -/
abbrev figureEightSister :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) figureEightSisterPerm
      fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm := figureEightSisterPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The six edges of tetrahedra around the first edge of the figure-eight sister, in their order
around it. -/
def figureEightSisterFirst : List (Bool × TetEdge) :=
  [(false, ⟨{0, 1}, rfl⟩), (true, ⟨{0, 3}, rfl⟩), (false, ⟨{2, 3}, rfl⟩), (true, ⟨{2, 3}, rfl⟩),
    (false, ⟨{0, 3}, rfl⟩), (true, ⟨{0, 1}, rfl⟩)]

/-- The six edges of tetrahedra around the second edge of the figure-eight sister, in their order
around it. -/
def figureEightSisterSecond : List (Bool × TetEdge) :=
  [(false, ⟨{0, 2}, rfl⟩), (true, ⟨{0, 2}, rfl⟩), (false, ⟨{1, 2}, rfl⟩), (true, ⟨{1, 3}, rfl⟩),
    (false, ⟨{1, 3}, rfl⟩), (true, ⟨{1, 2}, rfl⟩)]

/-- The edges of the figure-eight sister: two edges of tetrahedra carry the same edge of the
triangulation exactly when both or neither of them are among the six of the first list. -/
theorem edge_figureEightSister_eq_iff (x y : Bool × TetEdge) :
    figureEightSister.edge x.1 x.2 = figureEightSister.edge y.1 y.2 ↔
      (x ∈ figureEightSisterFirst ↔ y ∈ figureEightSisterFirst) := by
  refine edge_eq_iff_of_isChain figureEightSister figureEightSisterFirst figureEightSisterSecond
    ?_ ?_ ?_ ?_ x y
  · unfold GluedTetrahedra.EdgeStep
    decide +kernel
  · unfold GluedTetrahedra.EdgeStep
    decide +kernel
  · unfold GluedTetrahedra.EdgeStep
    decide +kernel
  · decide +kernel

/-- Example. The triangulation of the sister of the figure-eight knot complement by two
tetrahedra is ideal; it has two edges, and six edges of the tetrahedra carry each of them. -/
theorem isIdeal_figureEightSister :
    figureEightSister.IsIdeal ∧ Nat.card figureEightSister.Edge = 2 ∧
      ∀ x : Bool × TetEdge, Nat.card {y : Bool × TetEdge //
        figureEightSister.edge y.1 y.2 = figureEightSister.edge x.1 x.2} = 6 := by
  refine ⟨⟨fun _ _ => trivial, not_hasReversedEdge figureEightSister (fun x => decide (x ∈ ([(false, 0, 1), (false, 0, 2), (false, 1, 3), (false, 2, 1), (false, 2, 3), (false, 3, 0), (true, 0, 3), (true, 1, 0), (true, 1, 2), (true, 2, 0), (true, 3, 1), (true, 3, 2)] : List _))) (by
      unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel) (by decide +kernel)⟩, card_edge_eq_two figureEightSister (· ∈ figureEightSisterFirst)
    edge_figureEightSister_eq_iff (a := (false, ⟨{0, 1}, rfl⟩)) (b := (false, ⟨{0, 2}, rfl⟩))
    (by decide) (by decide), fun x => ?_⟩
  simp only [edge_figureEightSister_eq_iff]
  rw [Nat.card_eq_fintype_card]
  revert x
  decide +kernel

/-! ### A manifold of least volume with geodesic boundary -/

/-- Example. The gluing of two tetrahedra with one edge, a triangulation of a hyperbolic manifold
of least volume whose geodesic boundary is a surface of genus two, is ideal: two tetrahedra, one
edge.  Edges minus faces plus tetrahedra is `1 - 4 + 2 = - 1`, the Euler characteristic of the
space, half that of its boundary: the boundary has Euler characteristic `- 2`, as a surface of
genus two has.  The four gluing maps, from the first tetrahedron to the second, are all even
permutations of the vertices: with the second tetrahedron oriented against its numbering every
one of them reverses the orientation, so the space is orientable. -/
theorem isIdeal_oneEdge :
    oneEdge.IsIdeal ∧ Fintype.card oneEdge.Tet = 2 ∧ Nat.card oneEdge.Edge = 1 ∧
      (Nat.card oneEdge.Edge : ℤ) - Fintype.card oneEdge.Face + Fintype.card oneEdge.Tet = -1 ∧
        ∀ f : Fin 4, Equiv.Perm.sign (oneEdgePerm f) = 1 :=
  ⟨⟨fun _ _ => trivial, not_hasReversedEdge oneEdge (fun x => decide (x ∈ ([(false, 0, 1), (false, 0, 2), (false, 0, 3), (false, 1, 2), (false, 1, 3), (false, 2, 3), (true, 1, 0), (true, 1, 2), (true, 1, 3), (true, 2, 0), (true, 2, 3), (true, 3, 0)] : List _))) (by
      unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel) (by decide +kernel)⟩, rfl, card_edge_oneEdge, euler_oneEdge.2.2, by decide⟩

/-! ### The complement of the unknot -/

/-- The gluing maps of the four faces of the triangulation of the complement of the unknot: the
identity, the rotation `0 ↦ 2 ↦ 3 ↦ 0`, the transposition of `2` and `3`, and the rotation
`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`. -/
def unknotComplementPerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![0, 1, 2, 3], ![2, 1, 3, 0], ![0, 1, 3, 2], ![1, 2, 3, 0]] f
  invFun := ![![0, 1, 2, 3], ![3, 1, 0, 2], ![0, 1, 3, 2], ![3, 0, 1, 2]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of the four faces of the triangulation of the complement of the unknot: the sides
of the first tetrahedron opposite to `0` and to `1` are glued to the sides of the second
tetrahedron opposite to `0` and to `1`; in the first tetrahedron the side opposite to `2` is
glued to the side opposite to `3`, and so it is in the second. -/
def unknotComplementSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := match p with
    | (0, b) => (b, 0)
    | (1, b) => (b, 1)
    | (2, b) => (false, if b then 3 else 2)
    | (3, b) => (true, if b then 3 else 2)
  invFun q := match q with
    | (b, 0) => (0, b)
    | (b, 1) => (1, b)
    | (false, 2) => (2, false)
    | (false, 3) => (2, true)
    | (true, 2) => (3, false)
    | (true, 3) => (3, true)
  left_inv := by decide
  right_inv := by decide

/-- An ideal triangulation of the complement of the unknot in the 3-sphere, an open solid torus,
by two tetrahedra, as a triangulation of the space that they glue.  The first tetrahedron is
folded about its edge `0 1`: its side opposite to `2` is glued to its side opposite to `3` by the
transposition of `2` and `3`.  Its other two sides are glued to two sides of the second
tetrahedron, whose remaining two sides are glued to each other, and all vertices are ideal. -/
abbrev unknotComplement :
    GluedTetrahedra (GluedSpace unknotComplementSide unknotComplementPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := unknotComplementSide
  perm := unknotComplementPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The eleven edges of tetrahedra other than the edge `0 1` of the first tetrahedron, in their
order around the edge of the triangulation of the complement of the unknot that they carry. -/
def unknotComplementLong : List (Bool × TetEdge) :=
  [(false, ⟨{0, 2}, rfl⟩), (true, ⟨{2, 3}, rfl⟩), (false, ⟨{2, 3}, rfl⟩), (true, ⟨{0, 3}, rfl⟩),
    (true, ⟨{0, 1}, rfl⟩), (true, ⟨{1, 2}, rfl⟩), (false, ⟨{1, 2}, rfl⟩), (false, ⟨{1, 3}, rfl⟩),
    (true, ⟨{1, 3}, rfl⟩), (true, ⟨{0, 2}, rfl⟩), (false, ⟨{0, 3}, rfl⟩)]

/-- The edges of the triangulation of the complement of the unknot: two edges of tetrahedra
carry the same edge of the triangulation exactly when both or neither of them are among the
eleven other than the edge `0 1` of the first tetrahedron. -/
theorem edge_unknotComplement_eq_iff (x y : Bool × TetEdge) :
    unknotComplement.edge x.1 x.2 = unknotComplement.edge y.1 y.2 ↔
      (x ∈ unknotComplementLong ↔ y ∈ unknotComplementLong) := by
  refine edge_eq_iff_of_isChain unknotComplement unknotComplementLong [(false, ⟨{0, 1}, rfl⟩)]
    ?_ (List.isChain_singleton _) ?_ ?_ x y
  · unfold GluedTetrahedra.EdgeStep
    decide +kernel
  · unfold GluedTetrahedra.EdgeStep
    decide +kernel
  · decide +kernel

/-- Example. The triangulation of the complement of the unknot by two tetrahedra is ideal; it
has two edges, one carried by the edge `0 1` of the first tetrahedron alone, about which that
tetrahedron is folded, and one carried by the other eleven edges of the tetrahedra. -/
theorem isIdeal_unknotComplement :
    unknotComplement.IsIdeal ∧ Nat.card unknotComplement.Edge = 2 ∧
      ∀ x : Bool × TetEdge, Nat.card {y : Bool × TetEdge //
        unknotComplement.edge y.1 y.2 = unknotComplement.edge x.1 x.2} =
          if x = (false, ⟨{0, 1}, rfl⟩) then 1 else 11 := by
  refine ⟨⟨fun _ _ => trivial, not_hasReversedEdge unknotComplement (fun x => decide (x ∈ ([(false, 0, 1), (false, 0, 2), (false, 0, 3), (false, 1, 2), (false, 1, 3), (false, 2, 3), (true, 0, 1), (true, 1, 2), (true, 1, 3), (true, 2, 0), (true, 2, 3), (true, 3, 0)] : List _))) (by
      unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel) (by decide +kernel)⟩, card_edge_eq_two unknotComplement (· ∈ unknotComplementLong)
    edge_unknotComplement_eq_iff (a := (true, ⟨{0, 1}, rfl⟩)) (b := (false, ⟨{0, 1}, rfl⟩))
    (by decide) (by decide), fun x => ?_⟩
  simp only [edge_unknotComplement_eq_iff]
  rw [Nat.card_eq_fintype_card]
  revert x
  decide +kernel

/-! ### A reversed edge -/

/-- The gluing maps of the two faces of the folded tetrahedron: `0 ↦ 1, 1 ↦ 0, 2 ↦ 3, 3 ↦ 2` and
the transposition of `0` and `1`. -/
def foldedPerm (f : Fin 2) : Equiv.Perm (Fin 4) where
  toFun := ![![1, 0, 3, 2], ![1, 0, 2, 3]] f
  invFun := ![![1, 0, 3, 2], ![1, 0, 2, 3]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of the two faces of the folded tetrahedron: those opposite to `2` and `3`, and
those opposite to `0` and `1`. -/
def foldedSide : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), match p with
    | (0, false) => 2
    | (0, true) => 3
    | (1, false) => 0
    | (1, true) => 1)
  invFun q := match q.2 with
    | 2 => (0, false)
    | 3 => (0, true)
    | 0 => (1, false)
    | 1 => (1, true)
  left_inv := by decide
  right_inv := by decide

/-- The folded tetrahedron, all of whose vertices are cut off: the first gluing takes the edge
`0 1` to itself and exchanges its ends. -/
abbrev folded :
    GluedTetrahedra (GluedSpace foldedSide foldedPerm fun _ _ => True) where
  Tet := Unit
  Face := Fin 2
  side := foldedSide
  perm := foldedPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Non-example. A tetrahedron with all four vertices cut off, glued so that an edge is glued to
itself with its ends exchanged, is not an ideal triangulation although it has no vertices: at the
midpoint of that edge the space is not a 3-manifold. -/
theorem not_isIdeal_folded : IsEmpty folded.Vertex ∧ ¬ folded.IsIdeal :=
  ⟨⟨fun v => Quot.inductionOn v fun x => x.2 trivial⟩,
    fun h => h.2 ⟨(), 0, 1, by decide,
      Relation.EqvGen.rel _ _ ⟨0, rfl, by decide, by decide, by decide⟩⟩⟩

/-- The side opposite to `3` is glued by the transposition of `0` and `1`, the others by `1`. -/
def twistedPerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 0, 2, 3]] f
  invFun := ![![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 0, 2, 3]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- Two tetrahedra glued along their boundaries, one side by a transposition. -/
abbrev twisted : GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) twistedPerm
    fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm := twistedPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- Non-example. An edge may be reversed only after two gluings: the triangulation by two tetrahedra
glued along their boundaries, one side by a transposition, is not ideal. -/
theorem not_isIdeal_twisted : ¬ twisted.IsIdeal := fun h =>
  h.2 ⟨true, 0, 1, by decide, .trans _ (false, 0, 1) _
    (.symm _ _ (.rel _ _ ⟨2, rfl, by decide, by decide, by decide⟩))
    (.rel _ _ ⟨3, rfl, by decide, by decide, by decide⟩)⟩

/-- No single gluing reverses an edge of that triangulation. -/
theorem twisted_no_one_step : ¬ ∃ (t : twisted.Tet) (b c : Fin 4), b ≠ c ∧
    twisted.DirectedEdgeStep (t, b, c) (t, c, b) := by
  unfold GluedTetrahedra.DirectedEdgeStep
  decide +kernel

end TuraevViro.IdealTriangulationSanity
