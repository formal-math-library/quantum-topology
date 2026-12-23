import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# Closed Jacobi diagrams

The Wilson loop is the skeleton consisting of a single oriented circle. A Jacobi diagram on it is
closed when no component of its dashed graph misses the loop. We set up the vocabulary of the
chapter of Chmutov–Duzhin–Mostovoy on closed diagrams. Vertices, the internal graph, connectedness
and the relations AS and IHX come first; wherever the loop is not needed, they are stated over any
skeleton and any set of labels. The graded space of closed diagrams modulo STU comes last.

* `JacobiDiagram.legs` and `JacobiDiagram.internalVertices` are the two kinds of vertices.
* `JacobiDiagram.internalGraph` is what remains without the loop, and
  `JacobiDiagram.HasOneComponent` says that a diagram is connected.
* `JacobiDiagram.asRelators`, `JacobiDiagram.ihxRelators` and `JacobiDiagram.planarIHXRelators`
  are the relators of AS and of two forms of IHX.
* `ClosedJacobiSpace` is the quotient by STU, with classes `ClosedJacobiSpace.mk` and homogeneous
  parts `ClosedJacobiSpace.gradedPart`.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {Sk : TangleSkeleton} {Lab : Type*}

section DashedGraph

variable (K : JacobiDiagram Sk Lab)

/-! ### External and internal vertices -/

/-- The external vertices, or legs, of a diagram. These are the univalent vertices of the dashed
graph, and each is recorded as the unique half-edge ending at it. For a closed diagram they are
exactly the vertices lying on the Wilson loop.

See more: cdm-vassiliev-book p.130
See more: cdm-vassiliev-book p.130
Convention: a label set is allowed beside the skeleton, and then the labelled univalent vertices are legs too. -/
def legs : Finset (HalfEdge Sk Lab) :=
  K.ends.filter fun h => !h.isInner

/-- The trivalent vertices of a diagram, which are its internal ones: they lie off the skeleton.

See more: cdm-vassiliev-book p.130
See more: cdm-vassiliev-book p.130 -/
def internalVertices : Set ℕ :=
  {v | HalfEdge.inner v 0 ∈ K.ends}

/-! ### Connectedness and deletion of the loop -/

/-- Adjacency of half-edges in the dashed graph: the two are halves of the same edge, or they meet
in a trivalent vertex. Arcs of the skeleton do not count. -/
def Adj (h h' : HalfEdge Sk Lab) : Prop :=
  h' = K.pair h ∨ ∃ v s t, h = .inner v s ∧ h' = .inner v t

/-- The set of components of the dashed graph. A component is given by its half-edges, namely all
those reachable from some half-edge that the diagram uses. -/
def components : Set (Set (HalfEdge Sk Lab)) :=
  {T | ∃ h ∈ K.ends, T = {h' | Relation.ReflTransGen K.Adj h h'}}

/-- The dashed graph has exactly one component. The components of a closed diagram correspond to
those of its internal graph, so for closed diagrams this is connectedness as the source
defines it.

See more: cdm-vassiliev-book p.137
See more: cdm-vassiliev-book p.137
Convention: the diagram without dashed graph is not connected, and the skeleton and label set are arbitrary. -/
def HasOneComponent : Prop :=
  K.components.ncard = 1

end DashedGraph

/-- Transport of a diagram along a bijection between the names of half-edges, where the bijection
is required to fix the names at trivalent vertices. -/
def rename {Sk' : TangleSkeleton} {Lab' : Type*}
    (φ : HalfEdge Sk Lab ≃ HalfEdge Sk' Lab')
    (hφ : ∀ m s, φ (.inner m s) = .inner m s)
    (K : JacobiDiagram Sk Lab) :
    JacobiDiagram Sk' Lab' where
  ends := K.ends.map φ.toEmbedding
  pair h := φ (K.pair (φ.symm h))
  pair_pair h :=
    calc φ (K.pair (φ.symm (φ (K.pair (φ.symm h)))))
      _ = φ (K.pair (K.pair (φ.symm h))) := by rw [φ.symm_apply_apply]
      _ = φ (φ.symm h) := congrArg φ (K.pair_pair _)
      _ = h := φ.apply_symm_apply h
  pair_eq_self h := by
    have key := K.pair_eq_self (φ.symm h)
    simp only [Equiv.eq_symm_apply] at key
    simpa only [Finset.mem_map_equiv] using key
  inner_mem v s t := by
    have back : ∀ r, φ.symm (.inner v r) = .inner v r :=
      fun r => φ.symm_apply_eq.2 (hφ v r).symm
    simpa only [Finset.mem_map_equiv, back] using K.inner_mem v s t

/-- The change of names that deletes the Wilson loop. The point numbered `t` on the loop becomes
the univalent vertex numbered `t` of a diagram with empty skeleton; names at trivalent vertices
are unchanged.

See more: cdm-vassiliev-book p.137
See more: cdm-vassiliev-book p.137
Convention: all univalent vertices of the internal graph carry one label, the point of `Unit`. -/
def loopLegEquiv :
    Equiv (HalfEdge (TangleSkeleton.twist 0 |>.withCircles 1) Empty)
      (HalfEdge (TangleSkeleton.twist 0) Unit) where
  toFun
    | .inner v s => .inner v s
    | .foot _ t => .leg () t
    | .leg y _ => y.elim
  invFun
    | .inner v s => .inner v s
    | .leg _ t => .foot (.inl ⟨0, Nat.one_pos⟩) t
    | .foot q _ => q.elim Fin.elim0 Fin.elim0
  left_inv
    | .inner _ _ => rfl
    | .foot (.inl ⟨r, hr⟩) _ => by
      obtain rfl : r = 0 := Nat.lt_one_iff.1 hr
      rfl
    | .foot (.inr r) _ => Fin.elim0 r
    | .leg y _ => y.elim
  right_inv
    | .inner _ _ => rfl
    | .leg _ _ => rfl
    | .foot q _ => q.elim Fin.elim0 Fin.elim0

/-- The internal graph of a diagram on the Wilson loop. One removes the loop and keeps the points
that lay on it as univalent vertices.

See more: cdm-vassiliev-book p.137
See more: cdm-vassiliev-book p.137 -/
def internalGraph
    (K : JacobiDiagram (TangleSkeleton.twist 0 |>.withCircles 1) Empty) :
    JacobiDiagram (TangleSkeleton.twist 0) Unit :=
  JacobiDiagram.rename loopLegEquiv (fun _ _ => rfl) K

/-! ### The relations AS and IHX -/

section Relators

variable (k : Type*) [CommRing k]

/-- The relators of antisymmetry: all sums `D + D'` in which `D'` arises from `D` by reversing the
cyclic order at a single internal vertex.

See more: cdm-vassiliev-book p.130
See more: cdm-vassiliev-book p.130
Convention: coefficients are taken in a commutative ring. -/
def asRelators :
    Set (JacobiDiagram Sk Lab →₀ k) :=
  {r | ∃ D D', IsAS D D' ∧ r = .single D 1 + .single D' 1}

/-- The IHX relators, written symmetrically. Fix an inner edge and one of the four outer half-edges
around it; rotating the other three cyclically gives three diagrams (`JacobiDiagram.IsIHX`), and
the relator is their sum. Modulo AS it expresses `I = H - X`.

See more: cdm-vassiliev-book p.131
See more: cdm-vassiliev-book p.132
See more: cdm-vassiliev-book p.131
See more: cdm-vassiliev-book p.132
Convention: coefficients are taken in a commutative ring. -/
def ihxRelators :
    Set (JacobiDiagram Sk Lab →₀ k) :=
  {r | ∃ D D' D'', IsIHX D D' D'' ∧ r = .single D 1 + .single D' 1 + .single D'' 1}

open Classical in
/-- Three diagrams that look like the letters I, H and X in the plane, all vertices being ordered
counterclockwise. The middle edge of the first is vertical, with `inner p 0` at its bottom and
`inner q 0` at its top. Going counterclockwise from that edge, the lower vertex has `inner p 1`
towards the lower left end and `inner p 2` towards the lower right end, while the upper vertex has
`inner q 1` towards the upper right end and `inner q 2` towards the upper left end. The vertices
of the second join upper left with lower left, and lower right with upper right. Those of the third
join upper right with lower left, and lower right with upper left. -/
def IsPlanarIHX
    (DI DH DX : JacobiDiagram Sk Lab) : Prop :=
  ∃ p q, p ≠ q ∧
    DI.pair (.inner p 0) = .inner q 0 ∧
    IsRelabel
      (Equiv.swap (.inner p 1) (.inner p 2) *
        Equiv.swap (.inner p 2) (.inner q 1) *
        Equiv.swap (.inner q 1) (.inner q 2))
      DI DH ∧
    IsRelabel
      (Equiv.swap (.inner p 1) (.inner p 2) *
        Equiv.swap (.inner p 2) (.inner q 1))
      DI DX

/-- The IHX relators read off from the planar pictures, that is, the combinations `I - H + X`.

See more: cdm-vassiliev-book p.131
See more: cdm-vassiliev-book p.132
See more: cdm-vassiliev-book p.131
Convention: coefficients are taken in a commutative ring. -/
def planarIHXRelators :
    Set (JacobiDiagram Sk Lab →₀ k) :=
  {r | ∃ DI DH DX, IsPlanarIHX DI DH DX ∧ r = .single DI 1 - .single DH 1 + .single DX 1}

end Relators

end JacobiDiagram

namespace LinearChordDiagram

variable (c : LinearChordDiagram)

/-- The closed Jacobi diagram of a chord diagram with `n` chords. It has no internal vertices, and
the chords end at the points `0, …, 2n - 1` of the Wilson loop. -/
def toClosed : NamedChineseCharacterDiagram :=
  ⟨c.toJacobiDiagram (.inl ⟨0, Nat.one_pos⟩), fun h mem => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 mem
    refine ⟨_, ?_, .refl⟩
    rfl⟩

/-- How many pairs of chords of the diagram cross each other. -/
def crossingNumber : ℕ :=
  ((Finset.range (2 * c.degree) ×ˢ Finset.range (2 * c.degree)).filter fun st =>
    st.1 < st.2 ∧ st.2 < c.pair st.1 ∧ c.pair st.1 < c.pair st.2).card

end LinearChordDiagram

section ClosedSpace

variable (k : Type*) [CommRing k]

/-- The space `C` spanned by closed diagrams up to isomorphism, subject to the STU relation: each
STU triple contributes the relator `S - T + U`. The two edges that replace the internal vertex of
`S` are uncrossed in `T` and crossed in `U`.

See more: cdm-vassiliev-book p.128
See more: cdm-vassiliev-book p.129
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128
See more: cdm-vassiliev-book p.129
Convention: all degrees are taken in one quotient, of which `ClosedJacobiSpace.gradedPart` gives the homogeneous parts, and coefficients are in a commutative ring. -/
abbrev ClosedJacobiSpace : Type _ :=
  (NamedChineseCharacterDiagram →₀ k) ⧸
    Submodule.span k {r : NamedChineseCharacterDiagram →₀ k |
      JacobiDiagram.Relator k false (r.mapDomain Subtype.val)}

namespace ClosedJacobiSpace

/-- The element of `C` that a closed diagram represents.

See more: cdm-vassiliev-book p.128
See more: cdm-vassiliev-book p.129
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128 -/
def mk (K : NamedChineseCharacterDiagram) :
    ClosedJacobiSpace k :=
  Submodule.Quotient.mk (Finsupp.single K 1)

/-- The homogeneous part `C_n`: the span of the classes of all diagrams of degree `n`, where the
degree is half of the number of vertices.

See more: cdm-vassiliev-book p.128
See more: cdm-vassiliev-book p.129
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128 -/
def gradedPart (d : ℕ) :
    Submodule k (ClosedJacobiSpace k) :=
  Submodule.span k
    (Set.range fun K : {K : NamedChineseCharacterDiagram // K.1.degree = d} => mk k K.1)

end ClosedJacobiSpace

end ClosedSpace
