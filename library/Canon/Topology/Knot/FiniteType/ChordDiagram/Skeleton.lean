import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Topology.Knot.FiniteType.JacobiDiagram
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

noncomputable section

open Set unitInterval Real

/-- `f` runs positively through a sub-arc of a component: on a circle a proper one (`θ` rises by
less than `2π`), on an interval any sub-arc, possibly the whole component.
A device of the library: `IsSkeletonSTU` uses it for the arc of `X` between the two feet of STU.
See more: le-murakami-ohtsuki, Figure 1 (§1.1).
Catalogue: qt-def-as-ihx-and-stu-relations-for-chord-jacobi-diagrams. -/
def TangleSkeleton.IsOrientedArc (X : TangleSkeleton) (f : I → X.Point) : Prop :=
  (∃ (i : Fin X.circles) (θ : I → ℝ), Continuous θ ∧ StrictMono θ ∧ θ 1 < θ 0 + 2 * π ∧
      ∀ t, f t = .inl (i, Circle.exp (θ t))) ∨
    ∃ (j : Fin X.arcs) (s : I → I), Continuous s ∧ StrictMono s ∧ ∀ t, f t = .inr (j, s t)

namespace UniTrivalentGraph

variable {α : Type*} (R : Type*) [CommRing R] {X : TangleSkeleton} (Y : Type*)

variable (X) in
/-- `D` is a Jacobi diagram with support `X`: each univalent vertex sits at a point of `X` (distinct
vertices at distinct points, `foot_injective`), and that point is no end of an arc.
Convention: univalent vertices lie in the interior of `X`, not on `∂X` (the end points of a tangle), as is standard for A(X): diagrams can then be glued end to end; without arcs this restricts nothing.
See more: le-murakami-ohtsuki, §1.1, unnumbered.
See more: ohtsuki-problems-invariants, p. 398, prose.
Catalogue: qt-def-chord-diagram-jacobi-diagram-with-support-x. -/
def IsOnSkeleton (D : UniTrivalentGraph X.Point) : Prop :=
  (∀ h, D.rot h = h → D.foot h ≠ none) ∧
    ∀ h j, D.foot h ≠ some (.inr (j, 0)) ∧ D.foot h ≠ some (.inr (j, 1))

variable (X) in
/-- The Jacobi diagrams with support `X` of degree `k`: representatives, the degree-`k` slice, the
degree being half the number of vertices (`UniTrivalentGraph.two_mul_degree_eq_card_rotOrbits`).
As in `IsOnSkeleton`, feet lie in the interior of `X`. Equality of diagrams is `SkeletonClass`.
See more: le-murakami-ohtsuki, §1.1, unnumbered.
See more: ohtsuki-problems-invariants, p. 398, prose.
Catalogue: qt-def-chord-diagram-jacobi-diagram-with-support-x. -/
abbrev SkeletonGenerator (k : ℕ) : Type 1 :=
  {D : UniTrivalentGraph X.Point // D.IsOnSkeleton X ∧ D.degree = k}

variable (X) in
/-- The Jacobi diagrams with support `X` of degree `k` (half the number of vertices), up to renaming
half-edges (keeping edges and cyclic orders) and moving the feet by a homeomorphism of `X` that
keeps every component and its orientation. `Σ k, SkeletonClass X k` is the set of all of them.
Two representatives have the same class exactly when so related (`SkeletonClass.mk_eq_iff`).
Convention: univalent vertices lie in the interior of `X`, not on `∂X` (the end points of a tangle), as is standard for A(X): diagrams can then be glued end to end; without arcs this restricts nothing.
See more: le-murakami-ohtsuki, §1.1, unnumbered.
See more: ohtsuki-problems-invariants, p. 398, prose.
Catalogue: qt-def-chord-diagram-jacobi-diagram-with-support-x. -/
def SkeletonClass (k : ℕ) : Type 1 :=
  Quot fun D D' : SkeletonGenerator X k => ∃ (e : D.1.HalfEdge ≃ D'.1.HalfEdge) (φ : X.Reparam),
    ∀ h, D'.1.pair (e h) = e (D.1.pair h) ∧ D'.1.rot (e h) = e (D.1.rot h) ∧
      D'.1.foot (e h) = (D.1.foot h).map φ.toFun

/-- The Jacobi diagram with support `X` that the representative `D` stands for: its class in
`SkeletonClass X k`. -/
def SkeletonClass.mk {k : ℕ} (D : SkeletonGenerator X k) : SkeletonClass X k :=
  Quot.mk _ D

variable (X) in
/-- `D` is a chord diagram with support `X`: no trivalent vertices, disjoint chords off `∂X`.
This is a predicate on representatives, invariant under the equality of diagrams
(`IsChordDiagram.of_rel`); the type of their classes is `ChordClass X k`.
Convention: a diagram is given by any representative, as usual; the property is invariant under the homeomorphisms of `X` that identify diagrams (`IsChordDiagram.of_rel`), so it is one of the diagram, a class in `SkeletonClass`.
See more: le-murakami-universal-vk, §1, unnumbered.
See more: cdm-vassiliev-book, §5.10.1, Definition, unnumbered.
See more: chmutov-duzhin-kontsevich-integral, §2.1, unnumbered (prose).
Catalogue: qt-def-chord-diagram-with-a-tangle-skeleton. -/
def IsChordDiagram (D : UniTrivalentGraph X.Point) : Prop :=
  D.IsOnSkeleton X ∧ ∀ h, D.rot h = h

variable (X) in
/-- The chord diagrams with support `X` of degree `k` (`k` chords), as classes: the elements of
`SkeletonClass X k` with a representative that is a chord diagram (`IsChordDiagram`); by
`IsChordDiagram.of_rel` every representative of such a class is then one. As in `SkeletonClass`,
feet lie in the interior of `X` and are pairwise distinct.
See more: le-murakami-universal-vk, §1, unnumbered.
See more: cdm-vassiliev-book, §5.10.1, Definition, unnumbered.
See more: chmutov-duzhin-kontsevich-integral, §2.1, unnumbered (prose).
Catalogue: qt-def-chord-diagram-with-a-tangle-skeleton. -/
abbrev ChordClass (k : ℕ) : Type 1 :=
  {c : SkeletonClass X k // ∃ D : SkeletonGenerator X k, Quot.mk _ D = c ∧ IsChordDiagram X D.1}

/-- The half-edge `h` is left when the univalent vertices of `D` are shaved off, each with the edge at
it, until there are none: `h` lies in a set of edges without a univalent vertex. -/
def IsShaved (D : UniTrivalentGraph α) (h : D.HalfEdge) : Prop :=
  ∃ S : Set D.HalfEdge, h ∈ S ∧ ∀ x ∈ S, D.pair x ∈ S ∧
    ∃ y ∈ S, y ≠ x ∧ (y = D.rot x ∨ y = D.rot (D.rot x))

/-- The half-edges of the skeleton of the Jacobi diagram `D`.  The skeleton is the regular trivalent
graph that remains of `D` when its univalent vertices are shaved off: its vertices are those where all
three edges are left, and a vertex that has lost an edge is an inner point of an edge of the skeleton.
The edges are the elements of `SkeletonEdge`; each has two ends or none, and one without ends is a
circle.  So every wheel has the same skeleton, a circle, which has no half-edges.

Where two univalent vertices are joined to one vertex, the shaving makes a new univalent vertex, which
is shaved off as well; the skeleton of a tree is empty.
See more: chmutov-duzhin-kontsevich-integral, §6.2, unnumbered.
Catalogue: qt-def-skeleton-of-a-jacobi-diagram. -/
def SkeletonHalfEdge (D : UniTrivalentGraph α) : Type :=
  {h : D.HalfEdge // D.IsShaved h ∧ D.IsShaved (D.rot h) ∧ D.IsShaved (D.rot (D.rot h))}

/-- The cyclic orders at the vertices of the skeleton: those of `D`.
See more: chmutov-duzhin-kontsevich-integral, §6.2, unnumbered.
Catalogue: qt-def-skeleton-of-a-jacobi-diagram. -/
def skeletonNext (D : UniTrivalentGraph α) (h : D.SkeletonHalfEdge) : D.SkeletonHalfEdge :=
  ⟨D.rot h.1, h.2.2.1, h.2.2.2, by rw [D.rot_rot_rot]; exact h.2.1⟩

/-- The edges of the skeleton: the edges of `D` that are left, where two edges that meet at a vertex
which has lost its third edge are parts of one edge of the skeleton.
See more: chmutov-duzhin-kontsevich-integral, §6.2, unnumbered.
Catalogue: qt-def-skeleton-of-a-jacobi-diagram. -/
def SkeletonEdge (D : UniTrivalentGraph α) : Type :=
  Quot fun x y : {h : D.HalfEdge // D.IsShaved h} =>
    y.1 = D.pair x.1 ∨ y.1 = D.rot x.1 ∧ ¬ D.IsShaved (D.rot y.1)

/-- The edge of the skeleton to which a half-edge of the skeleton belongs. -/
def skeletonEdge (D : UniTrivalentGraph α) (h : D.SkeletonHalfEdge) : D.SkeletonEdge :=
  Quot.mk _ ⟨h.1, h.2.1⟩

/-- The AS (`D + D'`) and IHX (`I + H + X`) relators among images `c D` of graphs `g D`. AS is
`D + asMove D`; IHX is the cyclic (Jacobi) sum `G₀ + ihxMove u + ihxMove² u`; STU lives in
`IsSkeletonSTU` and `skeletonRelations`. Not proved here: for the drawn I with `u` the end of its middle edge at the upper vertex and `rot`
the next edge of the cyclic order, `ihxMove u` is the drawn X with the cyclic order reversed at
both of its vertices, and the second iterate is the drawn H with the cyclic order reversed at
the vertex of `pair u`; with AS the sum is then `I - H + X`.
See more: le-murakami-ohtsuki, Figure 1 (§1.1).
Catalogue: qt-def-as-ihx-and-stu-relations-for-chord-jacobi-diagrams. -/
def asIHXRelators {G M : Type*} [Add M] (g : G → UniTrivalentGraph α) (c : G → M) : Set M :=
  {x | ∃ D : Fin 3 → G, let G₀ := g (D 0)
    (∃ h, G₀.rot h ≠ h ∧ g (D 1) = G₀.asMove h ∧ x = c (D 0) + c (D 1)) ∨
    ∃ u, G₀.rot u ≠ u ∧ G₀.rot (G₀.pair u) ≠ G₀.pair u ∧ G₀.pair u ≠ G₀.rot u ∧
      G₀.pair u ≠ G₀.rot (G₀.rot u) ∧ g (D 1) = G₀.ihxMove u ∧
      g (D 2) = (G₀.ihxMove u).ihxMove u ∧ x = c (D 0) + c (D 1) + c (D 2)}

/-- STU on `X`, `S = T - U`: the leg `h₀` of `S` at `f 0` joins a trivalent vertex, the oriented
arc `f` meets no other foot. In `T` the half-edge `rot (pair h₀)` sits at the later point `f 1`
and `rot² (pair h₀)` at `f 0`; `U` is the reverse. Here `rot` is the next edge of the cyclic
order at a vertex. If the leg is `f` and the cyclic order at its trivalent vertex is `(f, b, a)`,
then `b` is the edge at `rot (pair h₀)` and `a` the edge at `rot² (pair h₀)`: in `T` the edge
`a` comes before `b` along the orientation of `X`, in `U` the edge `b` comes before `a`.
See more: le-murakami-ohtsuki, Figure 1 (§1.1).
Catalogue: qt-def-as-ihx-and-stu-relations-for-chord-jacobi-diagrams. -/
def IsSkeletonSTU (S T U : UniTrivalentGraph X.Point) : Prop :=
  ∃ (h₀ : S.HalfEdge) (f : I → X.Point), X.IsOrientedArc f ∧ S.foot h₀ = some (f 0) ∧
    S.rot (S.pair h₀) ≠ S.pair h₀ ∧ (∀ h p, S.foot h = some p → p ∈ range f → h = h₀) ∧
    S.IsSTUResolution T h₀ (f 0) (f 1) ∧ S.IsSTUResolution U h₀ (f 1) (f 0)

variable (X)

/-- The AS, IHX and STU (`S - T + U`) relators among Jacobi diagrams with support `X`.
The ring `R` replaces `ℂ`; AS is as drawn (twisted = - untwisted).
In STU, `T` has `rot (pair h₀)` at the later point: for the cyclic order `(f, b, a)` at the
vertex of the leg `f`, the edge `a` comes before `b` along `X` in `T` (see `IsSkeletonSTU`).
See more: le-murakami-ohtsuki, Figure 1 (§1.1).
Catalogue: qt-def-as-ihx-and-stu-relations-for-chord-jacobi-diagrams. -/
def skeletonRelations : Set ((Σ k, SkeletonClass X k) →₀ R) :=
  asIHXRelators (fun D : Σ k, SkeletonGenerator X k => D.2.1)
      (fun D => .single ⟨D.1, Quot.mk _ D.2⟩ 1) ∪
    {x | ∃ (k : ℕ) (S T U : SkeletonGenerator X k), IsSkeletonSTU S.1 T.1 U.1 ∧
      x = .single ⟨k, Quot.mk _ S⟩ 1 - .single ⟨k, Quot.mk _ T⟩ 1 + .single ⟨k, Quot.mk _ U⟩ 1}

/-- `A(X; R)`: Jacobi diagrams with support `X` modulo AS, IHX and STU; the ring `R` replaces `ℂ`.
The STU relator is `S - T + U` with `T` and `U` as in `IsSkeletonSTU`; feet lie in the interior
of `X`, as in `IsOnSkeleton`. No degree completion is taken.
See more: le-murakami-ohtsuki, §1.1, unnumbered.
Catalogue: qt-def-degree-completed-space-of-chord-diagrams. -/
abbrev SkeletonJacobiModule : Type _ :=
  ((Σ k, SkeletonClass X k) →₀ R) ⧸ Submodule.span R (skeletonRelations R X)


end UniTrivalentGraph

/-- `D` has support the points `0, …, m - 1`: exactly one leg at each point `i` (on the empty
skeleton every univalent vertex is a leg). Such a `D` is a generator of
`JacobiSpace R (.twist 0) (Fin m)` (auxiliary, wider than B(m)). LMO's `A(m)`, the span of the
classes of such diagrams in `JacobiSpace R (.twist 0) (Fin m)`, is not declared here, nor is
`A(m)tree`. The predicate is on labelled representatives.
See more: le-murakami-ohtsuki, §2.1, unnumbered.
Catalogue: qt-def-jacobi-diagram-with-a-given-skeleton-support. -/
def JacobiDiagram.IsOnPoints {m : ℕ} (D : JacobiDiagram (.twist 0) (Fin m)) : Prop :=
  ∀ i, ∃! n, JacobiDiagram.HalfEdge.leg i n ∈ D.ends
