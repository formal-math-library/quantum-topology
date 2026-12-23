import Canon.Topology.Knot.Clasper.AFiltration

noncomputable section

open Set

/-- A `Λ`-labelled uni-trivalent graph on `∅` with a total order on its legs (univalent vertices):
`v < w` when `rank v < rank w`, `rank` injective on legs (only the order enters the relations).
See more: habiro-claspers, §8.5, p. 78, Figure 48.
Catalogue: qt-def-stu-like-relation-on-totally-ordered-labeled-uni-trivalent-g. -/
structure OrderedLabeledGraph (Λ : Type*) [AddCommGroup Λ]
    extends LabeledUniTrivalentGraph Empty Λ where
  /-- The ranks of the legs. -/
  rank : graph.HalfEdge → ℕ
  rank_injOn : ∀ h h', graph.rot h = h → graph.rot h' = h' → rank h = rank h' → h = h'

/-- `D` with the label of its leg `u` replaced by `a`, order kept.
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-the-graph-group-a-k-for-non-closed-k-2. -/
def OrderedLabeledGraph.relabel {Λ : Type*} [AddCommGroup Λ] (D : OrderedLabeledGraph Λ)
    (u : D.graph.HalfEdge) (hu : D.graph.rot u = u ∧ D.graph.foot u = none) (a : Λ) :
    OrderedLabeledGraph Λ :=
  { D.toLabeledUniTrivalentGraph.relabel u hu a with rank := D.rank, rank_injOn := D.rank_injOn }

/-- STU-like, `D - D' - (a·b) D'' = 0` (Figure 48): `v < v'` consecutive legs labelled `a, b`, `D'`
with their order exchanged, `D''` with `v, v'` removed and their two edges joined into one.
See more: habiro-claspers, §8.5, p. 78, Figure 48.
Catalogue: qt-def-stu-like-relation-on-totally-ordered-labeled-uni-trivalent-g. -/
def OrderedLabeledGraph.IsSTULike {Λ : Type*} [AddCommGroup Λ] (D D' D'' : OrderedLabeledGraph Λ)
    (v v' : D.graph.HalfEdge) : Prop :=
  D.graph.rot v = v ∧ D.graph.rot v' = v' ∧ D.rank v < D.rank v' ∧ D.graph.pair v ≠ v' ∧
  (∀ w, D.graph.rot w = w → D.rank w ≤ D.rank v ∨ D.rank v' ≤ D.rank w) ∧
  (∃ e : D.graph.HalfEdge ≃ D'.graph.HalfEdge, ∀ h, D'.graph.pair (e h) = e (D.graph.pair h) ∧
    D'.graph.rot (e h) = e (D.graph.rot h) ∧ D'.label (e h) = D.label h ∧
    D'.rank (e h) = D.rank (Equiv.swap v v' h)) ∧
  ∃ e : D''.graph.HalfEdge → D.graph.HalfEdge, Function.Injective e ∧
    (∀ h, (∃ t, e t = h) ↔ h ≠ v ∧ h ≠ v') ∧ ∀ t, e (D''.graph.rot t) = D.graph.rot (e t) ∧
      D''.label t = D.label (e t) ∧ D''.rank t = D.rank (e t) ∧
      e (D''.graph.pair t) = if D.graph.pair (e t) = v then D.graph.pair v'
        else if D.graph.pair (e t) = v' then D.graph.pair v else D.graph.pair (e t)

namespace HomologyCobordism

variable (Λ : Type*) [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ) (k : ℕ)

/-- The generators of `A_k(Σ)`: ordered labelled graphs, allowable (a trivalent vertex in every
component), with `k` trivalent vertices.
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-the-graph-group-a-k-for-non-closed-k-2. -/
abbrev GraphGenerator : Type _ :=
  {D : OrderedLabeledGraph Λ // (∀ h, ∃ h', D.graph.rot h' ≠ h' ∧ Relation.ReflTransGen
    (fun a b => b = D.graph.pair a ∨ b = D.graph.rot a) h h') ∧ D.graph.aDegree = k}

/-- The relators of `A_k(Σ)`: order-preserving isomorphism, AS, IHX, STU-like, multilinearity.
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-the-graph-group-a-k-for-non-closed-k-2. -/
def graphRelators : Set (FreeAbelianGroup (GraphGenerator Λ k)) :=
  {x | ∃ (D D' : GraphGenerator Λ k) (e : D.1.graph.HalfEdge ≃ D'.1.graph.HalfEdge),
    (∀ h, D'.1.graph.pair (e h) = e (D.1.graph.pair h) ∧ D'.1.graph.rot (e h) = e (D.1.graph.rot h)
      ∧ D'.1.label (e h) = D.1.label h) ∧ (∀ h h', D.1.graph.rot h = h → D.1.graph.rot h' = h' →
        (D.1.rank h < D.1.rank h' ↔ D'.1.rank (e h) < D'.1.rank (e h'))) ∧ x = .of D - .of D'} ∪
  {x | ∃ (D D' : GraphGenerator Λ k) (u : D.1.graph.HalfEdge), D.1.graph.rot u ≠ u ∧
    D'.1 = ⟨⟨D.1.graph.asMove u, D.1.label, D.1.label_eq_zero⟩, D.1.rank, D.1.rank_injOn⟩ ∧
      x = .of D + .of D'} ∪
  {x | ∃ (D D' D'' : GraphGenerator Λ k) (u : D.1.graph.HalfEdge), let G := D.1.graph
    G.rot u ≠ u ∧ G.rot (G.pair u) ≠ G.pair u ∧ G.pair u ≠ G.rot u ∧ G.pair u ≠ G.rot (G.rot u) ∧
      D'.1 = ⟨⟨G.ihxMove u, D.1.label, D.1.label_eq_zero⟩, D.1.rank, D.1.rank_injOn⟩ ∧
      D''.1 = ⟨⟨(G.ihxMove u).ihxMove u, D.1.label, D.1.label_eq_zero⟩, D.1.rank, D.1.rank_injOn⟩ ∧
      x = .of D + .of D' + .of D''} ∪
  {x | ∃ (D D' D'' : GraphGenerator Λ k) (v v' : _), D.1.IsSTULike D'.1 D''.1 v v' ∧
    x = .of D - .of D' - ω (D.1.label v) (D.1.label v') • .of D''} ∪
  {x | ∃ (D₀ : GraphGenerator Λ k) (u : D₀.1.graph.HalfEdge) (hu : _) (a b : Λ),
    x = .of ⟨D₀.1.relabel u hu (a + b), D₀.2⟩ - .of ⟨D₀.1.relabel u hu a, D₀.2⟩ -
      .of ⟨D₀.1.relabel u hu b, D₀.2⟩}

/-- `A_k(Σ)` for `Σ` not closed (`Λ = H₁(Σ; ℤ)`, `ω` the intersection form).
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-the-graph-group-a-k-for-non-closed-k-2. -/
abbrev GraphGroup : Type _ :=
  FreeAbelianGroup (GraphGenerator Λ k) ⧸ AddSubgroup.closure (graphRelators Λ ω k)

/-- Figure 49: `Σᵢ D_{xᵢ,yᵢ}`, `(x, y)` symplectic, `v < v'` the smallest legs, at one vertex.
See more: habiro-claspers, §8.5, p. 78, prose, Figure 49.
Catalogue: qt-def-the-graph-group-a-k-for-closed-k-2-via-the-figure-49-relatio. -/
def figure49Relators : Set (GraphGroup Λ ω k) :=
  {z | ∃ (g : ℕ) (x y : Fin g → Λ) (D : GraphGenerator Λ k) (v v' : D.1.graph.HalfEdge)
    (hv : D.1.graph.rot v = v ∧ D.1.graph.foot v = none)
    (hv' : D.1.graph.rot v' = v' ∧ D.1.graph.foot v' = none), LinearIndependent ℤ (Sum.elim x y) ∧
    Submodule.span ℤ (range (Sum.elim x y)) = ⊤ ∧ (∀ i j, ω (x i) (x j) = 0 ∧ ω (y i) (y j) = 0 ∧
      ω (x i) (y j) = if i = j then 1 else 0) ∧ D.1.rank v < D.1.rank v' ∧
    D.1.graph.rot (D.1.graph.pair v) = D.1.graph.pair v' ∧
    (∀ w, D.1.graph.rot w = w → w ≠ v → w ≠ v' → D.1.rank v' < D.1.rank w) ∧
    z = ∑ i, QuotientAddGroup.mk (.of ⟨(D.1.relabel v hv (x i)).relabel v' hv' (y i), D.2⟩)}

/-- `A_k(Σ)` for `Σ` closed: `A_k(Σ ∖ int D²)` (same `H₁`) modulo the Figure 49 relation.
See more: habiro-claspers, §8.5, p. 78, prose, Figure 49.
Catalogue: qt-def-the-graph-group-a-k-for-closed-k-2-via-the-figure-49-relatio. -/
abbrev ClosedGraphGroup : Type _ := GraphGroup Λ ω k ⧸ AddSubgroup.closure (figure49Relators Λ ω k)

end HomologyCobordism
