import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton

noncomputable section

open Set unitInterval LinkPattern.Link
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Clasper

variable [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

/-- The A-degree of a component of a graph clasper, which is a connected graph clasper: the
number of its disk-leaves and nodes.
See more: habiro-claspers, §8.3, unnumbered (p. 70, prose). -/
def Component.aDegree {G : Clasper γ} (K : G.Component) : ℕ :=
  Nat.card {c // c ∈ K.constituents ∧ G.kind c = .diskLeaf} +
    Nat.card {c // c ∈ K.constituents ∧ G.kind c = .node}

/-- The A-degree of a graph clasper: the least of the A-degrees of its components, so `⊤` for the
clasper without components.
See more: habiro-claspers, §8.3, unnumbered (p. 70, prose).
Catalogue: qt-def-admissible-labeled-uni-trivalent-graph-on-a-pattern-and-its.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche. -/
def aDegree : ℕ∞ := ⨅ K : G.Component, (K.aDegree : ℕ∞)

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation 𝓜 M} {l : ℕ} (S : Scheme o γ l)

/-- The A-degree of a graph scheme: the sum of the A-degrees of its claspers (`0` for `l = 0`).
See more: habiro-claspers, §8.3, unnumbered (p. 70, prose).
Catalogue: qt-def-a-filtration-subgroup-j-a-k-p-of-the-link-group-zl-p. -/
def Scheme.aDegree : ℕ∞ := ∑ i, (S.clasper i).aDegree

end Clasper

namespace UniTrivalentGraph

variable {α : Type*} (D : UniTrivalentGraph α)

/-- `D` is admissible: every connected component has a univalent vertex on `α`.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-admissible-labeled-uni-trivalent-graph-on-a-pattern-and-its. -/
def IsAdmissible : Prop :=
  ∀ h, ∃ h', D.foot h' ≠ none ∧ Relation.ReflTransGen (fun a b => b = D.pair a ∨ b = D.rot a) h h'

/-- The A-degree of `D`: its trivalent vertices plus its univalent vertices on `α`.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-admissible-labeled-uni-trivalent-graph-on-a-pattern-and-its. -/
def aDegree : ℕ :=
  (Finset.univ.filter fun h => D.rot h ≠ h).card / 3 +
    (Finset.univ.filter fun h => (D.foot h).isSome).card

/-- The S-degree of `D`: half its A-degree less its univalent vertices off `α`.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-admissible-labeled-uni-trivalent-graph-on-a-pattern-and-its. -/
def sDegree : ℤ :=
  ((D.aDegree : ℤ) - (Finset.univ.filter fun h => D.rot h = h ∧ (D.foot h).isNone).card) / 2

end UniTrivalentGraph

/-- A `Λ`-labelled uni-trivalent graph on `α`: a label on each univalent vertex off `α`, stored on
its half-edge (every other half-edge carries `0`).
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-admissible-labeled-uni-trivalent-graph-on-a-pattern-and-its. -/
structure LabeledUniTrivalentGraph (α Λ : Type*) [Zero Λ] where
  /-- The underlying graph. -/
  graph : UniTrivalentGraph α
  /-- The labels. -/
  label : graph.HalfEdge → Λ
  label_eq_zero : ∀ h, graph.rot h ≠ h ∨ (graph.foot h).isSome → label h = 0

namespace LabeledUniTrivalentGraph

variable {α Λ : Type*} [AddCommGroup Λ]

/-- `D` with the label of its leg `u` (univalent, off `α`) replaced by `a`.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
def relabel (D : LabeledUniTrivalentGraph α Λ) (u : D.graph.HalfEdge)
    (hu : D.graph.rot u = u ∧ D.graph.foot u = none) (a : Λ) : LabeledUniTrivalentGraph α Λ where
  graph := D.graph
  label := Function.update D.label u a
  label_eq_zero h hh := by
    rcases eq_or_ne h u with rfl | hne
    · rcases hh with hh | hh
      · exact absurd hu.1 hh
      · simp only [hu.2, Option.isSome_none, Bool.false_eq_true] at hh
    · rw [Function.update_of_ne hne]
      exact D.label_eq_zero h hh

/-- `T` is `S` with the leg `h₀` resolved (`UniTrivalentGraph.IsSTUResolution`), labels kept.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
def IsSTUResolution (S T : LabeledUniTrivalentGraph α Λ) (h₀ : S.graph.HalfEdge) (a b : α) :
    Prop :=
  ∃ e : T.graph.HalfEdge → S.graph.HalfEdge, Function.Injective e ∧
    (∀ h, (∃ t, e t = h) ↔ h ≠ h₀ ∧ h ≠ S.graph.pair h₀) ∧ ∀ t,
      S.graph.pair (e t) = e (T.graph.pair t) ∧ T.label t = S.label (e t) ∧
      if e t = S.graph.rot (S.graph.pair h₀) then T.graph.rot t = t ∧ T.graph.foot t = some b
      else if e t = S.graph.rot (S.graph.rot (S.graph.pair h₀)) then
        T.graph.rot t = t ∧ T.graph.foot t = some a
      else S.graph.rot (e t) = e (T.graph.rot t) ∧ T.graph.foot t = S.graph.foot (e t)

variable {P : LinkPattern 𝓜 M}

/-- Labelled STU, `S = T - U`, as `UniTrivalentGraph.IsSTU` with labels kept.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
def IsSTU (S T U : LabeledUniTrivalentGraph P.Source Λ) : Prop :=
  ∃ (h₀ : S.graph.HalfEdge) (f : I → P.Source), Continuous f ∧
    LinkPattern.Link.IsOrientedArc (P := P) f ∧ S.graph.foot h₀ = some (f 0) ∧
    S.graph.rot (S.graph.pair h₀) ≠ S.graph.pair h₀ ∧
    (∀ h a, S.graph.foot h = some a → a ∈ range f → h = h₀) ∧
    S.IsSTUResolution T h₀ (f 0) (f 1) ∧ S.IsSTUResolution U h₀ (f 1) (f 0)

/-- `D'` is `D` moved by an isotopy `φ` of `α` rel `∂α`, half-edges renamed by `e`, labels kept.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
def IsIsotopic (D D' : LabeledUniTrivalentGraph P.Source Λ) : Prop :=
  ∃ (e : D.graph.HalfEdge ≃ D'.graph.HalfEdge) (φ : C(P.Source, P.Source)),
    (ContinuousMap.id _).HomotopicWith φ (fun f => (∃ g : P.Source ≃ₜ P.Source, ⇑g = ⇑f) ∧
      ∀ x ∈ P.sourceBoundary, f x = x) ∧
    ∀ h, D'.graph.pair (e h) = e (D.graph.pair h) ∧ D'.graph.rot (e h) = e (D.graph.rot h) ∧
      D'.graph.foot (e h) = (D.graph.foot h).map φ ∧ D'.label (e h) = D.label h

end LabeledUniTrivalentGraph

namespace LinkPattern

variable (P : LinkPattern 𝓜 M) (Λ : Type*) [AddCommGroup Λ] (k l : ℕ)

/-- The graphs of `A^A_{k,l}(P)`: admissible, A-degree `k`, S-degree `l`, feet off `∂α`.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
def IsAdmissibleGraphGenerator (D : UniTrivalentGraph P.Source) : Prop :=
  D.IsAdmissible ∧ D.aDegree = k ∧ D.sDegree = l ∧
    ∀ h a, D.foot h = some a → a ∉ P.sourceBoundary

/-- The `Λ`-labelled generators of `A^A_{k,l}(P)`.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
abbrev AdmissibleGraphGenerator : Type _ :=
  {D : LabeledUniTrivalentGraph P.Source Λ // P.IsAdmissibleGraphGenerator k l D.graph}

/-- The relators of `A^A_{k,l}(P)`: isotopy, FI, AS (`D + D'`), IHX (`I + H + X`), STU
(`S - T + U`), multilinearity in the label of a leg.
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
def admissibleGraphRelators : Set (FreeAbelianGroup (AdmissibleGraphGenerator P Λ k l)) :=
  {x | ∃ D D' : AdmissibleGraphGenerator P Λ k l, D.1.IsIsotopic D'.1 ∧ x = .of D - .of D'} ∪
  {x | ∃ D : AdmissibleGraphGenerator P Λ k l, D.1.graph.HasFramingChord ∧ x = .of D} ∪
  {x | ∃ (D D' : AdmissibleGraphGenerator P Λ k l) (u : D.1.graph.HalfEdge), D.1.graph.rot u ≠ u ∧
    D'.1 = ⟨D.1.graph.asMove u, D.1.label, D.1.label_eq_zero⟩ ∧ x = .of D + .of D'} ∪
  {x | ∃ (D D' D'' : AdmissibleGraphGenerator P Λ k l) (u : D.1.graph.HalfEdge),
    let G := D.1.graph
    G.rot u ≠ u ∧ G.rot (G.pair u) ≠ G.pair u ∧ G.pair u ≠ G.rot u ∧ G.pair u ≠ G.rot (G.rot u) ∧
      D'.1 = ⟨G.ihxMove u, D.1.label, D.1.label_eq_zero⟩ ∧
      D''.1 = ⟨(G.ihxMove u).ihxMove u, D.1.label, D.1.label_eq_zero⟩ ∧
      x = .of D + .of D' + .of D''} ∪
  {x | ∃ S T U : AdmissibleGraphGenerator P Λ k l, S.1.IsSTU T.1 U.1 ∧
    x = .of S - .of T + .of U} ∪
  {x | ∃ (D₀ : LabeledUniTrivalentGraph P.Source Λ) (u : D₀.graph.HalfEdge)
    (hu : D₀.graph.rot u = u ∧ D₀.graph.foot u = none) (a b : Λ)
    (D D₁ D₂ : AdmissibleGraphGenerator P Λ k l), D.1 = D₀.relabel u hu (a + b) ∧
      D₁.1 = D₀.relabel u hu a ∧ D₂.1 = D₀.relabel u hu b ∧ x = .of D - .of D₁ - .of D₂}

/-- `A^A_{k,l}(P)`: admissible `Λ`-labelled uni-trivalent graphs on `α` of A-degree `k` and
S-degree `l` modulo isotopy, FI, AS, IHX, STU and multilinearity (Habiro: `Λ = H₁(M;ℤ)`).
See more: habiro-claspers, §8.3, unnumbered (p. 71, prose).
Catalogue: qt-def-graph-group-a-a-k-l-p-of-labeled-admissible-uni-trivalent-gr. -/
abbrev AdmissibleGraphGroup : Type _ :=
  FreeAbelianGroup (AdmissibleGraphGenerator P Λ k l) ⧸
    AddSubgroup.closure (admissibleGraphRelators P Λ k l)

end LinkPattern
