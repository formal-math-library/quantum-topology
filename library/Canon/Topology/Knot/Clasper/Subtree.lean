import Canon.Topology.Knot.Clasper.Tree


noncomputable section

open Set unitInterval
open scoped ContDiff
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Clasper

variable [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

def surfaceOf (C : Set G.Constituent) (E : Set G.Edge) : Set M :=
  (⋃ c ∈ C, range (G.piece c)) ∪ ⋃ e ∈ E, range (G.band e).toFun

structure Subtree where
  constituents : Set G.Constituent
  edges : Set G.Edge
  kind_ne_box : ∀ c ∈ constituents, G.kind c ≠ .box
  edge_mem : ∀ x, G.target x ∈ constituents → x.1 ∈ edges
  isConnected : IsConnected (G.surfaceOf constituents edges)
  simplyConnected :
    SimplyConnectedSpace ↥(G.surfaceOf {c ∈ constituents | G.kind c ≠ .leaf} edges)

def IsInputEnd (x : G.Edge × Bool) : Prop :=
  ∃ h : G.kind (G.target x) = .box, G.output ⟨G.target x, h⟩ ≠ x

def endArc (x : G.Edge × Bool) : Set M :=
  range fun t : I => (G.band x.1).toFun (if x.2 then 1 else 0, t)

namespace Subtree

variable {G} (T : G.Subtree)

def ends : Set (G.Edge × Bool) := {x | x.1 ∈ T.edges ∧ G.target x ∉ T.constituents}

def IsStrict : Prop := ∀ c ∈ T.constituents, G.kind c ≠ .leaf

def degree : ℚ :=
  Nat.card {c // c ∈ T.constituents ∧ (G.kind c = .diskLeaf ∨ G.kind c = .node)} / 2

def IsInput : Prop := ∀ x ∈ T.ends, G.IsInputEnd x

def IsOutputAt (R : G.Constituent) : Prop := ∃ h : G.kind R = .box, T.ends = {G.output ⟨R, h⟩}

variable (G) in
def _root_.Clasper.IsMarking (S : Set (G.Edge × Bool)) : Prop :=
  (∀ x ∈ S, G.IsInputEnd x ∧ ∃ T : G.Subtree, T.IsOutputAt (G.target x)) ∧
    S.Pairwise fun x y => G.target x ≠ G.target y

def IsGood : Prop :=
  T.IsInput ∧ T.IsStrict ∧ G.IsMarking T.ends ∧
    ∀ x ∈ T.ends, ∀ T' : G.Subtree, T'.IsOutputAt (G.target x) → T'.IsStrict

def IsAdjacent (T' : G.Subtree) : Prop := T.IsGood ∧ ∃ x ∈ T.ends, T'.IsOutputAt (G.target x)

def IsSimple : Prop :=
  T.IsStrict ∧ ∀ c ∈ T.constituents, G.kind c = .diskLeaf → G.IsSimpleDiskLeaf c

def IsESimple : Prop := T.IsGood ∧ T.IsSimple ∧ ∀ T', T.IsAdjacent T' → T'.IsSimple

def eDegree : ℚ := T.degree + ∑ᶠ (T' : G.Subtree) (_ : T.IsAdjacent T'), T'.degree

end Subtree

def zipMove : ConstituentKind → Fin 12
  | .leaf => 4
  | .diskLeaf => 5
  | _ => 10

variable (moves : Fin 12 → Set (MovePicture × MovePicture))
  (marks : Set (MovePicture × MovePicture × Set SkeinCube × Set SkeinCube))
  [FiniteDimensional ℝ E] [SecondCountableTopology M]
      [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

def ZipStep (s t : Σ G : Clasper γ, Set (G.Edge × Bool)) : Prop :=
  ∃ e ∈ s.2, ∃ T : s.1.Subtree, T.IsOutputAt (s.1.target e) ∧ ∃ y ∈ T.ends,
    ∃ A ∈ moves (zipMove (s.1.kind (s.1.target (y.1, !y.2)))), ∃ β,
      s.1.IsLocalMove o A β t.1 ∧
      range (s.1.piece (s.1.target e)) ∪ s.1.endArc e ⊆ range β ∧
      (∀ x ∈ s.2, s.1.endArc x ⊆ range β → x = e) ∧ t.1.IsMarking t.2 ∧
      t.1.endArc '' {x ∈ t.2 | ¬ t.1.endArc x ⊆ range β} =
        s.1.endArc '' {x ∈ s.2 | ¬ s.1.endArc x ⊆ range β} ∧
      {x ∈ t.2 | t.1.endArc x ⊆ range β}.ncard =
        (if s.1.kind (s.1.target (y.1, !y.2)) = .node then 2 else 0) ∧
      ∃ m₀ m, (A.1, A.2, m₀, m) ∈ marks ∧ s.1.endArc e = β '' m₀ ∧
        (s.1.kind (s.1.target (y.1, !y.2)) = .node →
          ⋃ x ∈ {x ∈ t.2 | t.1.endArc x ⊆ range β}, t.1.endArc x = β '' m)

def IsZip (S : Set (G.Edge × Bool)) (G' : Clasper γ) : Prop :=
  G.IsMarking S ∧ Relation.ReflTransGen (ZipStep moves marks o) ⟨G, S⟩ ⟨G', ∅⟩

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def IsSmoothable (C : Set G.Constituent) (E : Set G.Edge) : Prop :=
  (∀ x, G.target x ∈ C → G.kind (G.target x) ≠ .box → x.1 ∈ E) ∧
    (∀ e ∈ E, ∀ b, G.target (e, b) ∈ C) ∧ ∀ c ∈ C, ∀ h : G.kind c = .box,
      (G.output ⟨c, h⟩).1 ∈ E ∧ ∃ x, G.IsInputEnd x ∧ G.target x = c ∧ x.1 ∈ E

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def oneInputBoxes (C : Set G.Constituent) (E : Set G.Edge) : Set G.Constituent :=
  {c ∈ C | G.kind c = .box ∧ ∃ x, G.target x = c ∧ x.1 ∉ E}

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def IsSmoothing (C : Set G.Constituent) (E : Set G.Edge) (G' : Clasper γ) : Prop :=
  G.IsSmoothable C E ∧ (∀ k, G'.kindSet k =
      ⋃ c ∈ C \ G.oneInputBoxes C E, ⋃ (_ : G.kind c = k), range (G.piece c)) ∧
    G.surfaceOf ∅ E \ G.surfaceOf (G.oneInputBoxes C E) ∅ ⊆ G'.edgeSet ∧
    G'.edgeSet ⊆ G.surfaceOf (G.oneInputBoxes C E) E ∧
    Nat.card G'.Edge + (G.oneInputBoxes C E).ncard = E.ncard ∧
    G'.outputSet =
      ⋃ c ∈ C \ G.oneInputBoxes C E, ⋃ h : G.kind c = .box, G.endArc (G.output ⟨c, h⟩)

omit [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] in
def IsSmoothingSDiff (C : Set G.Constituent) (E : Set G.Edge) (G' : Clasper γ) : Prop :=
  G.IsSmoothing Cᶜ Eᶜ G'

end Clasper
