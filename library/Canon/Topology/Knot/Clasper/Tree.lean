import Canon.Topology.Knot.Clasper.Move
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected


noncomputable section

open Set
open scoped ContDiff
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Clasper

variable [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} {G : Clasper γ}

namespace Component

variable (K : G.Component)

def IsTree : Prop :=
  (∀ c ∈ K.constituents, G.kind c ≠ .box) ∧
    SimplyConnectedSpace ↥(K.carrier ∩ (G.kindSet .node ∪ G.edgeSet))

def IsAdmissible : Prop :=
  K.IsTree ∧ ∃ c ∈ K.constituents, G.kind c = .diskLeaf

def IsStrict : Prop :=
  K.IsAdmissible ∧ ∀ c ∈ K.constituents, G.kind c ≠ .leaf

def IsSimple : Prop :=
  K.IsStrict ∧ ∀ c ∈ K.constituents, G.kind c = .diskLeaf → G.IsSimpleDiskLeaf c

def degree : ℕ := Nat.card {c // c ∈ K.constituents ∧ G.kind c = .node} + 1

end Component

variable (G)

def IsTree : Prop := IsConnected G.surface ∧ ∀ K : G.Component, K.IsTree

def IsStrictTree : Prop := IsConnected G.surface ∧ ∀ K : G.Component, K.IsStrict

def IsSimpleTree : Prop := IsConnected G.surface ∧ ∀ K : G.Component, K.IsSimple

def degree : ℕ := Nat.card {c // G.kind c = .node} + 1

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

/-- Surgery on the clasper `G` for `γ` gives `γ'`, up to an ambient isotopy that fixes the
boundary. -/
def YieldsBySurgery (γ' : P.Link) : Prop :=
  ∃ (V : HandlebodyUnion 𝓜 M) (T : G.TameIn o V), IsRegularNbhd V.carrier G.surface ∧
    ∃ φ : C(M, M), (ContinuousMap.id M).HomotopicWith φ
      (fun f => (∃ e : M ≃ₜ M, ⇑e = ⇑f) ∧ ∀ x ∈ 𝓜.boundary M, f x = x) ∧
      φ.comp T.result = γ'.toFun

end Clasper
