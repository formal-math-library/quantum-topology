/-
Graph rewriting in manifolds: reduction rules, the reductions induced by them, and overlaps.
-/
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Rewriting graphs in manifolds

Following Sikora and Westbury, *Confluence theory for graphs*, Sections 3.4 and 3.6, a reduction
rule consists of a graph in a manifold `N₀` and a linear combination of graphs in `N₀` that share
its boundary data. The rule applies to a graph in another manifold `N` as soon as `N₀` can be
embedded in `N` with the first graph being all that is seen in the image; the rewriting then takes
place within that image. An overlap is a single graph containing two given ones, and
factorizations relate one overlap to another.

## Main definitions

* `LabeledManifoldGraph.ReductionRule`: a graph together with its linear replacement.
* `LabeledManifoldGraph.IsRestriction`: what a graph looks like within an embedded manifold.
* `LabeledManifoldGraph.AgreesOff`: equality of two graphs away from a set.
* `LabeledManifoldGraph.ReductionRule.InducesAlong`, `LabeledManifoldGraph.ReductionRule.Induces`:
  the reductions that a rule induces, along a given embedding and in general.
* `LabeledManifoldGraph.EmbeddingClass`: embeddings up to isotopy.
* `LabeledManifoldGraph.Overlap`, `LabeledManifoldGraph.Overlap.Factorization`: overlaps, and
  factorizations of one through another.
-/

open Set Topology
open scoped Manifold ContDiff

universe u

namespace LabeledManifoldGraph

open ManifoldGraph (Reparametrizes OrientationFlavor)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K₀ : Type*} [TopologicalSpace K₀] {J₀ : ModelWithCorners ℝ F K₀}
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace K₀ N₀]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  {L : Type*} {ν : L → L}

variable (J₀ N₀ ν) in
/-- A reduction rule in `N₀` replaces the graph `lhs` by the `A`-linear graph `rhs`. The two sides
have the same set `B` of external vertices, and `β` gives the outward label at each of these.

See more: sikora-westbury-confluence p.10
See more: sikora-westbury-confluence p.10
Convention: both sides carry their boundary data in their types, and the coefficients need only form a type with a zero. -/
structure ReductionRule (A : Type*) [Zero A] where
  /-- The common set of external vertices. -/
  B : Set N₀
  /-- The outward label at each external vertex. -/
  β : N₀ → L
  /-- The left side, a single graph. -/
  lhs : WithBoundary J₀ N₀ ν B β
  /-- The right side, a linear combination of graphs. -/
  rhs : LinearManifoldGraph J₀ N₀ ν A B β

/-- Within the image of `i`, the graph `X` is precisely the copy of `P`: their points correspond,
their vertices correspond once the image of the boundary is removed, and `i` underlies an
embedding of `P` in `X` that changes no label. Nothing is said on whether `i` sends the external
vertices of `P` to vertices of `X`. -/
def IsRestriction (i : N₀ → N) (P : LabeledManifoldGraph J₀ N₀ L ν)
    (X : LabeledManifoldGraph J N L ν) : Prop :=
  X.support ∩ range i = i '' P.support ∧
    (X.V ∩ range i) \ i '' J₀.boundary N₀ = i '' (P.V \ J₀.boundary N₀) ∧
    ∃ h : P.Embedding X, h.toFun = i ∧ h.labelMap = Function.Embedding.refl L

/-- The labelled graphs `X` and `X'` are the same away from `S`. That is, off `S` they have equal
sets of points and equal sets of vertices, and whenever a piece of `X` is off `S` at some
parameter, then near that parameter it is a reparametrization of part of a piece of `X'`, matching
directions having equal labels.

See more: sikora-westbury-confluence p.10
Convention: agreement is asked point by point on the complement of `S`, so that a piece of either graph may be cut or continued inside `S`. -/
def AgreesOff (S : Set N) (X X' : LabeledManifoldGraph J N L ν) : Prop :=
  X.support \ S = X'.support \ S ∧
    X.V \ S = X'.V \ S ∧
    ∀ b, ∀ t ∈ X.dom b, X.path b t ∉ S →
      ∃ b' r, ∃ ψ : ℝ → ℝ, ∃ ε > 0,
        Reparametrizes r ψ (X.dom b ∩ Ioo (t - ε) (t + ε)) ∧
        MapsTo ψ (X.dom b ∩ Ioo (t - ε) (t + ε)) (X'.dom b') ∧
        (∀ v ∈ X.dom b ∩ Ioo (t - ε) (t + ε), X.path b v = X'.path b' (ψ v)) ∧
        ∀ c, X'.label b' (c ^^ r) = X.label b c

/-- Isotopy of two embeddings of `P` in `X`. The embeddings must act alike on labels, and their
maps of manifolds must be the ends of a smooth family, accompanied by a continuous family of
homeomorphisms of `N` that starts at the identity and moves `X`. At every time the member of the
smooth family embeds `P`, with the same action on labels, in the labelled graph that `X` has
become; at the final time `X` has returned to itself, labels included. -/
def Embedding.Isotopic
    {P : LabeledManifoldGraph J₀ N₀ L ν} {X : LabeledManifoldGraph J N L ν}
    (f f' : P.Embedding X) : Prop :=
  f.labelMap = f'.labelMap ∧
    ∃ (Φ : ℝ × N₀ → N) (m : unitInterval → N ≃ₜ N),
      ContMDiffOn (𝓘(ℝ, ℝ).prod J₀) J ∞ Φ (Icc 0 1 ×ˢ univ) ∧
      (∀ x, Φ (0, x) = f.toFun x) ∧
      (∀ x, Φ (1, x) = f'.toFun x) ∧
      Continuous (fun p : unitInterval × N ↦ m p.1 p.2) ∧
      m 0 = Homeomorph.refl N ∧
      (∃ v : X.Isotopy X.toManifoldGraph, v.toFun 1 = m 1 ∧
        ∀ b c, X.label (v.σ b) (c ^^ v.rev b) = X.label b c) ∧
      ∀ t : unitInterval, ∃ X' : LabeledManifoldGraph J N L ν,
        (∃ v : X.Isotopy X'.toManifoldGraph, v.toFun 1 = m t ∧
          ∀ b c, X'.label (v.σ b) (c ^^ v.rev b) = X.label b c) ∧
        ∃ h : P.Embedding X', h.toFun = (fun x ↦ Φ (t, x)) ∧ h.labelMap = f.labelMap

variable [FiniteDimensional ℝ F]

section Induced

variable {A : Type*} [AddCommMonoid A] {C : Set N} {γ : N → L}

/-- The rule `ρ` turns `X` into `Z` through the embedding `i`. Here `X` restricts to the left side
of `ρ` on the image of `i`. Every class of graphs occurring in the right side is sent to the class
of a graph that restricts to a representative on this image and is the same as `X` away from it;
`Z` is the right side of `ρ` carried over by this assignment, coefficients included. -/
def ReductionRule.InducesAlong (ρ : ReductionRule J₀ N₀ ν A) (s : OrientationFlavor)
    (η₀ : s.Data J₀ N₀) (η : s.Data J N) (i : N₀ → N) (X : WithBoundary J N ν C γ)
    (Z : LinearManifoldGraph J N ν A C γ) : Prop :=
  Manifold.IsSmoothEmbedding J₀ J ∞ i ∧
    IsRestriction i ρ.lhs.1 X.1 ∧
    (∃ h : ρ.lhs.1.Embedding X.1, h.toFun = i ∧ h.toEmbedding.IsAdmissible s η₀ η) ∧
    ∃ k : (Quot fun P P' : WithBoundary J₀ N₀ ν ρ.B ρ.β ↦ P.Isotopic P'.toLabeledManifoldGraph) →
        Quot fun W W' : WithBoundary J N ν C γ ↦ W.Isotopic W'.toLabeledManifoldGraph,
      (∀ x, ρ.rhs x ≠ 0 →
        ∃ (P : WithBoundary J₀ N₀ ν ρ.B ρ.β) (W : WithBoundary J N ν C γ),
          Quot.mk _ P = x ∧ Quot.mk _ W = k x ∧
            IsRestriction i P.1 W.1 ∧ AgreesOff (range i) X.1 W.1) ∧
      Z = Finsupp.mapDomain k ρ.rhs

/-- The rule `ρ` induces the reduction of `X` to `Z`: one may move `X` and the left side of `ρ` by
isotopies that fix the boundaries so that the reduction arises through an embedding, allowed by
the setting `s`, of the manifold in which the rule lives.

See more: sikora-westbury-confluence p.10
See more: sikora-westbury-confluence p.10
Convention: whether an external vertex of the left side is a vertex of the graph is left open, and terms that become isotopic have their coefficients added. -/
def ReductionRule.Induces (ρ : ReductionRule J₀ N₀ ν A) (s : OrientationFlavor)
    (η₀ : s.Data J₀ N₀) (η : s.Data J N) (X : WithBoundary J N ν C γ)
    (Z : LinearManifoldGraph J N ν A C γ) : Prop :=
  ∃ (P : WithBoundary J₀ N₀ ν ρ.B ρ.β) (W : WithBoundary J N ν C γ) (h : N₀ → N),
    ρ.lhs.Isotopic P.toLabeledManifoldGraph ∧
    X.Isotopic W.toLabeledManifoldGraph ∧
    ReductionRule.InducesAlong { ρ with lhs := P } s η₀ η h W Z

end Induced

/-- Embeddings of `P` in `X` that leave labels unchanged and are allowed by the setting `s`, taken
up to isotopy. -/
def EmbeddingClass (s : OrientationFlavor) (η₀ : s.Data J₀ N₀) (η : s.Data J N)
    (P : LabeledManifoldGraph J₀ N₀ L ν) (X : LabeledManifoldGraph J N L ν) : Type _ :=
  Quot fun h h' : {k : P.Embedding X //
      k.labelMap = Function.Embedding.refl L ∧ k.toEmbedding.IsAdmissible s η₀ η} ↦
    h.1.Isotopic h'.1

variable {K₁ K₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
  {J₁ : ModelWithCorners ℝ F K₁} {J₂ : ModelWithCorners ℝ F K₂}
  {N₁ N₂ : Type*} [TopologicalSpace N₁] [ChartedSpace K₁ N₁]
  [TopologicalSpace N₂] [ChartedSpace K₂ N₂]

variable (J) in
/-- An overlap of the graphs `X₁` and `X₂` consists of a manifold, a graph in it, and, for each of
`X₁` and `X₂`, an isotopy class of embeddings in that graph.

See more: standard textbooks
See more: sikora-westbury-confluence p.14
Convention: the ambient manifold is Hausdorff and smooth over a fixed model, and the embeddings keep labels and are allowed in the setting; embeddings are isotopic when a smooth family joins them, each member embedding the first graph in the position to which a continuous family of homeomorphisms of the manifold, fixed on the boundary, has moved the second, this family ending with the second back on itself. -/
structure Overlap (s : OrientationFlavor) (η₁ : s.Data J₁ N₁) (η₂ : s.Data J₂ N₂)
    (X₁ : LabeledManifoldGraph J₁ N₁ L ν) (X₂ : LabeledManifoldGraph J₂ N₂ L ν) where
  /-- The manifold containing the common graph. -/
  M : Type u
  [topologicalSpace : TopologicalSpace M] [t2Space : T2Space M]
  [chartedSpace : ChartedSpace K M] [isManifold : IsManifold J ∞ M]
  /-- The data that the setting requires on this manifold. -/
  o : s.Data J M
  /-- The common graph, in which `X₁` and `X₂` both embed. -/
  Γ : LabeledManifoldGraph J M L ν
  /-- How `X₁` sits in the common graph, up to isotopy. -/
  ι₁ : EmbeddingClass s η₁ o X₁ Γ
  /-- How `X₂` sits in the common graph, up to isotopy. -/
  ι₂ : EmbeddingClass s η₂ o X₂ Γ

attribute [instance] Overlap.topologicalSpace Overlap.t2Space
attribute [instance] Overlap.chartedSpace Overlap.isManifold

namespace Overlap

variable {s : OrientationFlavor} {η₁ : s.Data J₁ N₁} {η₂ : s.Data J₂ N₂}
  {X₁ : LabeledManifoldGraph J₁ N₁ L ν} {X₂ : LabeledManifoldGraph J₂ N₂ L ν}

/-- The overlap `Q` factors through `P` by way of an embedding of the graph of `P` in the graph
of `Q`. For each of the two classes of `P`, some representative followed by this embedding must
be a representative of the corresponding class of `Q`.

See more: standard textbooks
See more: sikora-westbury-confluence p.14 -/
structure Factorization (P Q : Overlap.{u} J s η₁ η₂ X₁ X₂) where
  /-- The embedding between the graphs of the two overlaps. -/
  f : P.Γ.Embedding Q.Γ
  /-- The embedding is one that the setting permits. -/
  isAdmissible : f.toEmbedding.IsAdmissible s P.o Q.o
  /-- Composing with the embedding takes some member of the class `P.ι₁` into `Q.ι₁`. -/
  comp_ι₁ : ∃ h k, Quot.mk _ h = P.ι₁ ∧ Quot.mk _ k = Q.ι₁ ∧
    f.toFun ∘ h.1.toFun = k.1.toFun ∧ h.1.labelMap.trans f.labelMap = k.1.labelMap
  /-- Composing with the embedding takes some member of the class `P.ι₂` into `Q.ι₂`. -/
  comp_ι₂ : ∃ h k, Quot.mk _ h = P.ι₂ ∧ Quot.mk _ k = Q.ι₂ ∧
    f.toFun ∘ h.1.toFun = k.1.toFun ∧ h.1.labelMap.trans f.labelMap = k.1.labelMap

end Overlap

end LabeledManifoldGraph
