/-
The space of a graph of groups, after Hatcher, Algebraic topology, §1.B.
-/
import Canon.Topology.ClassifyingSpace
import Mathlib.Topology.UnitInterval

/-!
# The space of a graph of groups

A graph of groups is an oriented graph with a group `G_v` at every vertex `v` and a homomorphism
`φ_e : G_{t(e)} → G_{h(e)}` along every edge `e`, from the group at its tail to the group at its
head.  Its space `BΓ` is made from the classifying spaces `BG_v` of the vertex groups by
inserting, for every edge `e`, the mapping cylinder of `Bφ_e : BG_{t(e)} → BG_{h(e)}` between the
vertex spaces of its two ends.

## Main definitions

* `GraphOfGroupsSpace t h G φ`: the space `BΓ`.
* `GraphOfGroupsSpace.vertexMap`: the inclusion of the vertex space `BG_v`.
* `GraphOfGroupsSpace.cylinderMap`: the cylinder `BG_{t(e)} × [0, 1]` of an edge `e` in `BΓ`.
-/

universe u

open unitInterval

namespace GraphOfGroupsSpace

variable {V E : Type u} (t h : E → V) (G : V → Type u) [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, DiscreteTopology (G v)] (φ : ∀ e, G (t e) →* G (h e))

/-- The disjoint union of the vertex spaces `BG_v` and of the cylinders `BG_{t(e)} × [0, 1]` of
the edges. -/
abbrev Pieces : Type u :=
  (Σ v, ClassifyingSpace (G v)) ⊕ (Σ e, ClassifyingSpace (G (t e)) × I)

/-- The map `Bφ_e : BG_{t(e)} → BG_{h(e)}` of classifying spaces of the homomorphism along an
edge `e`. -/
def edgeMap (e : E) : C(ClassifyingSpace (G (t e)), ClassifyingSpace (G (h e))) :=
  ClassifyingSpace.map ⟨φ e, continuous_of_discreteTopology⟩

/-- The gluing of the cylinders to the vertex spaces: the point `(x, 0)` of the cylinder of an
edge `e` is the point `x` of the vertex space of the tail of `e`, and the point `(x, 1)` is the
point `Bφ_e x` of the vertex space of the head of `e`. -/
def Rel {V E : Type u} (t h : E → V) (G : V → Type u) [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, DiscreteTopology (G v)]
    (φ : ∀ e, G (t e) →* G (h e)) (a b : Pieces t G) : Prop :=
  ∃ (e : E) (x : ClassifyingSpace (G (t e))),
    (a = .inr ⟨e, x, 0⟩ ∧ b = .inl ⟨t e, x⟩) ∨
      (a = .inr ⟨e, x, 1⟩ ∧ b = .inl ⟨h e, edgeMap t h G φ e x⟩)

end GraphOfGroupsSpace

/-- The space `BΓ` of a graph of groups: an oriented graph with vertices `V`, edges `E` and tail
and head maps `t h : E → V`, a discrete group `G v` at every vertex and a homomorphism
`φ e : G (t e) →* G (h e)` along every edge.  It is the quotient, with the quotient topology, of
the disjoint union of the classifying spaces `BG_v` of the vertex groups and of a cylinder
`BG_{t(e)} × [0, 1]` for every edge `e`, whose end `BG_{t(e)} × {0}` is glued to the vertex space
`BG_{t(e)}` by the identity and whose end `BG_{t(e)} × {1}` is glued to the vertex space
`BG_{h(e)}` by the map `Bφ_e`: the cylinder and `BG_{h(e)}` make up the mapping cylinder of
`Bφ_e`, inserted between the vertex spaces of the two ends of `e`.

See more: standard textbooks
Convention: the mapping cylinder M_e of Bφ_e is not formed as a separate piece: its cylinder BG_t(e) × I is glued at 0 to BG_t(e) and at 1 to BG_h(e) along Bφ_e, which gives the same space. The oriented graph is given by its tail and head maps and need not be connected. -/
def GraphOfGroupsSpace {V E : Type u} (t h : E → V) (G : V → Type u) [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, DiscreteTopology (G v)]
    (φ : ∀ e, G (t e) →* G (h e)) : TopCat.{u} :=
  TopCat.of (Quot (GraphOfGroupsSpace.Rel t h G φ))

namespace GraphOfGroupsSpace

variable {V E : Type u} (t h : E → V) (G : V → Type u) [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, DiscreteTopology (G v)] (φ : ∀ e, G (t e) →* G (h e))

/-- The quotient map from the disjoint union of the vertex spaces and the cylinders onto the
space of the graph of groups. -/
def mk (a : Pieces t G) : GraphOfGroupsSpace t h G φ :=
  Quot.mk _ a

/-- The inclusion of the vertex space `BG_v` in the space of the graph of groups. -/
def vertexMap (v : V) : C(ClassifyingSpace (G v), GraphOfGroupsSpace t h G φ) where
  toFun x := mk t h G φ (.inl ⟨v, x⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inl.comp continuous_sigmaMk)

/-- The cylinder `BG_{t(e)} × [0, 1]` of an edge `e` in the space of the graph of groups. -/
def cylinderMap (e : E) : C(ClassifyingSpace (G (t e)) × I, GraphOfGroupsSpace t h G φ) where
  toFun p := mk t h G φ (.inr ⟨e, p⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)

end GraphOfGroupsSpace
