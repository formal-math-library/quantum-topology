import Canon.BordismPresentation.StringNet.Space
import Canon.Published5.StringNet.Across

/-!
# String nets with a boundary value

An oriented surface with boundary is drawn here as a part of an oriented surface without boundary:
its interior is an open set `U`, its boundary the frontier of `U`. A boundary value is given by the
legs of the graphs near the boundary, which are coloured strands across it. The string-net space of
a boundary value is spanned by the graphs that have these legs, modulo the null combinations of the
discs in the interior.

## Main definitions

* `Published5.StringNet.IsLegFamily`, `Published5.StringNet.LegFamily`: the legs near the boundary.
* `Published5.StringNet.GraphWithLegs`: a coloured graph with a boundary value.
* `Published5.StringNet.nullWithLegs`: the subspace of the null combinations of the discs.
* `Published5.StringNet.SpaceWithLegs`: the string-net space of a boundary value.
* `Published5.StringNet.SpaceWithLegs.mk`: the class of a graph.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- Coloured strands are the legs of graphs near the boundary of the surface with the interior `U`:
they are disjoint and embedded, and each of them crosses the boundary once, out of the surface or
into it. -/
def IsLegFamily (U : Set S) (L : List ((ℝ → S) × C)) : Prop :=
  IsOpen U ∧ L.Pairwise (fun p q => Disjoint (p.1 '' Icc 0 1) (q.1 '' Icc 0 1)) ∧
    ∀ p ∈ L, IsPLPath p.1 ∧ InjOn p.1 (Icc 0 1) ∧
      (LeavesAcross U p.1 ∨ LeavesAcross U fun t => p.1 (1 - t))

variable (C) in
/-- The families of legs near the boundary of the surface with the interior `U`. -/
abbrev LegFamily (U : Set S) : Type max s u :=
  {L : List ((ℝ → S) × C) // IsLegFamily U L}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph of a list of coloured strands, paths with a colour in the direction of the path. The
ends of a strand are vertices with the colour zero, which stand for vertices without a colour. -/
def strands [Preadditive C] (L : List ((ℝ → S) × C)) : GraphData C S where
  numVertices := L.length + L.length
  numEdges := L.length
  vertex := Fin.addCases (fun i => L[i].1 0) fun i => L[i].1 1
  edge i := L[i].1
  source := Fin.castAdd _
  target := Fin.natAdd _
  colour i := L[i].2
  halfEdges := Fin.addCases (fun i => [(i, true)]) fun i => [(i, false)]
  vertexColour _ := 0

/-- A coloured graph with a given boundary value on an oriented surface with boundary: outside a
compact part of the interior `U` of the surface it consists of the given legs, which cross the
boundary and end beyond it. A point `b` of the boundary value is given by the arc along which the
leg at `b` crosses the boundary. The vertices at which the legs end stand for the uncoloured ones on
the boundary and lie in no disc.

See more: kirillov-string-net-turaev-viro p.4
See more: kirillov-string-net-turaev-viro p.3
Convention: a surface with boundary is the closure of an open set `U` in one without; a boundary value is given by the arcs of the legs across the boundary, which no disc in `U` moves, coloured in their direction: `V_b` if out of `U`, else an object with the dual `V_b`; they end outside at vertices coloured 0. -/
structure GraphWithLegs [Preadditive C] (σ : SurfaceOrientation S) (U : Set S)
    (V : LegFamily C U) extends ColouredGraph C σ (univ : Set S) where
  /-- Near the boundary and beyond it there are only the legs. -/
  agree : ∃ K ⊆ U, IsCompact K ∧ toGraphData.AgreeOutside (strands V.1) K

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C]
  (σ : SurfaceOrientation S) (U : Set S) (V : LegFamily C U)

/-- A null combination of graphs with a boundary value: they coincide outside a disc in `U`, cross
its boundary transversally and have values in it that, with the coefficients, add up to zero. -/
def IsNullWithLegs (c : GraphWithLegs σ U V →₀ k) : Prop :=
  ∃ (n : ℕ) (x : Fin n → k) (G : Fin n → GraphWithLegs σ U V) (M : List (Leg C)) (h : ℂ → S)
    (y : Fin n → (𝟙_ C ⟶ legsObj M)),
    IsEmbeddedDisc σ U h ∧ (∀ i, HasValue (G i).toGraphData h unitSquare M (y i)) ∧
    (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) ∧
    ∑ i, x i • y i = 0 ∧ c = ∑ i, Finsupp.single (G i) (x i)

/-- The subspace `N(Σ, V)` of the formal combinations of the graphs with a boundary value: it is
spanned by the null combinations, for all embedded discs in the interior `U`.

See more: kirillov-string-net-turaev-viro p.7
See more: kirillov-string-net-turaev-viro p.6
Convention: a surface with boundary is the closure of an open set `U` in a surface without boundary, and the discs lie in the interior `U`. -/
noncomputable def nullWithLegs : Submodule k (GraphWithLegs σ U V →₀ k) :=
  Submodule.span k {c | IsNullWithLegs k σ U V c}

/-- The string-net space `H^string(Σ, V)` of an oriented surface with boundary and a boundary value:
the formal combinations of the coloured graphs with this boundary value modulo the null combinations
of all embedded discs in the interior `U`.

See more: kirillov-string-net-turaev-viro p.7
See more: kirillov-string-net-turaev-viro p.6
Convention: a surface with boundary is the closure of an open set `U` in a surface without boundary, a boundary value is given by the legs near the boundary, and the discs lie in the interior `U`. -/
abbrev SpaceWithLegs : Type max w s v u :=
  (GraphWithLegs σ U V →₀ k) ⧸ nullWithLegs k σ U V

variable {σ U V}

/-- The class `⟨Γ⟩` of a graph in the string-net space of its boundary value. -/
noncomputable def SpaceWithLegs.mk (G : GraphWithLegs σ U V) : SpaceWithLegs k σ U V :=
  Submodule.Quotient.mk (Finsupp.single G 1)

end Published5.StringNet
