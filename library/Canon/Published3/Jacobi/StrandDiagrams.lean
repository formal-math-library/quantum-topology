/-
Jacobi diagrams on strands.
-/
import Canon.Jacobi.KnotIntegral
import Canon.Jacobi.Operations

/-!
# Jacobi diagrams on strands

The skeleton of these Jacobi diagrams is a family of oriented strands.

## Main definitions

* `Published3.StrandJacobiDiagram n`: the diagrams on `n` strands without small loops, with their
  legs numbered strand by strand.
* `Published3.StrandJacobiDiagram.IsConnected`: the graph of the diagram is connected.
* `Published3.StrandJacobiDiagram.IsSimple`: the diagram has no double edge.
-/

namespace Published3

open Jacobi

/-- A **Jacobi diagram on `n` strands** without small loops: a finite uni-trivalent graph, all of
whose legs lie on the strands, every component of which has a leg, and no edge of which has both its
ends at one vertex.  Several edges may join two vertices.  The trivalent vertices and the half-edges
at them have numbers, which orient the vertices.  The legs are numbered in the order in which they
are met along the first strand, then along the second one, and so on.

See more: ohtsuki-problems-invariants p.58
See more: poirier-configuration-space-integral p.2
See more: poirier-configuration-space-integral p.3
Convention: the strands are numbered from `0`; the trivalent vertices and the three half-edges at each of them are numbered, and the numbers of the half-edges give the cyclic order that orients the vertex; diagrams are not taken up to isomorphism; double edges are allowed, as in the first source; the second source has only the diagrams that satisfy `IsSimple`. -/
structure StrandJacobiDiagram (n : ℕ) where
  /-- The number of trivalent vertices. -/
  numVertices : ℕ
  /-- The number of legs. -/
  numLegs : ℕ
  /-- The graph, with a cyclic order of the three half-edges at each trivalent vertex. -/
  graph : Diagram (Fin numVertices) (Fin numLegs)
  /-- The strand on which a leg lies. -/
  strand : Fin numLegs → Fin n
  /-- The legs are numbered strand by strand. -/
  monotone_strand : Monotone strand
  /-- Every component of the graph has a leg. -/
  linked_leg : ∀ v, ∃ l, graph.Linked (Sum.inl v) (Sum.inr l)
  /-- The graph has no small loop. -/
  isLoopFree : graph.IsLoopFree

namespace StrandJacobiDiagram

variable {n : ℕ}

/-- The diagram is **connected**: its graph is connected, without the strands.

See more: cdm-vassiliev-book p.137
See more: poirier-configuration-space-integral p.23 -/
def IsConnected (P : StrandJacobiDiagram n) : Prop :=
  P.graph.Connected

/-- The diagram has **no double edge**: two edges that join the same two vertices are one edge.

See more: poirier-configuration-space-integral p.2 -/
def IsSimple (P : StrandJacobiDiagram n) : Prop :=
  ∀ x y, Diagram.vertexOf x = Diagram.vertexOf y →
    Diagram.vertexOf (P.graph.pair x) = Diagram.vertexOf (P.graph.pair y) → x = y

/-- The diagram on the strands: on every strand the legs follow each other in the order of their
numbers. -/
def toTangleDiagram (P : StrandJacobiDiagram n) : TangleDiagram (Fin n) where
  V := Fin P.numVertices
  L := Fin P.numLegs
  graph := P.graph
  legs s := (List.finRange P.numLegs).filter fun l => P.strand l = s
  legs_nodup s := (List.nodup_finRange _).filter _
  legs_disjoint s t hst := fun l hs ht => hst <| by
    have h₁ : P.strand l = s := by simpa using hs
    have h₂ : P.strand l = t := by simpa using ht
    exact h₁.symm.trans h₂
  legs_cover l := ⟨P.strand l, by simp⟩
  linked_leg := P.linked_leg

end StrandJacobiDiagram

end Published3
