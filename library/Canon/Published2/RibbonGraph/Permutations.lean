import Canon.Combinatorics.RibbonGraph
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Ribbon graphs given by permutations

An oriented ribbon graph is given by two permutations of the finite set of its half-edges: the
rotation `σ₀`, which turns a half-edge to the next one at its vertex, and the involution `σ₁`
without fixed points, which exchanges the two half-edges of an edge. The vertices are not part of
these data: they are the orbits of `σ₀`. This file makes the ribbon graph of the library out of the
two permutations.

## Main definitions

* `Published2.RibbonGraph.Vertex σ₀`: the vertices.
* `Published2.RibbonGraph.vertexOf σ₀ b`: the vertex of a half-edge.
* `Published2.RibbonGraph.ofPerms`: the ribbon graph.
-/

namespace Published2.RibbonGraph

variable {H : Type*}

/-- The vertices of the oriented ribbon graph with the half-edges `H` and the rotation `σ₀`: the
orbits of the permutation `σ₀`. If there are no half-edges, then there is one vertex, which is
isolated, and the graph is a point.

See more: dfkls-jones-polynomial-graphs p.3
Convention: the ribbon graph without half-edges has one vertex, as in the source; no other vertex is isolated. -/
def Vertex (σ₀ : Equiv.Perm H) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid σ₀) ⊕ PLift (IsEmpty H)

/-- The vertex at which the half-edge `b` lies, where the edge of `b` starts if it is run through
from `b` on: the orbit of `b` under the rotation `σ₀`.

See more: dfkls-jones-polynomial-graphs p.3 -/
def vertexOf (σ₀ : Equiv.Perm H) (b : H) : Vertex σ₀ := Sum.inl (Quotient.mk _ b)

/-- Two half-edges lie at one vertex exactly when the rotation carries one to the other. -/
theorem vertexOf_eq_iff {σ₀ : Equiv.Perm H} {b b' : H} :
    vertexOf σ₀ b = vertexOf σ₀ b' ↔ σ₀.SameCycle b b' :=
  Sum.inl_injective.eq_iff.trans Quotient.eq

instance [Finite H] (σ₀ : Equiv.Perm H) : Finite (Vertex σ₀) :=
  inferInstanceAs (Finite (Quotient (Equiv.Perm.SameCycle.setoid σ₀) ⊕ PLift (IsEmpty H)))

/-- The oriented ribbon graph given by the permutations `σ₀` and `σ₁` of its half-edges `H`: the
vertices are the orbits of `σ₀`, the half-edge that follows `b` at its vertex is `σ₀ b`, and the
other half-edge of the edge of `b` is `σ₁ b`. The permutation `σ₁` is an involution without fixed
points.

See more: dfkls-jones-polynomial-graphs p.3
Convention: the graph need not be connected; the third permutation of the source, whose orbits are the faces, is determined by these two. -/
def ofPerms [Finite H] (σ₀ σ₁ : Equiv.Perm H) (h : ∀ b, σ₁ (σ₁ b) = b) (h' : ∀ b, σ₁ b ≠ b) :
    Combinatorics.RibbonGraph (Vertex σ₀) H where
  vert := vertexOf σ₀
  flip := σ₁
  flip_flip := h
  flip_ne := h'
  next := σ₀
  vert_next _ := vertexOf_eq_iff.2
    (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  exists_pow_next_eq _ _ e := (vertexOf_eq_iff.1 e).exists_nat_pow_eq

end Published2.RibbonGraph
