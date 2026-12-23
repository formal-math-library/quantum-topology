/-
Vertex sets and faces of the ordered simplices of an ordered simplicial complex.
-/
import Canon.Topology.PiecewiseLinear.LabelledComplex

/-!
# Vertices and faces of ordered simplices

In an ordered simplicial complex every simplex carries a total order of its vertices, and the
order of a face is the restriction of the order of the simplex.  An `n`-simplex is then the same
as the list of its vertices `v₀ < v₁ < ⋯ < vₙ`.

## Main definitions

* `Published2.OrderedSimplex.vertices σ`: the set of the vertices of an ordered simplex `σ`.
* `Published2.OrderedSimplex.face σ i`: its face `∂ᵢσ` opposite to the vertex number `i`.
-/

namespace Published2.OrderedSimplex

variable {V : Type*} {K : OrderedSimplicialComplex V} {n : ℕ}

/-- The vertices of an ordered simplex are distinct. -/
theorem injective (σ : K.OrderedSimplex n) : Function.Injective σ.1 := by
  intro i j e
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact K.irrefl _ (e ▸ σ.2.1 i j h)
  · exact K.irrefl _ (e ▸ σ.2.1 j i h)

/-- The *vertex set* `{v₀, …, vₙ}` of the ordered `n`-simplex with vertices `v₀ < v₁ < ⋯ < vₙ`.

See more: barrett-westbury-pl-invariants p.2 -/
def vertices (σ : K.OrderedSimplex n) : Finset V :=
  Finset.univ.map ⟨σ.1, injective σ⟩

/-- The *face* `∂ᵢσ` of the ordered simplex `σ` with vertices `v₀ < v₁ < ⋯ < vₙ₊₁`, obtained by
omitting the vertex `vᵢ`.  The other vertices keep their order.

See more: barrett-westbury-pl-invariants p.2 -/
def face (σ : K.OrderedSimplex (n + 1)) (i : Fin (n + 2)) : K.OrderedSimplex n :=
  OrderedSimplicialComplex.OrderedSimplex.face σ i

end Published2.OrderedSimplex
