/-
Oriented singular 3-manifolds of Barrett and Westbury, with ordered simplices.
-/
import Canon.Published2.OrderedSimplex
import Canon.SimplicialComplex.SingularManifold

/-!
# Oriented singular manifolds

Barrett and Westbury define their state sum on simplicial complexes of dimension three whose
simplices are ordered and whose tetrahedra are oriented.  With its vertices `v₀ < v₁ < v₂ < v₃` in
order, a tetrahedron is then either `+(v₀v₁v₂v₃)` or `-(v₀v₁v₂v₃)`.

## Main definitions

* `Published2.OrientedSingularManifold V`: the oriented singular manifolds with vertices in `V`.
-/

namespace Published2

/-- An *oriented singular manifold* of dimension three with vertices in `V`, given by an ordered
simplicial complex.  The complex is finite of dimension at most three; edges are linked by circles
and triangles by pairs of points.  Every tetrahedron carries a sign, `1` for `+(v₀v₁v₂v₃)` and `-1`
for `-(v₀v₁v₂v₃)`.  The face `∂ᵢ` of the tetrahedron `±(v₀v₁v₂v₃)`, opposite to `vᵢ`, gets the sign
`±(-1)ⁱ` from it, and the two tetrahedra at a triangle give it opposite signs.

See more: barrett-westbury-pl-invariants p.19
See more: barrett-westbury-pl-invariants p.3 -/
structure OrientedSingularManifold (V : Type*) [DecidableEq V] extends
    OrderedSimplicialComplex V where
  /-- The complex is a singular manifold. -/
  isSingularManifold : toPreAbstractSimplicialComplex.IsSingularManifold
  /-- The sign of a tetrahedron. -/
  sign : toOrderedSimplicialComplex.OrderedSimplex 3 → ℤˣ
  /-- Two tetrahedra that have a triangle in common give it opposite signs. -/
  sign_face : ∀ (σ τ : toOrderedSimplicialComplex.OrderedSimplex 3) (i j : Fin 4), σ ≠ τ →
    OrderedSimplex.face σ i = OrderedSimplex.face τ j →
      sign σ * (-1) ^ (i : ℕ) = -(sign τ * (-1) ^ (j : ℕ))

end Published2
