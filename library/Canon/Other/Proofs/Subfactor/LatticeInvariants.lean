import Canon.Other.Proofs.Lemmas.Subfactor.LatticeRowData

/-!
# The principal graph, depth and amenability of a standard λ-lattice

The first row of a standard λ-lattice gives the principal graph; finite depth and amenability
are read off from it.

## Main definitions

* `Canon.Subfactor.StandardLambdaLattice.principalGraph`
* `Canon.Subfactor.StandardLambdaLattice.HasFiniteDepth`
* `Canon.Subfactor.StandardLambdaLattice.IsAmenable`
-/

noncomputable section

open scoped ENNReal ComplexOrder

namespace Canon.Subfactor.StandardLambdaLattice

variable (L : StandardLambdaLattice)

/-- The principal graph of a standard λ-lattice: the one of the row `A 0 0 ⊂ A 0 1 ⊂ ⋯`.

-/
def principalGraph : PointedGraph :=
  Subfactor.principalGraph (L.rowProj 0) (L.rowIncl 0) (L.isMinimalProjection_one 0)
    L.isTracialMarkovTower_row

/-- The depth of a vertex of the principal graph: the `k` of the algebra `A 0 k` that it comes
from, which is its distance from the base point, so that the parity is the colour in the bipartite
graph. -/
def depth (v : L.principalGraph.V) : ℕ := v.1

/-- A projection of the lattice representing a vertex of the principal graph. -/
def vertexProjection (v : L.principalGraph.V) : L.Alg := (Quotient.out v.2).1

/-- A standard λ-lattice has finite depth if its principal graph has finitely many vertices.


-/
def HasFiniteDepth : Prop :=
  Finite L.principalGraph.V

/-- A standard λ-lattice is amenable if the squared norm of its principal graph is `λ⁻¹`.


-/
def IsAmenable : Prop :=
  L.principalGraph.graphNorm ^ 2 = ENNReal.ofReal L.lam⁻¹

end Canon.Subfactor.StandardLambdaLattice

end
