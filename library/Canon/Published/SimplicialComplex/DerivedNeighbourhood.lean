/-
The derived neighbourhood of a set of vertices of a simplicial complex.
-/
import Canon.DefectTQFT.Orbifold.DualStratification

/-!
# Derived neighbourhoods

A set `S` of vertices of a simplicial complex `K` spans a full subcomplex. In the barycentric
subdivision of `K` this subcomplex has a thin neighbourhood, the union of the closed simplices that
meet it, which is used to build regular neighbourhoods in piecewise linear topology.

## Main definition

* `Published.SimplicialComplex.derivedNeighbourhood K S`: the derived neighbourhood of `S` in `K`.
-/

namespace Published.SimplicialComplex

variable {V : Type*}

/-- The *derived neighbourhood* of a set `S` of vertices of a simplicial complex `K`. It is the full
subcomplex of the barycentric subdivision of `K` on the barycentres of the simplices of `K` that
have a vertex in `S`.

See more: standard textbooks
Convention: the neighbourhood is the simplicial complex, not the polyhedron that it triangulates, and the subdivision is the barycentric one; it is a neighbourhood of the full subcomplex of `K` on `S`. -/
def derivedNeighbourhood (K : PreAbstractSimplicialComplex V) (S : Set V) :
    PreAbstractSimplicialComplex (Finset V) where
  faces := {c ∈ (DefectTQFT.barycentricSubdivision K).faces | ∀ s ∈ c, ∃ v ∈ s, v ∈ S}
  isRelLowerSet_faces := by
    intro c hc
    have h := (DefectTQFT.barycentricSubdivision K).isRelLowerSet_faces hc.1
    exact ⟨h.1, fun d hdc hd => ⟨h.2 hdc hd, fun s hs => hc.2 s (hdc hs)⟩⟩

end Published.SimplicialComplex
