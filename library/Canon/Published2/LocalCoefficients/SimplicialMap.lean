import Canon.Published2.LocalCoefficients.Simplicial

/-!
# Change of coefficients for simplicial chains

A map of systems of local coefficients on a triangulated space acts on the simplicial chains with
local coefficients, simplex by simplex.

## Main definitions

* `Published2.LocalCoefficients.simplicialMap φ T n`: the map of simplicial `n`-chains.
-/

universe u v w

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {L M : LocalSystem.{u, v, w} R X}

/-- The **map of simplicial chains** induced by a map `φ : L ⟶ M` of systems of local coefficients
on a triangulated space.  The coefficient of a simplex lies in the fibre over its first vertex, and
the map replaces it by its image under `φ` in the fibre of `M` over that vertex.

Original citation: Steenrod, Homology with local coefficients.
See more: Friedman, Singular intersection homology (after Steenrod, 1943) -/
def simplicialMap (φ : L ⟶ M) (T : TriangulationB X) (n : ℕ) :
    SimplicialChain L T n →ₗ[R] SimplicialChain M T n :=
  DFinsupp.mapRange.linearMap fun s => (φ.app ⟨T.vertex (s.vertex 0)⟩).hom

end Published2.LocalCoefficients
