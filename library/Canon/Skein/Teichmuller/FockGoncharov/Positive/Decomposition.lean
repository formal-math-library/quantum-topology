import Canon.Skein.Teichmuller.FockGoncharov.Positive
import Canon.Skein.Teichmuller.FockGoncharov.PositiveVariety

/-!
# The projections of an ideal triangulation

A configuration of flags at the vertices of an ideal triangulation is taken apart into the triples
of flags at its triangles and an invariant in the Cartan group for each oriented internal edge.

## Main definitions

* `Matrix.SpecialLinearGroup.edgeProjection`: the invariant of an oriented internal edge.
* `Matrix.SpecialLinearGroup.decompositionMap`: the triples at the triangles and the invariants of
  the edges together.
-/

noncomputable section

open MulAction Matrix
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {n : ℕ} {C K : Type*} [Field K]

/-- The invariant of an oriented internal edge of a triangulation with its vertices in `C`, as a
partial map to the Cartan group. The quadrilateral around the edge is `q`, and the edge runs from
`q 0` to `q 2`; the value is `quadrupleEdgeInvariant` of the four flags at the vertices of `q`. The
map is defined where these flags have the form `(B⁻, v⁻¹B⁻, B⁺, uB⁺)` with `v` in `U_*^+` and `u` in
`U_*^-`. -/
def edgeProjection (q : Fin 4 → C) :
    configurationSpace SL(n + 1, K) (FlagVariety n K) C → Part (Fin n → Kˣ) :=
  fun c => ⟨∃ v ∈ upperUnipotentStar n K, ∃ u ∈ lowerUnipotentStar n K,
      configurationSpace.mk ![flagMinus n K, v⁻¹ • flagMinus n K, flagPlus n K,
        u • flagPlus n K] = configurationSpace.comap q c,
    fun _ => quadrupleEdgeInvariant n K (configurationSpace.comap q c)⟩

/-- The map that takes a configuration of flags at the vertices of a triangulation apart: the
triples of flags at the triangles `tri` and the invariants of the internal edges, given by the
quadrilaterals `quad` around them. It is defined where all the invariants are. -/
def decompositionMap {Tri Edge : Type*} (tri : Tri → Fin 3 → C) (quad : Edge → Fin 4 → C) :
    configurationSpace SL(n + 1, K) (FlagVariety n K) C → Part
      ((Tri → configurationSpace SL(n + 1, K) (FlagVariety n K) (Fin 3)) × (Edge → Fin n → Kˣ)) :=
  fun c => ⟨∀ e, (edgeProjection (quad e) c).Dom, fun h =>
    (fun t => triangleProjection (tri t) c, fun e => (edgeProjection (quad e) c).get (h e))⟩

end Matrix.SpecialLinearGroup
