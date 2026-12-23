/-
The class at a point of the image of an oriented ordered gluing.
-/
import Canon.TopManifold.SimplicialVolume
import Canon.Topology.Triangulation.OrderedGluing

/-!
# The local class of a map from a glued space

A map from an ordered gluing with signs sends the signed sum of the tetrahedra to a chain, whose
class modulo the complement of a point measures the local degree of the map there.

## Main definitions

* `OrderedGluing.simplexMap`: the closed tetrahedra in the glued space, as continuous maps.
* `OrderedGluing.localClass`: the class at a point of the image of the signed tetrahedra.
-/

noncomputable section

open AlgebraicTopology

namespace OrderedGluing

/-- The `t`-th closed tetrahedron as a singular simplex of the glued space. -/
def simplexMap (K : OrderedGluing) (t : Fin K.numTet) : C(stdSimplex ℝ (Fin 4), K.Space) :=
  ⟨K.toSpace t, continuous_quot_mk.comp (Continuous.prodMk_right t)⟩

/-- The class in `H₃(Y, Y ∖ {y})` of the image `∑ εₜ g_*[t]` of the signed tetrahedra under a map
`g` of the glued space. When the signs are those of an orientation the chain has boundary zero,
and this is the image of the fundamental class in the homology at `y`.

See more: standard textbooks
Convention: a chain that is not a cycle modulo the complement of the point is given the class `0`. -/
def localClass (K : OrderedGluing) (ε : Fin K.numTet → ℤ) {Y : Type} [TopologicalSpace Y]
    (g : C(K.Space, Y)) (y : Y) :
    relativeHomology ℤ (Set.univ : Set Y) {y}ᶜ (Set.subset_univ _) 3 :=
  relativeHomology.ofChain ℤ Set.univ {y}ᶜ (Set.subset_univ _) 3
    (∑ t, ε t • singularChainComplexB.ofSimplex ℤ 3
      ⟨fun x => ⟨g (K.simplexMap t x), Set.mem_univ _⟩,
        (g.continuous.comp (K.simplexMap t).continuous).subtype_mk _⟩)

end OrderedGluing

end
