import Canon.Lemmas.Links2.GraphHomology.CayleyChain

/-!
# The cycles of the relations of a group

## Main definitions

* `Published2.GraphHomology.relationCycle ν`: the map from the relations among the elements `ν a` of
  a group to the cycles of the Cayley graph.
-/

noncomputable section

namespace Published2.GraphHomology

variable {ι G : Type*} [Group G]

/-- The map from the relations among the elements `ν a` of the group `G` to the cycles of the Cayley
graph.  The relations are the elements of the free group on the indices `a` that the homomorphism to
`G` with `a ↦ ν a` sends to the unit, and a relation goes to the sum of the oriented edges of the
closed edge path that starts at the unit and reads it.

See more: standard notion (Vershik and Dobrynin, Geometrical approach to the free solvable groups,
arXiv:math/0405008, Section 2.1 (Definition 1, Lemma 1); Theorem 2)
See more: wilkes-profinite-rigidity-seifert p.12 -/
def relationCycle (ν : ι → G) : Additive (FreeGroup.lift ν).ker →+ cycles ℤ (Graph.cayley ν) where
  toFun r := ⟨cayleyChain ν 1 r.toMul, cayleyChain_mem_cycles ν 1 r.toMul.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' r s := Subtype.ext (by simp [cayleyChain_mul, MonoidHom.mem_ker.1 r.toMul.2])

end Published2.GraphHomology
