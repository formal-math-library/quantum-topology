import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Links2.Bordism.PontryaginNumber

/-!
# The first Pontryagin number on the bordism group

Cobordant closed oriented four-manifolds have the same first Pontryagin number, and the number is
additive for disjoint unions.

## Main definitions

* `Published2.BordismGroup.pontryaginHom`: the homomorphism `Ω₄ → ℝ`.
-/

namespace Published2.BordismGroup

/-- The **first Pontryagin number** as a homomorphism from the oriented bordism group `Ω₄` to the
real numbers: it sends the class of a closed oriented four-manifold `M` to `p₁[M]`.

Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: standard notion (Miller, Lectures on Algebraic Topology) -/
noncomputable def pontryaginHom : BordismB.BordismGroup 4 →+ ℝ :=
  BordismB.BordismGroup.lift Bordism.pontryaginNumber
    (fun _ _ => Bordism.pontryaginNumber_eq_of_bordism) Bordism.pontryaginNumber_sum

end Published2.BordismGroup
