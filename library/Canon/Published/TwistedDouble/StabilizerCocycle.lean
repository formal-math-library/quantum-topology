/-
The 2-cocycles of the centralizers of a group with a 3-cocycle.
-/
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The 2-cocycles of centralizers

A 3-cocycle `ω` of a group `G` gives a 2-cocycle `α_g` on the centralizer of each element `g` of `G`.
The modules over the twisted quantum double `D^ω G` are built from projective representations of the
centralizers with these cocycles.

## Main definition

* `Published.TwistedDouble.stabilizerCocycle ω g`: the 2-cocycle `α_g`.
-/

namespace Published.TwistedDouble

/-- The 2-cocycle `α_g (x, y) = ω (g, x, y) ω (x, g, y)⁻¹ ω (x, y, g)` on the centralizer of an
element `g` of a group `G`, for a 3-cocycle `ω` of `G`.

See more: mignard-schauenburg-modular-categories-are p.6
Convention: `ω` may be any function of three elements of `G`, with values in any commutative group. -/
def stabilizerCocycle {G M : Type*} [Group G] [CommGroup M] (ω : G × G × G → M) (g : G)
    (x y : Subgroup.centralizer {g}) : M :=
  ω (g, x, y) * (ω (x, g, y))⁻¹ * ω (x, y, g)

end Published.TwistedDouble
