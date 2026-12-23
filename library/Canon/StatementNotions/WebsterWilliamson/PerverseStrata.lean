import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.StatementNotions.WebsterWilliamson.ConstructibleStrata
import Canon.StatementNotions.WebsterWilliamson.StrataSystem
import Mathlib.Topology.KrullDimension

/-!
# Complexes of Weil sheaves that are perverse along the strata of a closed braid

The space of a closed braid is decomposed into strata, products of orbits of parabolic groups. The
degrees of the cohomology of a complex on the strata decide whether it is perverse.

## Main definitions

* `WebsterWilliamson.stratumDim k J`: the dimension of a stratum.
* `WebsterWilliamson.Weil.IsPerverseAlongStrata K`: the complex `K` of Weil sheaves is perverse
  along the strata.
-/

open CategoryTheory

namespace WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The dimension of the stratum of a set `J` of crossings, as a subset of the space of the closed
braid. -/
noncomputable def stratumDim (k : Type) [Field k] (J : Finset (Fin w.length)) : WithBot ℕ∞ :=
  topologicalKrullDim (braidStack.stratum (braidStack.universalPoint w k) J)

namespace Weil

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The complex `K` of Weil sheaves is perverse, for the partition of the space of the closed braid
into the orbits of the parabolic groups: for every stratum of dimension `d` with the inclusion `i`
the cohomology sheaves of `i^* K` vanish in the degrees above `-d`, and those of `i^! K` vanish in
the degrees below `-d`. The dimension is that in the space, not in its quotient: a complex on the
quotient is perverse, if it is perverse on the space.

See more: bbd-faisceaux-pervers p.59
See more: bbd-faisceaux-pervers p.57
See more: bbd-faisceaux-pervers p.58
See more: bbd-faisceaux-pervers p.62
See more: webster-williamson-geometric-construction-colored p.10
Convention: setting: the space of a closed braid, with the orbits of the parabolic groups as strata and the middle perversity `-dim S` in this space, not in its quotient. As in 2.1.5, complexes need not be constructible; `IsPerverse` asks for this. `i^* K` and `i^! K` are extended by zero to the whole stack. -/
def IsPerverseAlongStrata :
    ObjectProperty (DerivedCategory.Plus (WeilSystem (braidStack w k) F R)) := fun K ↦
  ∀ (J : Finset (Fin w.length)) (d : ℕ), stratumDim k J = d →
    (stratumPart J false K).IsLE (-d) ∧ (stratumPart J true K).IsGE (-d)

end WebsterWilliamson.Weil
