import Canon.StatementNotions.WebsterWilliamson.PerverseStrata
import Canon.StatementNotions.WebsterWilliamson.RationalSystem

/-!
# Perverse complexes on the stack of a closed braid

## Main definition

* `WebsterWilliamson.Weil.IsPerverse K`: the complex `K` is perverse, for the partition of the space
  into the orbits of the parabolic groups.
-/

open CategoryTheory

namespace WebsterWilliamson.Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The complex `K` is `S`-perverse, for the partition `S` of the space of the closed braid into the
orbits of the parabolic groups: it is a direct summand of a complex with a lattice that is
constructible and perverse along the orbits. The degrees are compared with the dimensions of the
orbits in the space, not in its quotient by the torus, as is usual for equivariant complexes.

See more: bbd-faisceaux-pervers p.62
See more: bbd-faisceaux-pervers p.63
See more: bbd-faisceaux-pervers p.74
See more: webster-williamson-geometric-construction-colored p.15
Convention: perverse means `S`-perverse, as in 2.1.13, for the partition `S` into the orbits of the parabolic groups, along which the sheaves of closed braids are constructible; for such complexes it is the same as perverse (2.1.14). Complexes that are perverse only for finer partitions are not meant. -/
def IsPerverse : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasLattice (IsConstructibleAlongStrata ⊓ IsPerverseAlongStrata)

end WebsterWilliamson.Weil
