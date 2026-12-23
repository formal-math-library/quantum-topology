import Canon.Quantum.SiteOperator
import Mathlib.Algebra.Star.Unitary

/-!
# Locality-preserving unitary operators

A unitary operator `U` on a system of finitely many sites moves an observable `O` to `U O U†`. It
preserves locality when this enlarges the support of `O` only to sites nearby: the new support lies
within a fixed distance of the old one, and likewise for the reversed evolution `O ↦ U† O U`. The
distance is the spread of `U`, the radius of the light cone. Circuits of small depth and
translations of a lattice are examples.

## Main definitions

* `Published.Quantum.IsLocalityPreserving`: the unitary operators of spread at most `ρ`.
-/

namespace Published.Quantum

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The unitary operator `U` on a system with sites `X`, and basis states `L x` at the site `x`, is
locality-preserving with spread at most `ρ`, for the function `dist` that gives the distance
between two sites: for every operator `O`, the supports of `U O U†` and of `U† O U` consist of
sites within distance `ρ` of the support of `O`. So both conjugations take an operator supported on
a set `A` of sites to one supported on the `ρ`-neighbourhood of `A`.

See more: bravyi-konig-classification-topologically-protected p.5
Convention: the spread `ρ` is an upper bound; a site may have any finite number of basis states, a qubit having two; the evolution by `U` and the reversed one by `U†` are both bounded. -/
def IsLocalityPreserving (dist : X → X → ℕ) (ρ : ℕ)
    (U : unitary (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))) : Prop :=
  ∀ O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x),
    (∀ b ∈ _root_.Quantum.support (U.1 * O * star U.1),
      ∃ a ∈ _root_.Quantum.support O, dist a b ≤ ρ) ∧
    ∀ b ∈ _root_.Quantum.support (star U.1 * O * U.1),
      ∃ a ∈ _root_.Quantum.support O, dist a b ≤ ρ

end Published.Quantum
