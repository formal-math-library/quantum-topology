/-
The expansion algorithm for q-characters along an order of the monomials.
-/
import Canon.QuantumGroup.QuantumAffineAlgorithm

/-!
# The algorithm along an order of the monomials

The algorithm of Frenkel and Mukhin needs an order only to decide which monomial is expanded next:
one all of whose higher monomials have been expanded.  Along a total order of the weights these
are the runs of `QuantumAffine.AlgorithmReaches`; along the order in which `n < m` when `m` is `n`
times one or more factors `A_{i,a}` they are the runs used by Hernandez and Leclerc, and every
run along an order of the weights is one of them.

## Main definitions

* `QuantumAffine.IsAProductBelow`: the order of monomials by their quotients.
* `QuantumAffine.CanExpandAlong R`: the monomials that may be expanded next along `R`.
* `QuantumAffine.ReachesAlong R`: the states that the runs along `R` reach.
-/

namespace QuantumGroup

namespace QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The monomial `n` is lower than `m`: they differ and `m` is `n` times a monomial in the
`A_{i,a}`.

See more: hernandez-leclerc-cluster-algebras-quantum p.16
Convention: the strict order belonging to the partial order `≤` of the page; monomials are exponent vectors, so products are sums, and `aProduct β` is the product of the `A_{i,a}` with exponents `β`. -/
def IsAProductBelow (n m : I × ℂˣ →₀ ℤ) : Prop :=
  n ≠ m ∧ ∃ β, n + aProduct C q β = m

/-- With the monomials ordered by `R`, where `R n m` means that `n` is below `m`, the monomial `m`
may be expanded next when it occurs, has not been expanded and every monomial above it that
occurs has been expanded.

See more: frenkel-mukhin-combinatorics-q-characters p.26
See more: hernandez-leclerc-cluster-algebras-quantum p.18
Convention: a generalisation: `R` is any relation. A total order of the weights, read on monomials through their weights, gives exactly `CanExpand` of the first page (tested); the second page goes along the order `IsAProductBelow`. -/
def CanExpandAlong (R : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → Prop)
    (S : _root_.QuantumAffine.Algorithm.State I) (m : I × ℂˣ →₀ ℤ) : Prop :=
  m ∉ S.done ∧ S.s m ≠ 0 ∧ ∀ m', R m m' → S.s m' ≠ 0 → m' ∈ S.done

/-- The states reached from the monomial `top` by the runs of the algorithm along the order `R`
of the monomials, with the number of steps: each step expands in all directions an admissible
monomial that may be expanded next.

See more: frenkel-mukhin-combinatorics-q-characters p.26
See more: hernandez-leclerc-cluster-algebras-quantum p.18
Convention: a generalisation: `R` is any relation. A total order of the weights gives exactly the runs `AlgorithmReaches` of the first page (tested); the second page goes along `IsAProductBelow`. One step for each monomial. -/
inductive ReachesAlong (R : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → Prop) (top : I × ℂˣ →₀ ℤ) :
    _root_.QuantumAffine.Algorithm.State I → ℕ → Prop
  | start : ReachesAlong R top (_root_.QuantumAffine.Algorithm.start top) 0
  | step {S S' : _root_.QuantumAffine.Algorithm.State I} {k : ℕ} {m : I × ℂˣ →₀ ℤ} :
      ReachesAlong R top S k → CanExpandAlong R S m →
      IsExpansion C q S m S' → ReachesAlong R top S' (k + 1)

end QuantumAffine

end QuantumGroup
