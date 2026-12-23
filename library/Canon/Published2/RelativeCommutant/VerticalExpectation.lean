/-
The vertical expectations of the lattice of higher relative commutants of a subfactor.
-/
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant

/-!
# The vertical expectations of the higher relative commutants

The relative commutants `(T i)' ∩ T j` of a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` form a lattice, increasing
in `j` and decreasing in `i`.  Two families of conditional expectations belong to it: the horizontal
ones, which lower `j` and preserve the trace (`Subfactor.IsTraceExpectation`), and the vertical
ones, which raise `i`.

## Main definition

* `Published2.RelativeCommutant.IsVerticalExpectation`: a map restricts to the vertical expectation
  of `(T i)' ∩ T j` onto `(T (i + 1))' ∩ T j`.
-/

namespace Published2.RelativeCommutant

open Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `T 0 ⊆ T 1 ⊆ T 2 ⊆ ⋯` be a Jones tower of `N ⊆ M` with Jones projections `e` and trace `tr`,
and let `i < j`.  The map `E` restricts to the *vertical expectation* of the higher relative
commutants, from `(T i)' ∩ T j` onto `(T (i + 1))' ∩ T j`: it is the conditional expectation of the
commutant of `T i` onto the commutant of `T (i + 1)`, which sends `x` to `τ • ∑ k, a k * x * b k`.
Here `τ = tr (e 1)` is the inverse of the index, and `a`, `b` are dual bases of `T (i + 1)` over
`T i`, that is, finite families in `T (i + 1)` with `∑ k, a k * e (i + 1) * b k = 1`; the values are
the same for all dual bases.

See more: jones-planar-algebras-i p.82
See more: chen-standard-lambda-lattices p.8
Convention: the inclusion need not be extremal, and if it is not, the expectation does not preserve `tr`; Jones's basis `b` is the case of the dual bases `b`, `star b`; values of `E` outside `(T i)' ∩ T j` play no role. -/
def IsVerticalExpectation (N M : VonNeumannAlgebra H) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B)
    (tr : B →ₗ[ℂ] ℂ) (i j : ℕ) (E : B → B) : Prop :=
  IsJonesTower N M T e tr ∧ i < j ∧ ∃ (n : ℕ) (a b : Fin n → B),
    (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
    ∑ k, a k * e (i + 1) * b k = 1 ∧
    ∀ x ∈ relativeCommutant (T i) (T j), E x = tr (e 1) • ∑ k, a k * x * b k

end Published2.RelativeCommutant
