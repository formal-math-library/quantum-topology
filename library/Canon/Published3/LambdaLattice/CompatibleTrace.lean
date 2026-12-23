import Canon.Algebra.Star.TracialState
import Canon.LambdaLattice.Basic
import Canon.LambdaLattice.CommutingSquares

/-!
# Compatible traces on λ-lattices of commuting squares

A λ-lattice of commuting squares has horizontal and vertical conditional expectations between its
algebras, but no trace. When the union of the algebras carries a faithful tracial state that every
one of these expectations preserves, they are the expectations that belong to this trace, and the
lattice together with the trace is a tracial λ-lattice.

## Main definitions

* `Published3.TracialLattice.IsCompatibleTrace L tr`: the functional `tr` is a faithful tracial
  state on the union of the λ-lattice of commuting squares `L`, preserved by its expectations.
-/

namespace Published3.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A **compatible trace** on the λ-lattice of commuting squares `L`: a faithful tracial state on
the union `𝔄` of the algebras `A i j` that is preserved by every horizontal conditional expectation
`A i (j + 1) → A i j` and by every vertical conditional expectation `A i j → A (i + 1) j`.

See more: chen-standard-lambda-lattices p.9 -/
def IsCompatibleTrace (L : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ) : Prop :=
  tr.IsFaithfulTracialState ∧ (∀ i j (x : L.alg i (j + 1)), tr (L.condR i j x) = tr x) ∧
    ∀ i j (x : L.alg i j), tr (L.condL i j x) = tr x

end Published3.TracialLattice
