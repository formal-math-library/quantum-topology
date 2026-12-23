/-
The λ-lattice of commuting squares under a tracial λ-lattice.
-/
import Canon.LambdaLattice.Basic
import Canon.LambdaLattice.CommutingSquares

/-!
# The λ-lattice of commuting squares under a tracial λ-lattice

A tracial λ-lattice is a λ-lattice of commuting squares with a faithful trace on its union that all
the horizontal and vertical expectations preserve. Forgetting the trace leaves a λ-lattice of
commuting squares: the same algebras and Jones projections, and the trace-preserving expectation
onto `A i j` restricted to the neighbours `A i (j + 1)` and `A (i - 1) j`.

* `Published.Subfactor.IsUnderlyingLattice G L`: the λ-lattice of commuting squares `G` is what is
  left of the tracial λ-lattice `L` when its trace is forgotten. Every `L` has exactly one such `G`.
-/

namespace Published.Subfactor

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The λ-lattice of commuting squares `G` is the *underlying lattice* of the tracial λ-lattice `L`:
both have the same algebras, the same Jones projections and the same modulus, and the horizontal
and vertical expectations of `G` are the conditional expectations of `A i (j + 1)` onto `A i j` and
of `A i j` onto `A (i + 1) j` that preserve the trace of `L`.

See more: chen-standard-lambda-lattices p.9 -/
structure IsUnderlyingLattice (G : CommutingSquareLattice 𝔄) (L : LambdaLattice 𝔄) : Prop where
  /-- The algebras are the same. -/
  alg_eq : ∀ i j, G.alg i j = L.alg i j
  /-- The Jones projections are the same. -/
  e_eq : ∀ j, G.e j = L.e j
  /-- The modulus is the same. -/
  modulus_eq : G.modulus = L.modulus
  /-- The horizontal expectation is the trace-preserving one onto `A i j`. -/
  condR_eq : ∀ i j (x : G.alg i (j + 1)), (G.condR i j x : 𝔄) = L.cond i j x
  /-- The vertical expectation is the trace-preserving one onto `A (i + 1) j`. -/
  condL_eq : ∀ i j (x : G.alg i j), (G.condL i j x : 𝔄) = L.cond (i + 1) j x

end Published.Subfactor
