import Canon.RepresentationTheory.FiniteDimensional.Indecomposable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The Kronecker algebra

The finite-dimensional modules over the blocks of the small quantum group of `sl₂` at a root of
unity are classified by representations of the Kronecker quiver, that is by modules over its path
algebra.  Karuo and Korinman pass through a commutative algebra on the way, which they also call
the Kronecker algebra.  The two are kept apart here.

## Main definitions

* `QuantumSl2.KroneckerAlgebra k`: the path algebra of the Kronecker quiver.
* `ComplementaryLemmas.SquareZeroPairAlgebra k`: the commutative algebra `k[X, Y]/(X², Y²)`.
-/

noncomputable section

/-- The Kronecker algebra over `k`: the path algebra of the quiver with two vertices `a` and `b` and
two arrows `X`, `Y` from `a` to `b`.  It has dimension four, it is not commutative, and it has two
simple modules.

Karuo and Korinman give this name to another algebra of dimension four, the commutative algebra
`k[X, Y]/(X², Y²)`.  That one is `ComplementaryLemmas.SquareZeroPairAlgebra k`. -/
abbrev QuantumSl2.KroneckerAlgebra (k : Type*) [Field k] : Type _ :=
  Quiver.PathAlgebra k KroneckerQuiver

/-- The commutative algebra `k[X, Y]/(X², Y²)`, of dimension four with basis `1, X, Y, XY`.  It is
local, so it has one simple module.

Karuo and Korinman call it the Kronecker algebra.  It is not the path algebra of the Kronecker
quiver (`QuantumSl2.KroneckerAlgebra`): only its quotient by `XY` embeds there. -/
abbrev ComplementaryLemmas.SquareZeroPairAlgebra (k : Type*) [Field k] : Type _ :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) k))

end
