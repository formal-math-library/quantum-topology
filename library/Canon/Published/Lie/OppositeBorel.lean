/-
Opposite Borel subalgebras of a Lie algebra.
-/
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Solvable

/-!
# Opposite Borel subalgebras

A Borel subalgebra of a semisimple Lie algebra is a maximal solvable subalgebra.  Two of them are
opposite when they have no more in common than a Cartan subalgebra, as the upper and the lower
triangular matrices have: then the one is the sum of the Cartan subalgebra and the root spaces of the
positive roots, the other that of the negative roots.

## Main definitions

* `Published.Lie.IsBorelSubalgebra`: Borel subalgebras.
* `Published.Lie.IsOppositeBorelPair`: pairs of opposite Borel subalgebras.
-/

namespace Published.Lie

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A **Borel subalgebra** of a Lie algebra: a subalgebra that is solvable and is contained in no
larger solvable subalgebra.

See more: standard textbooks
Convention: the notion is meant for finite-dimensional Lie algebras over an algebraically closed field of characteristic zero; the formula is kept for all Lie algebras. -/
def IsBorelSubalgebra (b : LieSubalgebra K L) : Prop :=
  Maximal (fun c : LieSubalgebra K L => LieAlgebra.IsSolvable c) b

/-- Two Borel subalgebras are **opposite** when their intersection is a Cartan subalgebra.

See more: schrader-shapiro-cluster-realization-u p.9
Convention: as for Borel subalgebras, the notion is meant for semisimple Lie algebras over an algebraically closed field of characteristic zero. -/
structure IsOppositeBorelPair (b b' : LieSubalgebra K L) : Prop where
  /-- the first is a Borel subalgebra -/
  isBorelSubalgebra_left : IsBorelSubalgebra b
  /-- the second is a Borel subalgebra -/
  isBorelSubalgebra_right : IsBorelSubalgebra b'
  /-- they meet in a Cartan subalgebra -/
  isCartanSubalgebra : (b ⊓ b').IsCartanSubalgebra

end Published.Lie
