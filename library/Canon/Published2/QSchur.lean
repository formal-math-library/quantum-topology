/-
The q-Schur algebras.
-/
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.Algebra.Algebra.Subalgebra.Pi

/-!
# The q-Schur algebras

The Hecke algebra of type `A` acts on the tensor power `V^{⊗n}` of `V = k^N` by Jimbo's R-matrix on
neighbouring factors.  The q-Schur algebra consists of the endomorphisms that commute with it.

## Main definitions

* `Published2.QSchur.algebra q N n`: the q-Schur algebra `S_q(N, n)`.
* `Published2.QSchur.product q N`: the product of the q-Schur algebras over all `n`.
-/

open scoped TensorProduct

namespace Published2.QSchur

open QuantumGroup

variable {k : Type*} [CommRing k]

/-- The **q-Schur algebra** `S_q(N, n)`: the algebra of the endomorphisms of the tensor power
`V^{⊗n}`, for the free module `V = k^N`, that commute with the action of the Hecke algebra. The
generators of the Hecke algebra act by Jimbo's R-matrix on two neighbouring factors, so these are
the endomorphisms that commute with all of these operators.

See more: standard textbooks
Convention: the generators of the Hecke algebra have the eigenvalues `q` and `-q⁻¹`, so the parameter of Dipper and James is `q²`; any commutative ring `k` with a unit `q`. -/
noncomputable def algebra (q : kˣ) (N n : ℕ) :
    Subalgebra k (Module.End k (⨂[k]^n (Fin N → k))) :=
  Subalgebra.centralizer k (Set.range fun i : Fin (n - 1) =>
    TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N))

/-- The **product of the q-Schur algebras** `S_q(N, n)` over all degrees `n`: the sequences of
endomorphisms of the tensor powers of `k^N` whose terms lie in the q-Schur algebras. It is the
algebra dual to the bialgebra `O_q(M_N)` of quantum matrices, whose part of degree `n` is the
coalgebra dual to `S_q(N, n)`.

See more: standard textbooks -/
noncomputable def product (q : kˣ) (N : ℕ) :
    Subalgebra k (∀ n, Module.End k (⨂[k]^n (Fin N → k))) :=
  Subalgebra.pi Set.univ fun n => algebra q N n

end Published2.QSchur
