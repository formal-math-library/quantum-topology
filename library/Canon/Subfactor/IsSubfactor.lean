import Canon.Subfactor.Factor

/-!
# Subfactors

A factor is a von Neumann algebra whose centre consists of the scalar multiples of the identity.
A subfactor is an inclusion `N ⊆ M` of one factor in another.

Both algebras are von Neumann algebras on one Hilbert space, in Mathlib's sense, so that `N` is a
von Neumann subalgebra of `M` with the same unit exactly when `N ≤ M`.

## Main definition

* `Subfactor.IsSubfactor N M`: `N ⊆ M` is a subfactor.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pair `N`, `M` of von Neumann algebras on the Hilbert space `H` is a subfactor: `N` is
contained in `M`, and `N` and `M` are factors, that is, the centre of each of them consists of
the scalar multiples of the identity (`VonNeumannAlgebra.IsFactorB`). No condition is put on the
type of the factors or on the index of `N` in `M`.

See more: egno-tensor-categories p.210
See more: muger-subfactors-categories-i p.51
Convention: `N` and `M` act on the same Hilbert space, so a von Neumann subalgebra of `M` is a von Neumann algebra `N ≤ M` and has the unit of `M`; the index that the source names is not part of the notion. -/
def IsSubfactor (N M : VonNeumannAlgebra H) : Prop :=
  N ≤ M ∧ N.IsFactorB ∧ M.IsFactorB

end Subfactor
