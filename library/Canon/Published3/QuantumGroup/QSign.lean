/-
The quantum sign of a sequence.
-/
import Canon.QuantumGroup.QuantumDeterminant

/-!
# The quantum sign

A quantum group of type `SL_n` preserves a linear form on the `n`-th tensor power of its vector
representation, the quantum analogue of the determinant of `n` vectors.  Its values on tensors of
basis vectors are the quantum signs `Published3.qSign` of sequences of `n` indices.  For the quantum
matrices `QuantumGroup.IsQMatrix q` of this library they are the signs at `q⁻¹`.
-/

namespace Published3

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The **quantum sign** of a sequence `f` of `n` indices from `0` to `n - 1`: `(-q) ^ ℓ(f)` with
the number `ℓ(f)` of inversions of `f` if `f` is a permutation, and `0` if an index is repeated.  It
is the value `T_-(e_{f 0} ⊗ ⋯ ⊗ e_{f (n - 1)})` of the linear form `T_-` of the source.

See more: sikora-skein-theory-su p.11
Convention: indices from `0`; `q` is any element of any commutative ring; the linear form preserved by the quantum matrices `QuantumGroup.IsQMatrix q` has the values `qSign q⁻¹`. -/
def qSign (q : R) (f : Fin n → Fin n) : R :=
  if Function.Injective f then (-q) ^ QuantumGroup.inversions f else 0

end Published3
