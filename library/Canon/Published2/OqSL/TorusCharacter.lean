import Canon.QuantumGroup.OqSL
import Mathlib.Algebra.BigOperators.Fin

/-!
# The torus characters of `O_q(SL_n)`

The diagonal matrices of determinant `1` are points of the quantum group `SL_n`, for every `q`.

## Main definition

* `Published2.OqSL.torusCharacter q d hd`: the evaluation at the diagonal matrix with the entries
  `d i`.
-/

namespace Published2.OqSL

variable {R : Type*} [CommRing R]

/-- The **torus character** of `O_q(SL_n)` that belongs to scalars `d 0, …, d (n - 1)` with product
`1`: the evaluation at the diagonal matrix with these entries, that is the homomorphism of algebras
to the ground ring that sends `x i i` to `d i` and the other generators to `0`.

See more: standard textbooks -/
noncomputable def torusCharacter (q : Rˣ) {n : ℕ} (d : Fin n → R) (hd : ∏ i, d i = 1) :
    (QuantumGroup.OqSL R q n).1 →ₐ[R] R :=
  QuantumGroup.OqSL.lift (fun i j => if i = j then d i else 0)
    (QuantumGroup.rel_diagonal q d (fun _ _ => mul_comm _ _) (List.prod_ofFn.trans hd))

end Published2.OqSL
