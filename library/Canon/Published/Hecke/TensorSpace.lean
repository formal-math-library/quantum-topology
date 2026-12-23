/-
The representation of the Hecke algebra of type A on tensor space.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.Links.Hecke.JimboRMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Hecke algebra of type A on tensor space

Let `V` be the free module with the basis `e_0, …, e_{N-1}`.  The group algebra of the symmetric
group on `n` letters acts on the tensor power `V^{⊗n}` by permuting the factors.  Jimbo deformed
this action to one of the Hecke algebra with the quadratic relation
`T i * T i = (q - q⁻¹) • T i + 1`: a generator acts on two neighbouring factors by the operator
`QuantumGroup.jimboRMatrix`, which exchanges them up to terms that depend on the order of the basis.
The operators of the Hecke algebra are those that commute with the quantum group of `gl_N` on
`V^{⊗n}`, for generic `q`.

## Main definitions

* `Published.Hecke.tensorRep`: the representation of the Hecke algebra on `V^{⊗n}`.
* `Published.Hecke.exchangeAlgebra`: its image.
* `Published.Hecke.blockSymmetric`: the tensors that are `q`-symmetric in blocks of factors.
-/

namespace Published.Hecke

open TensorProduct QuantumGroup

variable {R : Type*} [CommRing R] (q : Rˣ) (N n : ℕ)

/-- Jimbo's representation of the Hecke algebra `T i * T i = (q - q⁻¹) • T i + 1` of type A on the
tensor power `V^{⊗n}` of the free module `V` of rank `N`: the generator `T i` acts by Jimbo's
R-matrix on the tensor factors `i` and `i + 1` and by the identity on the others.

See more: crampe-d-andecy-fused-braids-centralisers p.27
Convention: the source works over a field; generators and tensor factors are numbered from 0, and the basis of `V` is numbered backwards, as for `QuantumGroup.jimboRMatrix`. -/
noncomputable def tensorRep :
    HeckeAlgebraB R ((q : R) - (q⁻¹ : Rˣ)) 1 n →ₐ[R] Module.End R (⨂[R]^n (Fin N → R)) :=
  HeckeAlgebraB.lift _ _
    (fun i => TensorPower.adjacentOperator R (Fin N → R) n i (jimboRMatrix q N))
    (fun i => by rw [adjacent_mul_self, map_one])
    (fun i j h => TensorPower.adjacentOperator_braid i j h _ (jimboRMatrix_braid q))
    (fun i j h => TensorPower.adjacentOperator_comm i j h _ _)

/-- The image of the Hecke algebra of type A in the endomorphisms of the tensor power `V^{⊗n}`: the
subalgebra that Jimbo's R-matrices on two neighbouring factors generate.  For generic `q` it is the
algebra of the operators that commute with the quantum group of `gl_N`.

See more: crampe-d-andecy-fused-braids-centralisers p.28
Convention: the source works over a field. -/
noncomputable def exchangeAlgebra : Subalgebra R (Module.End R (⨂[R]^n (Fin N → R))) :=
  (tensorRep q N n).range

variable {n} in
/-- The tensors in `V^{⊗n}` that are `q`-symmetric in blocks: the factors are coloured by `c`, a
block is a run of neighbouring factors of one colour, and Jimbo's R-matrix on two neighbouring
factors of one block acts by the scalar `q`.  For blocks of `k₁, …, k_m` factors this is the tensor
product of the quantum symmetric powers of `V` of the degrees `k₁, …, k_m`.

See more: crampe-d-andecy-fused-braids-centralisers p.33
Convention: the source takes the image of the `q`-symmetrisers of the blocks, which exist for generic `q` over a field; it is the common eigenspace that is written here and that makes sense over every ring. -/
noncomputable def blockSymmetric {κ : Type*} (c : Fin n → κ) : Submodule R (⨂[R]^n (Fin N → R)) :=
  ⨅ (i : Fin (n - 1)) (_ : c ⟨i, by omega⟩ = c ⟨i + 1, by omega⟩),
    Module.End.eigenspace (tensorRep q N n (HeckeAlgebraB.T _ _ i)) (q : R)

end Published.Hecke
