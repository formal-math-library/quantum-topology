import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Concrete tensor categories of operators

Woronowicz's concrete monoidal W*-categories, for the tensor powers of one finite-dimensional
Hilbert space.  The intertwiners between the tensor powers of the fundamental corepresentation of a
compact matrix quantum group form one, and by Tannaka–Krein duality they determine the quantum
group.

## Main definitions

* `ConcreteTensorCategory n`: spaces of operators between the tensor powers of `ℂⁿ`, closed under
  products, adjoints and tensor products.
-/

open Matrix Kronecker

namespace Published.CompactQuantumGroup

/-- A concrete tensor category on the tensor powers of the Hilbert space `ℂⁿ`: for all `k` and `l` a
space of operators from the `k`-th to the `l`-th tensor power, such that products, adjoints and
tensor products of these operators and the identities belong to these spaces.  An operator is given
by its matrix in the standard basis, whose elements are named by the words of length `k` in the
letters `0, …, n - 1`.

Original citation: Woronowicz, Tannaka–Krein duality for compact matrix pseudogroups.
See more: Malacarne, Woronowicz's Tannaka-Krein duality and free orthogonal quantum groups,
arXiv:1602.04807, Theorem 1.1, (1)–(4) (after Woronowicz, 1988)
Convention: the objects are the tensor powers of one Hilbert space, `hom k l` is the space of morphisms from the `k`-th to the `l`-th. -/
structure ConcreteTensorCategory (n : ℕ) where
  /-- The morphisms from the `k`-th to the `l`-th tensor power. -/
  hom (k l : ℕ) : Submodule ℂ (Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ)
  /-- The identities are morphisms. -/
  one_mem (k : ℕ) : 1 ∈ hom k k
  /-- Products of morphisms are morphisms. -/
  mul_mem {k l m : ℕ} {S : Matrix (Fin m → Fin n) (Fin l → Fin n) ℂ}
    {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ} : S ∈ hom l m → T ∈ hom k l → S * T ∈ hom k m
  /-- Adjoints of morphisms are morphisms. -/
  conjTranspose_mem {k l : ℕ} {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ} :
    T ∈ hom k l → Tᴴ ∈ hom l k
  /-- Tensor products of morphisms are morphisms. -/
  tensor_mem {k l k' l' : ℕ} {S : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    {T : Matrix (Fin l' → Fin n) (Fin k' → Fin n) ℂ} : S ∈ hom k l → T ∈ hom k' l' →
      (S ⊗ₖ T).reindex (Fin.appendEquiv l l') (Fin.appendEquiv k k') ∈ hom (k + k') (l + l')

end Published.CompactQuantumGroup
