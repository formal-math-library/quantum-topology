import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup

/-!
# Completed tensor powers of the quantum group over formal power series

The `n`-th completed tensor power of `U_ℏ` over `k[[ℏ]]`, presented, as `U_ℏ` is, by series over
the tensor power of the free algebra modulo the closed ideal of the relations in the legs.

## Main definitions

* `Canon.FormalQuantumGroup.TensorPower`: the completed tensor power.
* `Canon.FormalQuantumGroup.tensorMk`: the quotient map to it.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (a : I → I → ℤ) (d : I → kˣ)

/-- The `n`-th completed tensor power `U_ℏ ⊗̂ ⋯ ⊗̂ U_ℏ` over `k[[ℏ]]`: the `ℏ`-adic completion of
the tensor power of `U_ℏ`, whose factors commute with one another.



-/
def TensorPower (n : ℕ) : Type _ := (relationIdeal d a n).ringCon.Quotient

variable {a d} {n : ℕ}

instance : Ring (TensorPower a d n) := inferInstanceAs (Ring (RingCon.Quotient _))

instance : Algebra k (TensorPower a d n) := inferInstanceAs (Algebra k (RingCon.Quotient _))

variable (a d) in
/-- The class of a series over the tensor power of the free algebra. -/
def tensorMk : PowerSeries (⨂[k] _ : Fin n, Free I k) →ₐ[k] TensorPower a d n :=
  RingCon.mkₐ k _

/-- A series of scalars acts as its class. -/
instance : Algebra (PowerSeries k) (TensorPower a d n) :=
  RingHom.toAlgebra' ((tensorMk a d).toRingHom.comp scalarSeries) fun r x ↦ by
    obtain ⟨y, rfl⟩ : ∃ y, tensorMk a d y = x := Quotient.exists_rep x
    change tensorMk a d (scalarSeries r) * tensorMk a d y =
      tensorMk a d y * tensorMk a d (scalarSeries r)
    rw [← map_mul, ← map_mul]
    congr 1
    ext m : 1
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    simp [scalarSeries, Algebra.commutes]

theorem tensorMk_eq_tensorMk_iff {x y : PowerSeries (⨂[k] _ : Fin n, Free I k)} :
    tensorMk a d x = tensorMk a d y ↔ x - y ∈ relationIdeal d a n :=
  Quotient.eq''.trans (TwoSidedIdeal.rel_iff _ _ _)

theorem tensorMk_surjective : Function.Surjective (tensorMk (n := n) a d) := fun x ↦
  Quotient.exists_rep x

end Canon.FormalQuantumGroup

end
