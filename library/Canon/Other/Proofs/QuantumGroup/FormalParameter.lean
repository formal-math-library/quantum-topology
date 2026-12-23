import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The formal parameter of a quantum group

Over formal power series in `ℏ` the parameter of a Drinfeld–Jimbo quantum group is an exponential
`q = exp (c ℏ)`, and the Cartan part of its R-matrix is the exponential of a bilinear form on
weights.
-/

noncomputable section

open PowerSeries

namespace Canon.QuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The series `exp (c ℏ)`, as a unit of `k⟦ℏ⟧` with inverse `exp (-c ℏ)`: for `c = 1` the
parameter `q = exp ℏ` of a formal quantum group.

-/
def formalExp (c : k) : (PowerSeries k)ˣ where
  val := rescale c (PowerSeries.exp k)
  inv := rescale (-c) (PowerSeries.exp k)
  val_inv := by rw [exp_mul_exp_eq_exp_add]; simp
  inv_val := by rw [exp_mul_exp_eq_exp_add]; simp

/-- The pairing `(μ, ν) ↦ q ^ B(μ, ν) = exp (ℏ B(μ, ν))` of weights given by a bilinear form with
values in the coefficient ring.


-/
def expPairing {X : Type*} [AddCommGroup X] (B : X →ₗ[ℤ] X →ₗ[ℤ] k) (μ ν : X) :
    (PowerSeries k)ˣ :=
  formalExp (B μ ν)

end Canon.QuantumGroup
