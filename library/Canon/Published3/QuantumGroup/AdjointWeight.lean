/-
Weight spaces of a quantum group under the adjoint action of its torus.
-/
import Canon.QuantumGroup.Restricted
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# The weights of the elements of a quantum group

Let `U` be Lusztig's quantum group with divided powers at a unit `ζ` of a commutative ring.  The
elements `K μ` of its torus part act on `U` by conjugation.  An element `x` of `U` has weight `wt`
when `K μ x K μ⁻¹ = ζ ^ (wt μ) x` for all `μ`.  The divided power `E_i^(n)` has weight `n α_i` and
`F_i^(n)` has weight `-n α_i`, where `α_i` takes the value `⟨μ, α_i⟩` at `μ`.

## Main definitions

* `Published3.adjointWeightSpace R B ζ wt`: the elements of weight `wt`.
-/

namespace Published3

open _root_.QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- The weight space `U_wt` of Lusztig's quantum group `U` at `ζ` for the adjoint action of its
torus part: the elements `x` on which every `K μ` acts by conjugation as multiplication by
`ζ ^ (wt μ)`, that is, `K μ x = ζ ^ (wt μ) x K μ`.  For `wt μ = ∑ δ_i ⟨μ, α_i⟩` these are the
elements of weight `δ = ∑ δ_i α_i` in the root lattice.

See more: balagovic-kolb-universal-k-matrix p.12
Convention: the form with divided powers over any commutative ring and at any unit, where the source has a generic parameter; at a root of unity different weights can have the same weight space. -/
def adjointWeightSpace (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ) (wt : Λ →+ ℤ) :
    Submodule B (RestrictedUq R B ζ) where
  carrier := {x | ∀ μ, RestrictedUq.K R B ζ μ * x =
    ((ζ ^ wt μ : Bˣ) : B) • (x * RestrictedUq.K R B ζ μ)}
  add_mem' hx hy μ := by rw [mul_add, hx μ, hy μ, add_mul, smul_add]
  zero_mem' μ := by rw [mul_zero, zero_mul, smul_zero]
  smul_mem' c x hx μ := by
    rw [Algebra.mul_smul_comm, hx μ, smul_comm, Algebra.smul_mul_assoc]

end Published3
