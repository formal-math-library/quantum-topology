/-
The integrals on a ribbon Hopf algebra that give a Hennings invariant.
-/
import Canon.Published3.Hopf.InvariantIntegral

/-!
# Hennings integrals

Let `A` be a ribbon Hopf algebra over a commutative ring `k`, with ribbon element `v`.  The Hennings
invariant of closed oriented 3-manifolds is made from a linear form `χ` on `A`.

* `Published3.IsHenningsIntegral k v χ`: the linear form `χ` is an invariant integral with
  invertible values on `v` and on `v⁻¹`.
-/

namespace Published3

variable (k : Type*) {A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A]

/-- A *Hennings integral* on a ribbon Hopf algebra `A` with ribbon element `v`: a linear form `χ` on
`A` that is a left integral and invariant under the adjoint action of `A`, with `χ v` and `χ v⁻¹`
invertible.  Up to these two scalars, the Hennings invariant of the 3-manifold given by surgery on a
framed link is the value of `χ ⊗ ⋯ ⊗ χ` on the universal invariant of the link.

See more: habiro-bottom-tangles p.82
See more: habiro-bottom-tangles p.83
Convention: `v` is any element of `A` and `v⁻¹` is `Ring.inverse v`, which is `0` when `v` is not invertible. -/
structure IsHenningsIntegral (v : A) (χ : A →ₗ[k] k) : Prop extends IsInvariantIntegral k χ where
  /-- `χ v` is invertible. -/
  isUnit_apply : IsUnit (χ v)
  /-- `χ v⁻¹` is invertible. -/
  isUnit_apply_inverse : IsUnit (χ (Ring.inverse v))

end Published3
