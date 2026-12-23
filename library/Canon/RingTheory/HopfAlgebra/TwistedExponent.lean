/-
The twisted exponent of a Hopf algebra with bijective antipode.
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The exponent of Etingof and Gelaki

Let `A` be a Hopf algebra whose antipode `S` is bijective.

* `Hopf.twistedSweedlerPower R A hS n`: the map `h ↦ ∑ h₁ S⁻²(h₂) S⁻⁴(h₃) ⋯ S⁻²ⁿ⁺²(hₙ)`,
  a product in the convolution monoid of linear endomorphisms.
* `Hopf.twistedExponent R A hS`: the least `n > 0` for which this map is `h ↦ ε h • 1`, or `0`
  if there is none.

The untwisted notions are `Hopf.sweedlerPower` and `Hopf.exponent`.
-/

open Coalgebra WithConv

namespace Hopf

variable (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  (hS : Function.Bijective (HopfAlgebra.antipode R : A → A))

/-- The `n`-th twisted Sweedler power `h ↦ ∑ h₁ S⁻²(h₂) ⋯ S⁻²ⁿ⁺²(hₙ)`: the convolution product
of the maps `id`, `S⁻²`, …, `S⁻²ⁿ⁺²` in this order, where `S⁻¹` is the inverse of the antipode.
The empty product, for `n = 0`, is `h ↦ ε h • 1`. -/
noncomputable def twistedSweedlerPower : ℕ → A →ₗ[R] A
  | 0 => (1 : WithConv (A →ₗ[R] A)).ofConv
  | n + 1 =>
    (toConv (twistedSweedlerPower n) *
      toConv (((LinearEquiv.ofBijective _ hS).symm.toLinearMap : Module.End R A) ^ (2 * n))).ofConv

/-- The *exponent of Etingof and Gelaki* of a Hopf algebra with bijective antipode `S`: the
least positive `n` with `m_n ∘ (id ⊗ S⁻² ⊗ ⋯ ⊗ S⁻²ⁿ⁺²) ∘ Δ_n` equal to `h ↦ ε h • 1`. When no
such `n` exists it is `0`, standing for infinity. For a group algebra over a nontrivial ring it
is the exponent of the group.

See more: etingof-gelaki-exponent-finite-dimensional p.2
Convention: any commutative semiring in place of the field; bijectivity of the antipode, implicit where the source writes `S⁻²`, is an argument; infinity is recorded as `0`. -/
noncomputable def twistedExponent : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ h : A, twistedSweedlerPower R A hS n h = counit (R := R) h • (1 : A)}

end Hopf
