/-
Sweedler powers and the exponent of a bialgebra.
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Sweedler powers and exponents

Let `A` be a bialgebra over a commutative semiring `R`. The linear endomorphisms of `A` form a
monoid under convolution, with unit `h ↦ ε h • 1`. The powers of the identity in this monoid
are the Sweedler powers `h ↦ h₍₁₎ h₍₂₎ ⋯ h₍ₙ₎`; on the group-like elements they are the
ordinary powers.

* `Hopf.sweedlerPower R A n`: the `n`-th Sweedler power map.
* `Hopf.exponent R A`: the least `n > 0` whose Sweedler power map is `h ↦ ε h • 1`, or `0` if
  there is none.
* `Hopf.moduleExponent ρ`: the exponent of a representation `ρ`, the least `n > 0` for which
  every Sweedler power `h^[n]` acts as the scalar `ε h`, or `0` if there is none; the exponent of
  the bialgebra is that of its regular representation.
-/

open Coalgebra WithConv

namespace Hopf

variable (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The `n`-th *Sweedler power* map `h ↦ h^[n] = ∑ h₍₁₎ h₍₂₎ ⋯ h₍ₙ₎` of a bialgebra: the
`n`-th power of the identity map in the convolution monoid of linear endomorphisms. So the
`0`-th power is `h ↦ ε h • 1` and the first is the identity.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
Convention: any bialgebra over a commutative semiring; `n = 0` gives the convolution unit `h ↦ ε h • 1`. -/
noncomputable def sweedlerPower (n : ℕ) : A →ₗ[R] A :=
  (toConv (LinearMap.id (R := R) (M := A)) ^ n).ofConv

/-- The *exponent* of a bialgebra: the least positive `n` with
`∑ h₍₁₎ h₍₂₎ ⋯ h₍ₙ₎ = ε h • 1` for every `h`, that is, the exponent of the regular
representation. When no such `n` exists the exponent is `0`, standing for infinity. For a group
algebra over a nontrivial ring it is the exponent of the group.

See more: ksz-higher-frobenius-schur-indicators p.15
Convention: Kashina's exponent, by Sweedler powers of the identity, for any bialgebra; Etingof and Gelaki's definition, twisted by the square of the antipode, agrees with it in the involutory case only; infinity is recorded as `0`. -/
noncomputable def exponent : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∀ h : A, sweedlerPower R A n h = counit (R := R) h • (1 : A)}

/-- The exponent `exp V` of a representation `ρ` of a bialgebra `A` on a module `V`: the least
positive `n` such that the Sweedler power `h^[n]` of every `h` acts on `V` as the scalar `ε h`.
When no such `n` exists the exponent is `0`, standing for infinity. The exponent of the regular
representation is `Hopf.exponent R A`; for a group algebra it is the exponent of the image of
the group among the invertible endomorphisms of `V`.

See more: ksz-higher-frobenius-schur-indicators p.15
Convention: any bialgebra over a commutative semiring and any representation, with the same untwisted Sweedler powers as `Hopf.exponent`; infinity is recorded as `0`, and the zero module has exponent `1`. -/
noncomputable def moduleExponent {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
    [AddCommMonoid V] [Module R V] (ρ : A →ₐ[R] Module.End R V) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∀ (h : A) (v : V), ρ (sweedlerPower R A n h) v = counit (R := R) h • v}

end Hopf
