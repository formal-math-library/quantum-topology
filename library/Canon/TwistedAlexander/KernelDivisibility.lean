import Canon.TwistedAlexander.Divisibility
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Divisibility of a class restricted to the kernel of a homomorphism

For a class `φ : π → ℤ` and a homomorphism `α : π → G`, Friedl and Vidussi write `φ_α` for the
restriction of `φ` to the kernel of `α` and `div φ_α` for its divisibility.

## Main definitions

* `MonoidHom.kerDivisibility φ α`: the divisibility `div φ_α` of the restriction of `φ` to
  `Ker α`.
-/

namespace MonoidHom

variable {π G : Type*} [Group π] [Group G]

/-- The number `div φ_α`: the divisibility (`MonoidHom.divisibility`) of the restriction `φ_α`
of a homomorphism `φ : π → ℤ` to the kernel of a group homomorphism `α : π → G`. Homomorphisms
to `ℤ` are written multiplicatively, as maps into `Multiplicative ℤ`. So `div φ_α` is the largest
`n` with `φ_α = n ψ` for some homomorphism `ψ : Ker α → ℤ` when `φ_α` is non-trivial, and it is
`0` when `φ_α` is trivial.

See more: friedl-vidussi-twisted-alexander-fibered p.2 -/
noncomputable def kerDivisibility (φ : π →* Multiplicative ℤ) (α : π →* G) : ℕ :=
  (φ.comp α.ker.subtype).divisibility

end MonoidHom
