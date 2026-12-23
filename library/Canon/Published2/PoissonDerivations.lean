/-
The Poisson structures of commuting derivations.
-/
import Canon.Lemmas.Poisson.DerivationFamily

/-!
# Poisson structures of commuting derivations

Let `δ` be a finite family of derivations of a commutative algebra `A`, which commute with each
other, as the partial derivatives of a polynomial algebra do. An alternating matrix `Ω` of scalars
gives the constant Poisson structure `{a, b} = ∑ i j, Ω i j • (δ i a * δ j b)` of `A`. For two
derivations the coefficient may be any element of `A`.

## Main definitions

* `Published2.PoissonDerivations.bracket`: the bilinear map `∑ i j, Ω i j • (δ i a * δ j b)`.
* `Published2.PoissonDerivations.constant`: the constant Poisson structure.
* `Published2.PoissonDerivations.planar`: the Poisson structure of two derivations and a
  coefficient.
-/

noncomputable section

namespace Published2.PoissonDerivations

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The **bracket of a constant bivector**: for a finite family `δ` of derivations of a commutative
algebra `A` and a matrix `Ω` of scalars, the bilinear map
`(a, b) ↦ ∑ i j, Ω i j • (δ i a * δ j b)` from `A × A` to `A`.

See more: standard textbooks -/
def bracket {ι : Type*} [Fintype ι] (δ : ι → Derivation R A A) (Ω : ι → ι → R) :
    A →ₗ[R] A →ₗ[R] A :=
  PoissonAlgebra.familyBracket δ Ω

/-- The **constant Poisson structure** of an alternating matrix `Ω` of scalars and a finite family
`δ` of commuting derivations of a commutative algebra `A`: the Poisson bracket
`{a, b} = ∑ i j, Ω i j • (δ i a * δ j b)` on `A`.

See more: standard textbooks
Convention: the coordinates of the space are replaced by commuting derivations; on a polynomial algebra with the partial derivatives it is the Poisson structure with `{x i, x j} = Ω i j`. -/
def constant {ι : Type*} [Fintype ι] (δ : ι → Derivation R A A)
    (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) (Ω : ι → ι → R) (hΩ : ∀ i j, Ω i j = -Ω j i)
    (hΩ₀ : ∀ i, Ω i i = 0) : PoissonAlgebra R A :=
  PoissonAlgebra.ofDerivationFamily δ Ω hΩ hΩ₀ hδ

/-- The **Poisson structure of two commuting derivations** `D₁`, `D₂` of a commutative algebra `A`
with coefficient `h` in `A`: the Poisson bracket `{a, b} = h (D₁ a · D₂ b - D₂ a · D₁ b)` on `A`.

See more: standard textbooks
Convention: on the polynomials in `x`, `y` with the partial derivatives it is the Poisson structure of the plane with `{x, y} = h`. -/
def planar (D₁ D₂ : Derivation R A A) (hD : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (h : A) :
    PoissonAlgebra R A :=
  PoissonAlgebra.ofCommutingDerivations D₁ D₂ hD h

end Published2.PoissonDerivations
