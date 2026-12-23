import Canon.CharacterVariety.RepRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Generic points in the sense of Weil

Let `k` be a field and `Ω` a larger field, for instance a universal domain. A prime ideal `P` of
polynomials over `k` that stays prime over `Ω` defines an affine variety `V`. A point with
coordinates in `Ω` is a generic point of `V` over `k` if the polynomials over `k` that vanish at it
are exactly those of `P`: it satisfies no algebraic relation over `k` beyond those that hold on the
whole variety, and all points of `V` are specialisations of it.

Only irreducible sets have generic points, and the representations of a group in `SL₂` may form an
algebraic set with several components. A representation in `SL₂(Ω)` is generic over `k` if the
family of the entries of its matrices is a generic point of one of these components.

## Main definitions

* `Published3.IsGenericPoint P x`: the point `x` is a generic point over `k` of the variety with the
  ideal `P`.
* `Published3.IsGenericRepresentation k ρ`: the representation `ρ` is a generic point over `k` of an
  irreducible component of the `SL₂` representation variety.
-/

namespace Published3

open scoped MatrixGroups

/-- The point `x`, with coordinates in the extension field `Ω` of `k`, is a **generic point** over
`k` of the affine variety with the ideal `P` of polynomials over `k`. Here `P` has to generate a
prime ideal of polynomials over `Ω`, so that its zeros form a variety defined over `k`, and a
polynomial with coefficients in `k` vanishes at `x` if and only if it belongs to `P`.

Original citation: Weil, Foundations of Algebraic Geometry.
See more: Wikipedia, Generic point
Convention: `Ω` may be any extension field of `k`, and there may be infinitely many coordinates; in the classical setting `Ω` is the universal domain, which is algebraically closed, so that the variety is irreducible over all extensions of `k`. -/
def IsGenericPoint {k Ω σ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (P : Ideal (MvPolynomial σ k)) (x : σ → Ω) : Prop :=
  (P.map (MvPolynomial.map (algebraMap k Ω))).IsPrime ∧
    ∀ f : MvPolynomial σ k, MvPolynomial.aeval x f = 0 ↔ f ∈ P

/-- The representation `ρ` of the group `Γ` in `SL₂(Ω)` is **generic over `k`**: the entries of the
matrices `ρ γ`, for all `γ` in `Γ`, form a generic point over `k` of an irreducible component of the
representation variety. This variety is defined by the relations `ρ γ * ρ δ = ρ (γ * δ)` and
`det (ρ γ) = 1`, and its components belong to the minimal prime ideals over the ideal that these
relations generate.

Original citation: Weil, Foundations of Algebraic Geometry.
See more: Wikipedia, Generic point
Convention: a standard treatment speaks of generic points of varieties, which are irreducible; a representation variety with several components has none, and generic points of its components are taken instead. -/
def IsGenericRepresentation (k : Type*) {Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [Group Γ] (ρ : Γ →* SL(2, Ω)) : Prop :=
  ∃ P ∈ (Ideal.span (CharacterVariety.repRelations k Γ)).minimalPrimes,
    IsGenericPoint P fun x : Γ × Fin 2 × Fin 2 => (ρ x.1).1 x.2.1 x.2.2

end Published3
