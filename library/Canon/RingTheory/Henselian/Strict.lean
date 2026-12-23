import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Henselian

universe u v

open IsLocalRing

namespace IsLocalRing

/-- *Condition (*)* on a local ring `A` (the Jacobian lifting criterion). Take a system
`f₁, …, fₙ ∈ A[T₁, …, Tₙ]` and a common zero `a₀ ∈ kⁿ` of the reductions `f̄ᵢ ∈ k[T₁, …, Tₙ]`,
`k = A/𝔪_A`, at which the Jacobian `det (∂f̄ᵢ/∂Tⱼ)(a₀)` is nonzero. Then `a₀` lifts to a common
zero `a ∈ Aⁿ` of the `fᵢ` (`aᵢ ↦ a₀ᵢ` in `k`).
Original citation: Milne, Lectures on Étale Cohomology, §4.
See more: Alonso, Coquand, Lombardi, Revisiting Zariski Main Theorem from a constructive point of
view, arXiv:1602.00597, Corollary 4.5 (simple zero: §4.1); Stacks Project, Tag 03QF; Ribet, Stein,
Modular Forms, Hecke Operators, and Modular Abelian Varieties.
Catalogue: nt-def-condition-on-a-local-ring-jacobian-lifting-criterion. -/
def HasJacobianLifting (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (n : ℕ) (f : Fin n → MvPolynomial (Fin n) A) (a₀ : Fin n → ResidueField A),
    (∀ i, MvPolynomial.eval a₀ ((f i).map (residue A)) = 0) →
    (Matrix.of fun i j =>
        MvPolynomial.eval a₀ (MvPolynomial.pderiv j ((f i).map (residue A)))).det ≠ 0 →
    ∃ a : Fin n → A, (∀ i, MvPolynomial.eval a (f i) = 0) ∧ ∀ i, residue A (a i) = a₀ i

end IsLocalRing

/-- A *strictly Henselian local ring* is a Henselian local ring `A` whose residue field `A/𝔪_A`
is separably closed. Equivalently, every monic `f ∈ A[T]` whose reduction `f̄` is separable
splits into linear factors in `A[T]`. Poonen calls a valued field strictly Henselian when its
valuation ring is.
Original citation: Milne, Lectures on Étale Cohomology, p. 36.
See more: Stacks Project, Tag 04GF, part (2); Anschütz, Lecture notes on étale cohomology, Definition
10.15.
Original citation: Poonen, Rational Points on Varieties, Definition B.3.4.
See more: Stacks Project, Tag 04GE, Definition 10.153.1 (2); Anschütz, Lecture notes on étale
cohomology, Definition 10.15; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-strictly-henselian-local-ring. -/
class StrictlyHenselianLocalRing (A : Type u) [CommRing A] : Prop extends HenselianLocalRing A where
  /-- The residue field `A/𝔪_A` is separably closed. -/
  isSepClosed_residueField : IsSepClosed (ResidueField A)

attribute [instance] StrictlyHenselianLocalRing.isSepClosed_residueField

/-- A local `A`-algebra `B` is *a strict Henselization* of the local ring `A` under these
conditions. The map `A → B` is local and `B` is strictly Henselian. Every local homomorphism
`A → C` into a strictly Henselian local ring `C` extends to a local homomorphism `B → C`. Two
such extensions that induce the same map `B/𝔪_B → C/𝔪_C` on residue fields are equal.
Original citation: Milne, Lectures on Étale Cohomology, Definition 4.18.
See more: Stacks Project, Tag 04GQ and Tag 04GU; Ribet, Stein, Modular Forms, Hecke Operators, and
Modular Abelian Varieties; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-strict-henselization-of-a-local-ring. -/
class IsStrictHenselization (A : Type u) (B : Type v) [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] : Prop where
  /-- The structure map `A → B` is a local homomorphism. -/
  isLocalHom_algebraMap : IsLocalHom (algebraMap A B)
  /-- `B` is a strictly Henselian local ring. -/
  strictlyHenselianLocalRing : StrictlyHenselianLocalRing B
  /-- Every local map `A → C` into a strictly Henselian local ring extends to a local `B → C`. -/
  exists_lift : ∀ (C : Type v) [CommRing C] [StrictlyHenselianLocalRing C] (g : A →+* C),
    IsLocalHom g → ∃ h : B →+* C, IsLocalHom h ∧ h.comp (algebraMap A B) = g
  /-- A local extension `B → C` is determined by its map on residue fields. -/
  lift_unique : ∀ (C : Type v) [CommRing C] [StrictlyHenselianLocalRing C] (h₁ h₂ : B →+* C),
    IsLocalHom h₁ → IsLocalHom h₂ → h₁.comp (algebraMap A B) = h₂.comp (algebraMap A B) →
    (∀ b, residue C (h₁ b) = residue C (h₂ b)) → h₁ = h₂
