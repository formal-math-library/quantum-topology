import Canon.FieldTheory.MaxCyclotomicReal
import Canon.NumberTheory.TotallyPositive
import Canon.TensorCat.GlobalDim
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Squared norms and the global dimension of a fusion category

The squared norms of the simple objects and the global dimension of a fusion category in
characteristic zero are totally positive cyclotomic integers; the ideal of the global dimension,
and for a braided category that of each squared norm, is fixed by Galois automorphisms.
-/

universe w v u

namespace StandardForms.GlobalDimension

open CategoryTheory MonoidalCategory TensorCat

/-- **Arithmetic of squared norms and of the global dimension** (Drinfeld, Gelaki, Nikshych,
Ostrik, §2.4.2). Let `C` be a fusion category over an algebraically closed field `k` of
characteristic zero.

* Every simple object `X` is isomorphic to its double dual, all such isomorphisms give the same
  product `d₊ d₋ = |X|²`, and this scalar lies in `k_cyc^R`, is an algebraic integer and is
  totally positive.
* The global dimension lies in `k_cyc^R`, is a totally positive algebraic integer, and equals
  the sum of the products `d₊ d₋` for all choices of one simple object from each class and of
  isomorphisms of these objects with their double duals.
* For every automorphism `σ` of `k` the quotient `σ (dim C) / dim C` and its inverse are
  algebraic integers, and every automorphism of the algebraic closure `ℚ̄` of `ℚ` in `k` maps
  the ideal that `dim C` generates in the ring of algebraic integers onto itself.
* If `C` has a braiding, the same two properties hold for the squared norm of each simple
  object.

Catalogue: qt-thm-w-std-global-dimension-is-a-totally-positive-algebraic-integer-ind -/
theorem squaredNorm_globalDim_arithmetic (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] :
    (∀ (X : C) [Simple X], Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) ∧
        (∀ ψ : X ≅ ((Xᘁ : C)ᘁ : C), squaredNormOf k ψ = squaredNorm k X) ∧
        squaredNorm k X ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (squaredNorm k X) ∧
        IsTotallyPositiveB (squaredNorm k X)) ∧
      (globalDim k C ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (globalDim k C) ∧
        IsTotallyPositiveB (globalDim k C) ∧
        ∀ (S : SimpleClass C → C) [∀ a, Simple (S a)], (∀ a, SimpleClass.mk (S a) = a) →
          ∀ ψ : ∀ a, S a ≅ (((S a)ᘁ : C)ᘁ : C),
            ∑ᶠ a, squaredNormOf k (ψ a) = globalDim k C) ∧
      ((∀ σ : k ≃+* k, IsIntegral ℤ (σ (globalDim k C) / globalDim k C) ∧
          IsIntegral ℤ (σ (globalDim k C) / globalDim k C)⁻¹) ∧
        ∃ d : integralClosure ℤ (algebraicClosure ℚ k),
          ((d : algebraicClosure ℚ k) : k) = globalDim k C ∧
          ∀ τ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k,
            (Ideal.span {d}).map (τ.restrictScalars ℤ).mapIntegralClosure = Ideal.span {d}) ∧
      (Nonempty (BraidedCategory C) → ∀ (X : C) [Simple X],
        (∀ σ : k ≃+* k, IsIntegral ℤ (σ (squaredNorm k X) / squaredNorm k X) ∧
          IsIntegral ℤ (σ (squaredNorm k X) / squaredNorm k X)⁻¹) ∧
        ∃ d : integralClosure ℤ (algebraicClosure ℚ k),
          ((d : algebraicClosure ℚ k) : k) = squaredNorm k X ∧
          ∀ τ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k,
            (Ideal.span {d}).map (τ.restrictScalars ℤ).mapIntegralClosure = Ideal.span {d}) := sorry

end StandardForms.GlobalDimension
