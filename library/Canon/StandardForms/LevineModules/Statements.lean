/-
Levine's description of the rational Alexander modules of classical knots: statement.
-/
import Canon.Alexander.GroupRing
import Canon.Knot.TameKnot
import Canon.StandardForms.LevineModules
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The rational Alexander modules of knots

A finitely generated module over the rational Laurent polynomials is the rational Alexander
module of a tame knot exactly when it is a finite direct sum of cyclic modules by symmetric
integral Laurent polynomials with value `1` at `1`.
-/

open scoped LaurentPolynomial DirectSum

namespace StandardForms.LevineModules

/-- Levine's characterisation of rational Alexander modules: a finitely generated module `M` over
`ℚ[T;T⁻¹]` is isomorphic to the rational Alexander module of some tame knot in the 3-sphere, for
some choice of the generator of the deck transformations, if and only if it is isomorphic to a
finite direct sum of the modules `ℚ[T;T⁻¹] ⧸ (P i)` with `P i` integral Laurent polynomials,
each unchanged by `T ↦ T⁻¹` and with value `1` at `T = 1`.  The sum may be empty.

Catalogue: qt-thm-w-std-levine-s-characterisation-of-alexander-modules-o

See more: moussard-alexander-modules-blanchfield p.1

Convention: the knot is a tame subset of the unit sphere of `ℝ⁴`; its infinite cyclic covering enters through an abelianisation map `φ` of the group of its complement, either of the two being allowed as the choice of generator; `M` may lie in any universe. -/
theorem exists_knot_rationalAlexanderModule_iff (M : Type*) [AddCommGroup M]
    [_root_.Module ℚ[T;T⁻¹] M] [_root_.Module.Finite ℚ[T;T⁻¹] M] :
    (∃ (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_ : Knot.IsTameKnot K)
        (x : ↥Kᶜ) (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ)
        (hφ : Alexander.IsAbelianizationMap φ),
        Nonempty (M ≃ₗ[ℚ[T;T⁻¹]] rationalAlexanderModule φ hφ.1)) ↔
      ∃ (k : ℕ) (P : Fin k → ℤ[T;T⁻¹]),
        (∀ i, LaurentPolynomial.invert (P i) = P i) ∧
        (∀ i, LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (P i) = 1) ∧
        Nonempty (M ≃ₗ[ℚ[T;T⁻¹]] ⨁ i : Fin k, ℚ[T;T⁻¹] ⧸
          Ideal.span {AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (P i)}) :=
  sorry

end StandardForms.LevineModules
