/-
Lusztig's canonical basis of an integrable highest weight module.
-/
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.QuantumGroup.IntegrableModule
import Canon.QuantumGroup.IntegrableForm
import Canon.Crystal.GlobalBasis

/-!
# The canonical basis of an integrable highest weight module: statement
-/

namespace QuantumGroup

/-- Lusztig's theorem on the canonical basis of an integrable highest weight module.  Let `B` be
the canonical basis of the negative part of the quantum group of a Cartan datum over `ℚ(q)`, let
`λ` be a dominant weight in a weight lattice of the datum, and let `V(λ)` be the integrable highest
weight module of highest weight `λ`, with highest weight vector `v_λ`.  The canonical basis of
`V(λ)` is the set of the nonzero vectors `b • v_λ` with `b` in `B`.

1. The vectors `b • v_λ`, indexed by the `b` in `B` with `b • v_λ ≠ 0`, are linearly independent
   over `ℚ(q)`, and the canonical basis of `V(λ)` spans `V(λ)` over `ℚ(q)` and the integral form
   `V_A(λ)` over `A = ℤ[q, q⁻¹]`: it is a basis of both.
2. The bar involution of `V(λ)` fixes each member of the canonical basis of `V(λ)`.
3. The members `b` of `B` with `b • v_λ = 0` form a basis over `ℚ(q)` of the kernel of the map
   `u ↦ u • v_λ`.

Catalogue: qt-thm-newst-026
First proved or stated (we believe): Lusztig (1990), Canonical bases arising from quantized enveloping algebras; Kashiwara (1991), On crystal bases of the q-analogue of universal enveloping algebras. -/
theorem canonical_basis_integrable_module {I : Type*} {C : CartanDatum I} {P : Type*}
    [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam) :
    LinearIndependent (RatFunc ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • IntegrableModule.vector W lam hlam ≠ 0} =>
          (b : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam) ∧
      Submodule.span (RatFunc ℚ) (IntegrableModule.canonicalBasis W lam hlam) = ⊤ ∧
      LinearIndependent (laurentSubalgebra ℤ ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • IntegrableModule.vector W lam hlam ≠ 0} =>
          (b : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ) (IntegrableModule.canonicalBasis W lam hlam) =
        IntegrableModule.integralForm W lam hlam ∧
      (∀ x ∈ IntegrableModule.canonicalBasis W lam hlam,
        IntegrableModule.bar W lam hlam x = x) ∧
      LinearIndependent (RatFunc ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • IntegrableModule.vector W lam hlam = 0} =>
          (b : LusztigAlgebraB C)) ∧
      ∀ u : LusztigAlgebraB C, u • IntegrableModule.vector W lam hlam = 0 ↔
        u ∈ Submodule.span (RatFunc ℚ)
          {b | b ∈ LusztigAlgebraB.canonicalBasis C ∧
            b • IntegrableModule.vector W lam hlam = 0} :=
  sorry

end QuantumGroup
