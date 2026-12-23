/-
The quantum trace theorem of Bonahon and Wong.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Laurent
import Canon.Lemmas.QuantumTrace.Classical.ClassicalLimit
import Canon.Lemmas.QuantumTrace.Injective
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.QuantumTrace.Trace.Proofs.ClassicalLimit
import Canon.QuantumTrace.Trace.Statements

/-!
# The quantum trace theorem of Bonahon and Wong

`Skein.exists_algHom_balancedFraction_isClassicalTrace_proved`: the quantum trace homomorphisms
form a continuous family which is the classical trace at the parameter `1`.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

attribute [local instance 2000] _root_.instIsDomain NormedField.toNormedCommRing

/-- **The quantum trace theorem of Bonahon and Wong** (Bonahon–Wong, *Quantum traces*,
Theorem 1): for an oriented punctured surface without boundary with an ideal triangulation
`lam` there is a family, indexed by the nonzero complex numbers `w`, of algebra homomorphisms
from the skein algebra at `A = w⁻²` to the square root fraction algebra of `lam` with parameter
`w`, which depends continuously on `w`, is the classical trace homomorphism for `w = 1`, and
sends every element of the skein algebra to a Laurent polynomial, the fraction with
denominator `1` of an element of the balanced Chekhov–Fock algebra.

Route: the published proof (Bonahon–Wong, *Quantum traces*, §3.4) is the remark after
Theorem 11 that Theorem 11 gives the theorem by restriction to the surfaces without boundary;
it cites no other result.  Theorem 11 is here `Skein.IsQuantumTrace.exists_isQuantumTrace`, a
quantum trace family for every parameter, with `Skein.IsQuantumTrace.eq_of_isQuantumTrace` for
its uniqueness.  The homomorphism of the statement at `w` is the member for `(S, lam)` of a
quantum trace family at `w`, followed by the inclusion of the balanced Chekhov–Fock algebra in
the square root fraction algebra (`Skein.ChekhovFock.toFractionField_mem_balancedFraction`),
and the statement is `Skein.exists_algHom_balancedFraction_of_isClassicalTrace`.  Of its three
clauses, which the source does not argue separately:
* the Laurent clause holds by construction, since the homomorphisms of Theorem 11 take their
  values in the balanced Chekhov–Fock algebra;
* the clause at `w = 1`, which the source prepares in its §§1.3–1.4 (Lemmas 3 and 4), is the
  classical limit `Skein.exists_isQuantumTrace_shearEval_eq_trace_proved`, whose route is
  written there: every quantum trace family at the parameter `1`
  assigns a classical trace homomorphism to `(S, lam)`, so that the skein characters of
  representations with a spin structure (§3.2, Theorems 8 and 9, Proposition 10) are not used;
* the continuity in `w` is `Skein.exists_algHom_balancedFraction_continuous`: for every framed
  link there are finitely many exponents and Laurent polynomials in one variable, the same for
  all `w`, such that the image of the link at `w` is the sum of the values of the polynomials
  at `w` times the Weyl ordered monomials
  (`Skein.IsQuantumTrace.exists_laurentPolynomial_coeff`), and the value of a Laurent polynomial
  at `w` is continuous in `w` (`Skein.continuous_laurentPolynomial_eval₂`).

Departure: in the source the quantum trace is a state sum (§6), a formula in `ω`, and the
continuity in `ω` is not argued further; its sense is left open there.  Here a quantum trace is
characterised by `Skein.IsQuantumTrace` and not given by a formula, and the dependence on the
parameter is obtained by a change of coefficients instead.  Quantum trace families are defined
over every commutative ring with a unit as parameter.  A homomorphism of commutative rings
which sends the unit `q` to the unit `q'` induces ring homomorphisms of the balanced
Chekhov–Fock algebras (`Skein.ChekhovFock.balancedBaseChange`) and turns a quantum trace
family at `q` into one at `q'` (`Skein.IsQuantumTrace.exists_isQuantumTrace_baseChange`; the
algebra maps descend to the skein algebras over the second ring by
`Skein.CoarseStatedSkein.exists_algHom_mk_eq`).  By the uniqueness of Theorem 11, every quantum
trace family at `q'` is therefore computed from every quantum trace family at `q` by applying
the homomorphism to the coefficients (`Skein.IsQuantumTrace.apply_mk_eq_balancedBaseChange`).
This is applied to the ring `ℂ[T;T⁻¹]` of Laurent polynomials, with the unit `T` as generic
parameter, and to the evaluation at `w`.  The continuity of the statement is the continuity of
the coefficients of the Weyl ordered monomials as functions of `w`, for exponents which do not
depend on `w`. -/
theorem exists_algHom_balancedFraction_isClassicalTrace_proved {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o) {F E : Type*} [Fintype F] [Fintype E]
    (lam : Surface.IdealTriangulation S F E) (hlam : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Tr : ∀ w : ℂˣ, (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side),
      (∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        ∃ (s : Finset (E → ℤ)) (c : (E → ℤ) → ℂˣ → ℂ), (∀ k ∈ s, Continuous (c k)) ∧
          ∀ w : ℂˣ, (Tr w (op (CoarseStatedSkein.mk o ℂ _ K)) :
              QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            ∑ k ∈ s, c k w •
              OreLocalization.numeratorRingHom (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                (ChekhovFock.monomial w lam.side k)) ∧
      (∃ τ, Teichmuller.IsClassicalTrace o lam τ ∧
        ∀ x, (Tr 1 x : QuantumTorus.FractionField ℂ 1 (Surface.edgeForm lam.side)) =
          OreLocalization.numeratorRingHom (R := QuantumTorus ℂ 1 (Surface.edgeForm lam.side))
            (τ x : ChekhovFock ℂ 1 lam.side)) ∧
      ∀ (w : ℂˣ) (x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ),
        ∃ P ∈ ChekhovFock.balanced w lam.side,
          (Tr w x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            OreLocalization.numeratorRingHom
              (R := QuantumTorus ℂ w (Surface.edgeForm lam.side)) P :=
  exists_algHom_balancedFraction_of_isClassicalTrace o lam hlam fun T hT =>
    exists_isQuantumTrace_shearEval_eq_trace_proved.2 T hT S o F E lam hlam hS

end Skein
