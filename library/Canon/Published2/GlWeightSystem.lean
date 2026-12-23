/-
The weight system of the general linear Lie algebra on polynomials.
-/
import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Lie

/-!
# The weight system of `𝔤𝔩_N` on polynomials

The Lie algebra `𝔤𝔩_N` acts on the polynomials in `N` variables, the matrix unit `e_ij` by the
operator `x_i ∂/∂x_j`.  The universal weight system of `𝔤𝔩_N` with the form `tr(xy)` gives to every
chord diagram on a line an element of the enveloping algebra, and so an operator on polynomials.

## Main definitions

* `Published2.GlWeight.polynomialRep K N`: the representation of `𝔤𝔩_N` on polynomials.
* `Published2.GlWeight.traceForm K N`: the form `tr(xy)` of `𝔤𝔩_N`.
* `Published2.GlWeight.polynomialWeight K D`: the operator of a chord diagram `D` on a line.
-/

namespace Published2.GlWeight

open MvPolynomial

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The representation of the Lie algebra `𝔤𝔩_N` of `N × N` matrices on the polynomials in `N`
variables: the matrix `A` acts by the operator `∑ A_ij x_i ∂/∂x_j`, which is the derivation that
sends the variable `x_j` to `∑ᵢ A_ij x_i`.  So the matrix unit `e_ij` acts by `x_i ∂/∂x_j`.

See more: standard textbooks -/
def polynomialRep (K : Type*) [CommRing K] (N : ℕ) :
    Matrix (Fin N) (Fin N) K →ₗ⁅K⁆ Module.End K (MvPolynomial (Fin N) K) where
  toFun A := (mkDerivation K fun j => ∑ i, A i j • X i :
    Derivation K (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K))
  map_add' A B := by
    rw [← Derivation.coe_add_linearMap]
    exact congrArg _ (derivation_ext fun j => by
      simp [mkDerivation_X, add_smul, Finset.sum_add_distrib])
  map_smul' c A := by
    rw [RingHom.id_apply, ← Derivation.coe_smul_linearMap]
    exact congrArg _ (derivation_ext fun j => by
      simp [mkDerivation_X, mul_smul, Finset.smul_sum])
  map_lie' {A B} := by
    rw [← Derivation.commutator_coe_linear_map]
    refine congrArg _ (derivation_ext fun j => ?_)
    have h : ∀ A B : Matrix (Fin N) (Fin N) K,
        ∑ i, (A * B) i j • (X i : MvPolynomial (Fin N) K) = ∑ i, B i j • ∑ l, A l i • X l := by
      intro A B
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    simp only [Derivation.commutator_apply, mkDerivation_X, map_sum, Derivation.map_smul,
      Ring.lie_def, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, h]

/-- The invariant form `⟨x, y⟩ = tr(xy)` of the Lie algebra `𝔤𝔩_N` of `N × N` matrices.

See more: cdm-vassiliev-book p.176 -/
def traceForm (K : Type*) [CommRing K] (N : ℕ) : LinearMap.BilinForm K (Matrix (Fin N) (Fin N) K) :=
  LinearMap.mk₂ K (fun A B => (A * B).trace) (by simp [add_mul]) (by simp) (by simp [mul_add])
    (by simp)

theorem traceForm_isSymm (K : Type*) [CommRing K] (N : ℕ) : (traceForm K N).IsSymm :=
  ⟨fun A B => Matrix.trace_mul_comm A B⟩

theorem traceForm_lieInvariant (K : Type*) [CommRing K] (N : ℕ) :
    (traceForm K N).lieInvariant (Matrix (Fin N) (Fin N) K) := fun A B C => by
  change (⁅A, B⁆ * C).trace = -(B * ⁅A, C⁆).trace
  rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub,
    mul_assoc A B C, Matrix.trace_mul_comm A (B * C), mul_assoc B C A, mul_assoc B A C]

theorem traceForm_nondegenerate (K : Type*) [CommRing K] (N : ℕ) :
    (traceForm K N).Nondegenerate := by
  refine (traceForm_isSymm K N).isRefl.nondegenerate_iff_separatingLeft.2 fun A hA => ?_
  ext i j
  simpa [traceForm, Matrix.trace_mul_single] using hA (Matrix.single j i 1)

/-- The weight system of `𝔤𝔩_N` at a chord diagram `D` on a line, as an operator on polynomials in
`N` variables: the image of the value `φ(D)` of the universal weight system in the representation on
polynomials.  Every chord gets a pair `(i, j)` of indices; its first end carries the operator
`x_i ∂/∂x_j` and its second end `x_j ∂/∂x_i`; these operators are composed in the order of the ends
on the line, the last one acting first, and the composites are summed over all choices of the pairs.

See more: cdm-vassiliev-book p.170, cdm-vassiliev-book p.176
Convention: the source takes the trace of the operator in a representation of finite dimension; here the operator itself is kept, in the representation on all polynomials. -/
def polynomialWeight (K : Type*) [Field K] {N : ℕ} (D : LinearChordDiagram) :
    Module.End K (MvPolynomial (Fin N) K) :=
  UniversalEnvelopingAlgebra.lift K (polynomialRep K N)
    (D.lieWeight (traceForm K N) (traceForm_nondegenerate K N) (traceForm_isSymm K N)
      (traceForm_lieInvariant K N) (Matrix.stdBasis K (Fin N) (Fin N)))

end

end Published2.GlWeight
