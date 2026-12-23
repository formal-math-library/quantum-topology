import Canon.QuantumGroup.QuantumWeylGroup
import Canon.RootSystem.CoxeterMatrix
import Canon.RootSystem.ReducedWord
import Canon.GroupTheory.Coxeter.Basic
import Canon.Coxeter.BraidRelation
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The quantum Weyl group

The braid relations of Lusztig's operators and the coproduct of the quantum Weyl group elements.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

/-- Lusztig's operators `T_i = T''_{i,-1}` over `ℂ(q)` map the vectors of weight `μ` to vectors
of weight `s_i μ`, are invertible on every `V_λ`, and satisfy the braid relations, so that they
give a homomorphism from the braid group of the Weyl group to the units of the completion.

Catalogue: qt-thm-w-braid-relations-for-lusztig-s-quantum-weyl-group
First proved or stated (we believe): Lusztig (1990), Quantum groups at roots of 1; Kirillov–Reshetikhin (1990), q-Weyl group and a multiplicative formula for universal R-matrices.
See more: kamnitzer-tingley-crystal-commutor-r-matrix p.6 -/
theorem quantumWeylT_braid_relations {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (q : (RatFunc ℂ)ˣ)
    (hq : (q : RatFunc ℂ) = RatFunc.X) (T : I → Completion (RatFunc ℂ) q C)
    (hT : ∀ (i : I) (x : {x : I → ℤ // C.IsDominant x}), T i x = quantumWeylT q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) i) :
    (∀ (i : I) (x : {x : I → ℤ // C.IsDominant x}) (μ : (I →₀ ℤ) →+ ℤ),
      ∀ v ∈ weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) μ,
        T i x v ∈ weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x))
            (μ.comp (C.rootLatticeReflection i))) ∧
    (∀ (i : I) (x : {x : I → ℤ // C.IsDominant x}), IsUnit (T i x)) ∧
    (∀ i j, i ≠ j → C.coxeterMatrix.BraidRelationHolds T i j) ∧
    ∃ f : C.coxeterMatrix.BraidGroup →* (Completion (RatFunc ℂ) q C)ˣ,
      ∀ i, (f (C.coxeterMatrix.braidGenerator i) : Completion (RatFunc ℂ) q C) = T i := sorry

/-- Over `ℂ(s)`, with `q = s⁴`: exactly one element `w_i` of the completion has
`w_i T_i = q_i^(H_i²/4)` for Lusztig's operator `T_i`, that is `w_i (T_i v) = q_i^(m²/4) v` for all
`v` of a weight `μ` in some `V_λ`, where `m = ⟨μ, α_i^∨⟩`.  It is also the only element with
`w_i (F_i^(a) v) = (-1)^a q_i^(a + n²/4) F_i^(n-a) v` for all such `v` with `E_i v = 0` and all
`a ≤ n`, where `n = ⟨μ, α_i^∨⟩`.  The R-matrices `R_i` of quantum `sl₂` are well defined, and
`Δ(w_i) = (w_i ⊗ w_i) R_i`.

This is the formula for the quantum `sl₂` of one simple root.  The formula of the source for the
R-matrix `R` of `𝔤`, which is `R = (X⁻¹ ⊗ X⁻¹) Δ(X)` for an element `X` that belongs to the longest
element `w₀` of the Weyl group, is the theorem `QuantumGroup.Uq.longestElement_coproduct`.  In the
normalisation of the `w_i`, with `T_(w₀)` in the place of `T_i`, it is
`QuantumGroup.HalfTwist.exists_isCoproduct_prod_quantumWeylT`.

Catalogue: qt-thm-w-coproduct-of-the-quantum-weyl-group-elements
First proved or stated (we believe): Kirillov, Reshetikhin (1988), Representations of the algebra U_q(sl2), q-orthogonal polynomials and invariants of links; Kirillov, Reshetikhin (1990), q-Weyl group and a multiplicative formula for universal R-matrices; Levendorskii, Soibelman (1990), Some applications of the quantum Weyl groups.
See more: snyder-tingley-half-twist p.4
Convention: `q = s⁴`, `q_i = q ^ d i`; the `Δ` of `U` is the coproduct of `QuantumGroup.Uq.hopfAlgebra`, read on `V_λ ⊗ V_μ` by `Hopf.tensorRep`; `[n]_i`, `[n]_i!` and `X^(a)` are `QuantumGroup.qInt`, `QuantumGroup.qFactorial`, `QuantumGroup.dividedPowerB` at `q_i`, through which `w_i` and `R_i` are given. -/
theorem quantumWeylOperator_coproduct {I : Type*} [Fintype I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (s : (RatFunc ℂ)ˣ)
    (hs : (s : RatFunc ℂ) = RatFunc.X) (i : I) :
    ∃ w : Completion (RatFunc ℂ) (s ^ 4) C,
      (∀ W : Completion (RatFunc ℂ) (s ^ 4) C, W = w ↔
        ∀ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ),
          ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
            (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) (C.weight μ),
          W x (quantumWeylT (s ^ 4) (RootDatum.rootLattice C)
              (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) i v) =
            ((s ^ ((C.d i : ℤ) * μ i ^ 2) : (RatFunc ℂ)ˣ) : RatFunc ℂ) • v) ∧
      (∀ W : Completion (RatFunc ℂ) (s ^ 4) C, W = w ↔
        ∀ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ) (n a : ℕ),
          ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
            (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) (C.weight μ),
          E (RatFunc ℂ) (s ^ 4) (RootDatum.rootLattice C) i • v = 0 → μ i = n → a ≤ n →
          W x (dividedPowerB ((s ^ 4) ^ C.d i)
              (F (RatFunc ℂ) (s ^ 4) (RootDatum.rootLattice C) i) a • v) =
            ((-1) ^ a * ((s ^ (C.d i * (4 * a + n ^ 2)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) •
              dividedPowerB ((s ^ 4) ^ C.d i)
                (F (RatFunc ℂ) (s ^ 4) (RootDatum.rootLattice C) i) (n - a) • v) ∧
      (∀ x y : {x : I → ℤ // C.IsDominant x}, ∃! Rm,
        IsSlTwoRMatrix (C := C) s (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x))
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y)) i Rm) ∧
      ∀ Rm : ∀ x y : {x : I → ℤ // C.IsDominant x}, Module.End (RatFunc ℂ)
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x) ⊗[RatFunc ℂ]
            SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y)),
        (∀ x y : {x : I → ℤ // C.IsDominant x}, IsSlTwoRMatrix (C := C) s
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x))
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y)) i (Rm x y)) →
        IsCoproduct w fun x y => TensorProduct.map (w x) (w y) ∘ₗ Rm x y := sorry

end Uq

end QuantumGroup
