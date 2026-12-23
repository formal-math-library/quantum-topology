import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LegEvaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.PairCommutation

/-!
# The R-matrix on Kronecker products of representations

Two legs of a Kronecker product of matrix representations are a pair of actions with commuting
images, so `Δᵒᵖ(x) R − R Δ(x)` acts as zero on a Kronecker product of two representations that
evaluate over Laurent series.

## Main results

* `Canon.FormalQuantumGroup.extend_kroneckerRep_flip_comul_mul`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {Λ : Type*} {size : Λ → ℕ} {n : ℕ}
  {D : CartanDatum I}

variable [Fintype I] [DecidableEq I] {q : (LaurentSeries k)ˣ}
  {φ : ∀ l, MatrixRep D.a (D.doubledScaling k) (size l)}
  {π : ∀ l, QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
    Matrix (Fin (size l)) (Fin (size l)) (LaurentSeries k)}
  {h : ∀ l, I → Matrix (Fin (size l)) (Fin (size l)) k}
  (hev : ∀ l, Evaluates D (D.doubledScaling k) q (HahnSeries.ofPowerSeries ℤ k)
    (laurentMatrix k (Fin (size l))) (φ l).action (π l) (h l))
  {N : ℕ} {w : List I}
  (hE : ∀ l r, π l (QuantumGroup.rootVectorE D.rootLattice q w r ^ N) = 0)
  (hF : ∀ l r, π l (QuantumGroup.rootVectorF D.rootLattice q w r ^ N) = 0)

include hev hE hF in
/-- `Δᵒᵖ(x) R − R Δ(x)` acts as zero on a Kronecker product of two representations. -/
theorem extend_kroneckerRep_flip_comul_mul (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hD : D.IsFiniteType) (hw : D.IsLongestWord w) (l : Fin 2 → Λ) (x : Free I k) :
    HAdic.extend (kroneckerRep (fun l ↦ (φ l).action) l)
      (HAdic.flip (drinfeldJimboComul (D.doubledScaling k) x) * drinfeldJimboRSeries k D w -
        drinfeldJimboRSeries k D w * drinfeldJimboComul (D.doubledScaling k) x) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hK : kroneckerRep (fun l ↦ (φ l).action) l =
      pairEval (legRep φ l 0) (legRep φ l 1) (commute_legRep φ l h01) :=
    PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun y ↦ by
      simp only [AlgHom.comp_apply, kroneckerRep, tensorPowerLift_single, pairEval_single]
      match i with
      | 0 => rfl
      | 1 => rfl
  have hrel : ∀ (p : Fin 2) r, Rel (D.doubledScaling k) D.a r →
      HAdic.extend (legRep φ l p) r = 0 := fun p r hr ↦ by
    rw [legRep, HAdic.extend_map_left, (φ (l p)).rel r hr, map_zero]
  rw [hK]
  exact (Evaluates.leg hev l 0).flip_comul_mul_eq_zero (Evaluates.leg hev l 1) _ (hrel 0) (hrel 1)
    hq hD hw laurentMatrix_injective (isRootNilpotent_legPi hE hF l 0 1)
    (commute_legPi π l h01) x

end Canon.FormalQuantumGroup

end
