import Canon.Other.Proofs.Lemmas.QuantumGroup.PartialQuantumTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Intertwine

/-!
# The monodromy at every parameter

For two finite-dimensional modules of type one the R-matrix, followed by the R-matrix of the
exchanged pair between two swaps, commutes with the comultiplication of every element.

## Main statements

* `Canon.LusztigSpecialisation.exists_isRMatrixAction_commute_monodromy`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}
  {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
  {W : Type u} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]

/-- The monodromy of the R-matrices of two modules commutes with the action. -/
theorem exists_isRMatrixAction_commute_monodromy (hD : D.IsFiniteType)
    (hword : D.IsLongestWord word) (hs : s ^ D.weightDenominator = ζ) (hV : IsTypeOne D ζ V)
    (hW : IsTypeOne D ζ W) :
    ∃ (R : V ⊗[k] W →ₗ[k] V ⊗[k] W) (R' : W ⊗[k] V →ₗ[k] W ⊗[k] V),
      IsRMatrixAction D ζ s word V W R ∧ IsRMatrixAction D ζ s word W V R' ∧
      ∀ h, Commute ((TensorProduct.comm k W V).toLinearMap ∘ₗ R' ∘ₗ
          (TensorProduct.comm k V W).toLinearMap ∘ₗ R : Module.End k (V ⊗[k] W))
        (tensorPairAction V W (Coalgebra.comul (R := k) (A := LusztigSpecialisation D ζ) h)) := by
  refine ⟨rMatrixOperator word s hV hW, rMatrixOperator word s hW hV,
    isRMatrixAction_rMatrixOperator hD hword hV hW hs,
    isRMatrixAction_rMatrixOperator hD hword hW hV hs, fun h => ?_⟩
  let X := FinDimModule.of k (LusztigSpecialisation D ζ) V
  let Y := FinDimModule.of k (LusztigSpecialisation D ζ) W
  have hact : ∀ (A B : FinDimModule k (LusztigSpecialisation D ζ)) (hA : IsTypeOne D ζ A)
      (hB : IsTypeOne D ζ B) (t : A ⊗[k] B),
      rMatrixCommutor word s hA hB ((A ⊗ B : FinDimModule k _).action h t) =
        (B ⊗ A : FinDimModule k _).action h (rMatrixCommutor word s hA hB t) :=
    fun A B hA hB t => LinearMap.congr_fun (rMatrixCommutor_comp_action hA hB hD hword hs h) t
  refine LinearMap.ext fun t => ?_
  simp only [Module.End.mul_apply]
  show rMatrixCommutor word s (X := Y) (Y := X) hW hV
      (rMatrixCommutor word s (X := X) (Y := Y) hV hW ((X ⊗ Y : FinDimModule k _).action h t)) =
    (X ⊗ Y : FinDimModule k _).action h (rMatrixCommutor word s (X := Y) (Y := X) hW hV
      (rMatrixCommutor word s (X := X) (Y := Y) hV hW t))
  exact (congrArg (rMatrixCommutor word s (X := Y) (Y := X) hW hV) (hact X Y hV hW t)).trans
    (hact Y X hW hV _)

end Canon.LusztigSpecialisation

end
