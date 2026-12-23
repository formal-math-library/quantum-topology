import Canon.Other.Proofs.QuantumGroup.RMatrixAction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Uniqueness of the R-matrix and ribbon actions, and the empty monomial
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

omit [Fintype I] in
/-- The monomial of exponent zero is `1`. -/
@[simp]
lemma formMonomialE_zero : formMonomialE D word 0 = 1 :=
  Subtype.ext (by simp [QuantumGroup.rMatrixMonomialE, qFactorial_zero])

omit [Fintype I] in
/-- The monomial of exponent zero is `1`. -/
@[simp]
lemma formMonomialF_zero : formMonomialF D word 0 = 1 :=
  Subtype.ext (by simp [QuantumGroup.rMatrixMonomialF, qFactorial_zero])

omit [Fintype I] in
/-- The monomial of the empty word is `1`. -/
lemma formMonomialE_nil (m : Fin ([] : List I).length → ℕ) : formMonomialE D [] m = 1 :=
  Subtype.ext (by simp [QuantumGroup.rMatrixMonomialE])

omit [Fintype I] in
/-- The monomial of the empty word is `1`. -/
lemma formMonomialF_nil (m : Fin ([] : List I).length → ℕ) : formMonomialF D [] m = 1 :=
  Subtype.ext (by simp [QuantumGroup.rMatrixMonomialF])

/-- The action of the R-matrix is unique. -/
lemma IsRMatrixAction.unique {R R' : V ⊗[k] W →ₗ[k] V ⊗[k] W}
    (h : IsRMatrixAction D ζ s word V W R) (h' : IsRMatrixAction D ζ s word V W R') : R = R' := by
  obtain ⟨-, -, hV, hW, h⟩ := h
  obtain ⟨-, -, -, -, h'⟩ := h'
  refine TensorProduct.ext' fun v w => ?_
  refine Submodule.iSup_induction (motive := fun v => R (v ⊗ₜ w) = R' (v ⊗ₜ w))
    _ (hV ▸ Submodule.mem_top (x := v)) (fun μ v hv => ?_) (by simp)
    (fun a b ha hb => by simp [add_tmul, ha, hb])
  refine Submodule.iSup_induction (motive := fun w => R (v ⊗ₜ w) = R' (v ⊗ₜ w))
    _ (hW ▸ Submodule.mem_top (x := w)) (fun ν w hw => ?_) (by simp)
    (fun a b ha hb => by simp [tmul_add, ha, hb])
  rw [(h μ ν v hv w hw).2, (h' μ ν v hv w hw).2]

omit [Fintype I] [Module k V] [IsScalarTower k (LusztigSpecialisation D ζ) V] in
lemma pivotalElement_smul_injective :
    Function.Injective fun v : V => pivotalElement D ζ • v :=
  Function.LeftInverse.injective
    (g := fun v => ofForm D ζ (lusztigForm.K D (-D.twoRho)) • v) fun v => by
    have e : lusztigForm.K D (-D.twoRho) *
        lusztigForm.K D D.twoRho = 1 :=
      Subtype.ext (QuantumGroup.K_neg_mul_K _)
    simp only [pivotalElement, smul_smul, ← map_mul, e, map_one, one_smul]

/-- The twist is unique. -/
lemma IsInverseRibbonAction.unique {θ θ' : V →ₗ[k] V}
    (h : IsInverseRibbonAction D ζ s word V θ)
    (h' : IsInverseRibbonAction D ζ s word V θ') : θ = θ' := by
  obtain ⟨-, -, _, hV, h⟩ := h
  obtain ⟨-, -, -, -, h'⟩ := h'
  refine LinearMap.ext fun v => ?_
  refine Submodule.iSup_induction (motive := fun v => θ v = θ' v)
    _ (hV ▸ Submodule.mem_top (x := v)) (fun μ v hv => ?_) (by simp)
    (fun a b ha hb => by simp [ha, hb])
  let S := weightSpace D ζ V μ
  let f : S →ₗ[k] S := (θ.comp S.subtype).codRestrict S fun w => (h μ w w.2).1
  have hf : Function.Injective f := fun a b e => Subtype.ext (pivotalElement_smul_injective (by
    have e' : θ a = θ b := congrArg Subtype.val e
    simp only
    rw [← (h μ a a.2).2.2, ← (h μ b b.2).2.2, e']))
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hf ⟨θ' v, (h' μ v hv).1⟩
  have hw' : θ w = θ' v := congrArg Subtype.val hw
  have e : pivotalElement D ζ • (w : V) = pivotalElement D ζ • v := by
    rw [← (h μ w w.2).2.2, hw', (h' μ v hv).2.2]
  exact (congrArg θ (pivotalElement_smul_injective e).symm).trans hw'

end Canon.LusztigSpecialisation

end
