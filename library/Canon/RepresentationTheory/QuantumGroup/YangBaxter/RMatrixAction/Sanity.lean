import Canon.RepresentationTheory.QuantumGroup.YangBaxter.RMatrixAction
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoBraiding
import Canon.Models.QuantumSl2.SmallWitness

noncomputable section

namespace RMatrixActionSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.TensorLeg Finsupp TensorProduct

/-- The form `(a, b) ↦ c · a · b` on `ℤ[Unit]`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def unitForm (c : ℤ) : LinearMap.BilinForm ℤ (Unit →₀ ℤ) :=
  linearCombination ℤ fun _ => linearCombination ℤ fun _ => c

/-- The form on basis vectors.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitForm_single (c a b : ℤ) :
    unitForm c (single () a) (single () b) = a * b * c := by
  simp only [unitForm, linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Cartan datum of `sl₂` on one vertex, `i · i = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def sl2 : _root_.CartanDatum Unit where
  finite := inferInstance
  form := unitForm 2
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip (unitForm 2) = unitForm 2 := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, Subsingleton.elim i (), Subsingleton.elim j (), unitForm_single,
        unitForm_single]
      ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨1, one_pos, by rw [Subsingleton.elim i (), unitForm_single]; ring⟩
  exists_d i j h := (h (Subsingleton.elim i j)).elim

/-- The parameter of `sl₂` is `v`: the parameter `SlTwoModule.param sl2` equals `ratParam ℚ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  have h : (Matrix.of sl2.pairing) () () = 2 := by
    simp [_root_.CartanDatum.pairing, sl2, unitForm_single]
  rw [SlTwoModule.param, h]
  norm_num

variable {k : Type*} [Field k]

/-- The flip of `k(v)² ⊗ k(v)²` is an involution.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem flip_mul_flip :
    (TensorProduct.comm (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)).toLinearMap *
        (TensorProduct.comm (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)).toLinearMap =
      1 := by
  refine TensorProduct.ext' fun x y => ?_
  simp

/-- `X = P ∘ Ř` on `V_2 ⊗ V_2`, `Ř` the braiding of `U_q(sl₂)` on `V_2`: the action of the
universal R-matrix on `V_2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def xSl (D : _root_.CartanDatum Unit) :
    (Fin 2 → RatFunc k) ⊗[RatFunc k] (Fin 2 → RatFunc k) ≃ₗ[RatFunc k]
      (Fin 2 → RatFunc k) ⊗[RatFunc k] (Fin 2 → RatFunc k) :=
  (SlTwoBraiding.rEquiv (SlTwoModule.param (k := k) D)).trans (TensorProduct.comm _ _ _)

/-- `P ∘ X = Ř`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem flip_mul_xSl (D : _root_.CartanDatum Unit) :
    (TensorProduct.comm (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)).toLinearMap *
        (xSl (k := k) D).toLinearMap = SlTwoBraiding.rLin (SlTwoModule.param D) := by
  change (TensorProduct.comm (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)).toLinearMap *
      ((TensorProduct.comm (RatFunc k) (Fin 2 → RatFunc k) (Fin 2 → RatFunc k)).toLinearMap *
        SlTwoBraiding.rLin (SlTwoModule.param D)) = _
  rw [← mul_assoc, flip_mul_flip, one_mul]

/-- `X₁₂` acts on the first two slots: `Ř₁₂(e_0 ⊗ e_1 ⊗ e_0) = (v - v⁻¹) e_0 ⊗ e_1 ⊗ e_0 +
e_1 ⊗ e_0 ⊗ e_0` (on the last two slots it would give `e_0 ⊗ e_0 ⊗ e_1`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg12_rLin :
    leg12 (SlTwoBraiding.rLin (ratParam ℚ))
        (Pi.single 0 1 ⊗ₜ (Pi.single 1 1 ⊗ₜ Pi.single 0 1) :
          (Fin 2 → RatFunc ℚ) ⊗[RatFunc ℚ] ((Fin 2 → RatFunc ℚ) ⊗[RatFunc ℚ] (Fin 2 → RatFunc ℚ))) =
      (RatFunc.X - RatFunc.X⁻¹ : RatFunc ℚ) •
          (Pi.single 0 1 ⊗ₜ (Pi.single 1 1 ⊗ₜ Pi.single 0 1)) +
        Pi.single 1 1 ⊗ₜ (Pi.single 0 1 ⊗ₜ Pi.single 0 1) := by
  obtain ⟨-, h01, -, -⟩ := SlTwoBraiding.rLin_single (k := ℚ) (ratParam ℚ)
  rw [leg12_tmul, h01]
  simp [ratParam, add_tmul, ← smul_tmul']

/-- `X₂₃` acts on the last two slots: `Ř₂₃(e_1 ⊗ e_0 ⊗ e_1) = (v - v⁻¹) e_1 ⊗ e_0 ⊗ e_1 +
e_1 ⊗ e_1 ⊗ e_0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg23_rLin :
    leg23 (SlTwoBraiding.rLin (ratParam ℚ))
        (Pi.single 1 1 ⊗ₜ (Pi.single 0 1 ⊗ₜ Pi.single 1 1) :
          (Fin 2 → RatFunc ℚ) ⊗[RatFunc ℚ] ((Fin 2 → RatFunc ℚ) ⊗[RatFunc ℚ] (Fin 2 → RatFunc ℚ))) =
      (RatFunc.X - RatFunc.X⁻¹ : RatFunc ℚ) •
          (Pi.single 1 1 ⊗ₜ (Pi.single 0 1 ⊗ₜ Pi.single 1 1)) +
        Pi.single 1 1 ⊗ₜ (Pi.single 1 1 ⊗ₜ Pi.single 0 1) := by
  obtain ⟨-, h01, -, -⟩ := SlTwoBraiding.rLin_single (k := ℚ) (ratParam ℚ)
  rw [leg23_tmul, h01]
  simp [ratParam, tmul_add]

/-- `X₁₃` acts on the first and third slots, in that order: `Ř₁₃(e_0 ⊗ e_0 ⊗ e_1) =
(v - v⁻¹) e_0 ⊗ e_0 ⊗ e_1 + e_1 ⊗ e_0 ⊗ e_0` (the reading `X₃₁` gives `e_0 ⊗ e_0 ⊗ e_1`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem leg13_rLin :
    leg13 (SlTwoBraiding.rLin (ratParam ℚ))
        (Pi.single 0 1 ⊗ₜ (Pi.single 0 1 ⊗ₜ Pi.single 1 1) :
          (Fin 2 → RatFunc ℚ) ⊗[RatFunc ℚ] ((Fin 2 → RatFunc ℚ) ⊗[RatFunc ℚ] (Fin 2 → RatFunc ℚ))) =
      (RatFunc.X - RatFunc.X⁻¹ : RatFunc ℚ) •
          (Pi.single 0 1 ⊗ₜ (Pi.single 0 1 ⊗ₜ Pi.single 1 1)) +
        Pi.single 1 1 ⊗ₜ (Pi.single 0 1 ⊗ₜ Pi.single 0 1) := by
  obtain ⟨-, h01, -, -⟩ := SlTwoBraiding.rLin_single (k := ℚ) (ratParam ℚ)
  simp only [leg13, Module.End.mul_apply, leg23_tmul, leg12_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, h01]
  simp [ratParam, add_tmul, ← smul_tmul', leg23_tmul]

/-- The quantum Yang–Baxter equation holds for the flip `X = P` of `ℚ² ⊗ ℚ²`, by
`yangBaxter_iff_qybe` from the braid relation of `P ∘ P = id`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem qybe_flip :
    leg12 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap *
        leg13 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap *
        leg23 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap =
      leg23 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap *
        leg13 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap *
        leg12 (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap := by
  refine (yangBaxter_iff_qybe _).1 ?_
  have h : (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap *
      (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap = 1 := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [h, Module.End.one_eq_id, LinearMap.rTensor_id, LinearMap.lTensor_id, LinearEquiv.conj_id]

section Witness

open UqSl2 UqSl2.SmallDrinfeld

/-- The natural two-dimensional representation of the small quantum group `u_q(sl₂)` at `ℓ = 3`,
`q = 2` in `𝔽₇`, as endomorphisms of `𝔽₇²`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rho7 : SmallU q7 3 →ₐ[ZMod 7] Module.End (ZMod 7) (Fin 2 → ZMod 7) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) (ZMod 7) ≃ₐ[ZMod 7] _).toAlgHom.comp
    (smallNatRep q7 3 q7_pow (by norm_num))

/-- The R-matrix of `u_q(sl₂)` at the witness is quasitriangular (the support file's four
fields).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isQuasitriangular_q7 :
    HopfAlgebra.IsQuasitriangular (k := ZMod 7) (H := SmallU q7 3) (rMatrix q7 3) :=
  ⟨rMatrix_isUnit, rMatrix_comul_op, rMatrix_comul_left, rMatrix_comul_right⟩

/-- The action of the universal R-matrix of `u_q(sl₂)` on `𝔽₇²` at the witness: a closed term. -/
abbrev rMatrix7 : (Fin 2 → ZMod 7) ⊗[ZMod 7] (Fin 2 → ZMod 7) ≃ₗ[ZMod 7]
    (Fin 2 → ZMod 7) ⊗[ZMod 7] (Fin 2 → ZMod 7) :=
  rMatrixEquiv rho7 isQuasitriangular_q7

/-- The coordinates of `(ρ ⊗ ρ)(t)` on `v_{b₁} ⊗ v_{b₂}` are the entries of the support file's
Kronecker matrix `natRep2 t`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem coord7 (t : SmallU q7 3 ⊗[ZMod 7] SmallU q7 3) (a1 a2 b1 b2 : Fin 2) :
    ((Pi.basisFun (ZMod 7) (Fin 2)).tensorProduct (Pi.basisFun (ZMod 7) (Fin 2))).repr
        ((Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map rho7 rho7) :
          SmallU q7 3 ⊗[ZMod 7] SmallU q7 3 →ₐ[ZMod 7]
            Module.End (ZMod 7) ((Fin 2 → ZMod 7) ⊗[ZMod 7] (Fin 2 → ZMod 7))) t
          (Pi.single b1 1 ⊗ₜ Pi.single b2 1)) (a1, a2) =
      natRep2 q7 3 q7_pow (by norm_num) t (a1, a2) (b1, b2) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp [rho7, natRep2_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
    exact mul_comm _ _
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hs, ht,
      Matrix.add_apply]

/-- At the witness, `X = (ρ ⊗ ρ)(R)` sends `v₁ ⊗ v₀` to a vector with coordinate `3` at
`v₀ ⊗ v₁`; the reading `X = (ρ ⊗ ρ)(R₂₁)` gives `0` there.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rMatrix7_coord :
    ((Pi.basisFun (ZMod 7) (Fin 2)).tensorProduct (Pi.basisFun (ZMod 7) (Fin 2))).repr
      (rMatrix7 (Pi.single 1 1 ⊗ₜ Pi.single 0 1)) (0, 1) = 3 := by
  change ((Pi.basisFun (ZMod 7) (Fin 2)).tensorProduct (Pi.basisFun (ZMod 7) (Fin 2))).repr
      ((Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map rho7 rho7) :
          SmallU q7 3 ⊗[ZMod 7] SmallU q7 3 →ₐ[ZMod 7]
            Module.End (ZMod 7) ((Fin 2 → ZMod 7) ⊗[ZMod 7] (Fin 2 → ZMod 7))) (rMatrix q7 3)
        (Pi.single 1 1 ⊗ₜ Pi.single 0 1)) (0, 1) = 3
  rw [coord7, natRep2_rMatrix_q7]
  decide

/-- The plain flip is not the braiding of this representation: `(ρ ⊗ ρ)(R)` is not the
identity. -/
theorem rMatrix7_ne_refl : rMatrix7 ≠ LinearEquiv.refl (ZMod 7) _ := by
  intro h
  have hc := rMatrix7_coord
  rw [h, LinearEquiv.refl_apply, Module.Basis.tensorProduct_repr_tmul_apply] at hc
  simp at hc
  exact absurd hc (by decide)

end Witness

end RMatrixActionSanity
