import Canon.RingTheory.HopfAlgebra.QuantumSLTwo
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.DualNumber

noncomputable section

open TensorProduct Coalgebra QuantumSLTwo

namespace QuantumSLTwoSanity

variable {k : Type*} [CommRing k]

theorem exists_algHom_gen_eq_of_det (M : Matrix.SpecialLinearGroup (Fin 2) k) :
    ∃ f : QuantumSLTwo k 1 →ₐ[k] k, ∀ i j,
      f (gen i j) = (M : Matrix (Fin 2) (Fin 2) k) i j := by
  have hM := M.2
  rw [Matrix.det_fin_two] at hM
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij =>
    (M : Matrix (Fin 2) (Fin 2) k) ij.1 ij.2, ?_⟩, fun i j => ?_⟩
  · rintro _ _ ⟨⟩ <;> simp <;> first | ring1 | linear_combination hM
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem algHom_gen_zero_zero_ne_zero
    (f : QuantumSLTwo ℚ (Units.mk0 2 two_ne_zero) →ₐ[ℚ] ℚ) : f (gen 0 0) ≠ 0 := by
  intro h
  have had := congrArg f (RingQuot.mkAlgHom_rel ℚ
    (Rel.ad (k := ℚ) (q := Units.mk0 2 two_ne_zero)))
  have hda := congrArg f (RingQuot.mkAlgHom_rel ℚ
    (Rel.da (k := ℚ) (q := Units.mk0 2 two_ne_zero)))
  simp only [map_mul, map_add, map_one, map_smul, smul_eq_mul, h, zero_mul, mul_zero,
    Units.val_inv_eq_inv_val, Units.val_mk0] at had hda
  linarith

theorem comul_gen_zero_one_and_counit (q : kˣ) :
    comul (R := k) (gen 0 1 : QuantumSLTwo k q) = gen 0 0 ⊗ₜ gen 0 1 + gen 0 1 ⊗ₜ gen 1 1 ∧
      counit (R := k) (gen 0 1 : QuantumSLTwo k q) = 0 ∧
      counit (R := k) (gen 1 1 : QuantumSLTwo k q) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change comulAlgHom (gen 0 1 : QuantumSLTwo k q) = _
    simp [comulAlgHom]
  · change counitAlgHom (gen 0 1 : QuantumSLTwo k q) = _
    simp [counitAlgHom]
  · change counitAlgHom (gen 1 1 : QuantumSLTwo k q) = _
    simp [counitAlgHom]

theorem antipode_gen_offDiag (q : kˣ) :
    HopfAlgebra.antipode k (gen 0 1 : QuantumSLTwo k q) = -(q : k) • gen 0 1 ∧
      HopfAlgebra.antipode k (gen 1 0 : QuantumSLTwo k q) = -((q⁻¹ : kˣ) : k) • gen 1 0 := by
  refine ⟨?_, ?_⟩ <;>
  · change MulOpposite.unop (antipodeAlgHom (gen _ _ : QuantumSLTwo k q)) = _
    simp [antipodeAlgHom]

theorem rMatrix_hecke {K : Type*} [Field K] (A : Kˣ) :
    Matrix.of (rMatrix A) * Matrix.of (rMatrix A) =
      ((A : K) - ↑(A⁻¹ ^ 3)) • Matrix.of (rMatrix A) + ((A⁻¹ ^ 2 : Kˣ) : K) • 1 := by
  have hA : (A : K) ≠ 0 := A.ne_zero
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, rMatrix] <;>
    (try field_simp) <;> ring

theorem inv_rMatrix (A : kˣ) :
    (Matrix.of (rMatrix A))⁻¹ = Matrix.of (fun kl ij : Fin 2 × Fin 2 =>
      if kl = ij ∧ kl.1 = kl.2 then ((A⁻¹ : kˣ) : k) else if kl.1 ≠ kl.2 ∧ kl = ij.swap then A
      else if kl = (0, 1) ∧ ij = (0, 1) then ↑A⁻¹ - (A : k) ^ 3 else 0) := by
  refine Matrix.inv_eq_right_inv ?_
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, rMatrix]
  linear_combination (-(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) * hA

theorem coRMatrix_r_gen (A : kˣ) (c : CoRMatrix A) :
    c.r (gen 0 1) (gen 1 0) = (A : k) - ↑(A⁻¹ ^ 3) ∧ c.r (gen 1 0) (gen 0 1) = 0 ∧
      c.r (gen 0 0) (gen 1 1) = ↑A⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [c.apply_gen, rMatrix]

theorem coRMatrix_r_mul_gen (A : kˣ) (c : CoRMatrix A) :
    c.r (gen 0 1 * gen 0 0) (gen 1 0) = ((A : k) - ↑(A⁻¹ ^ 3)) * A := by
  rw [c.isCoquasitriangular.apply_mul_left]
  change LinearMap.mul' k k (map (c.r _) (c.r _) (comulAlgHom (gen 1 0))) = _
  simp [comulAlgHom, c.apply_gen, rMatrix]

theorem isCoquasitriangular_inv_mul {H : Type*} [Ring H] [HopfAlgebra k H]
    {r : H →ₗ[k] H →ₗ[k] k} (hr : HopfAlgebra.IsCoquasitriangular r) :
    WithConv.toConv (lift hr.inv) * WithConv.toConv (lift r) = 1 ∧
      WithConv.toConv (lift r) * WithConv.toConv (lift hr.inv) = 1 := by
  have e : WithConv.toConv (lift hr.inv) = ↑hr.isUnit.unit⁻¹ :=
    WithConv.ext (TensorProduct.ext' fun x y => by
      simp [HopfAlgebra.IsCoquasitriangular.inv, TensorProduct.curry_apply])
  rw [e]
  exact ⟨hr.isUnit.val_inv_mul, hr.isUnit.mul_val_inv⟩

theorem comul_gen (q : kˣ) (i j : Fin 2) :
    comul (R := k) (gen i j : QuantumSLTwo k q) = gen i 0 ⊗ₜ gen 0 j + gen i 1 ⊗ₜ gen 1 j := by
  change comulAlgHom (gen i j : QuantumSLTwo k q) = _
  simp [comulAlgHom]

theorem counit_gen (q : kˣ) (i j : Fin 2) :
    counit (R := k) (gen i j : QuantumSLTwo k q) = if i = j then 1 else 0 := by
  change counitAlgHom (gen i j : QuantumSLTwo k q) = _
  simp [counitAlgHom]

theorem coRMatrix_inv_apply_bc_da (A : kˣ) (c : CoRMatrix A) :
    ((A⁻¹ : kˣ) : k) * c.isCoquasitriangular.inv (gen 0 1) (gen 1 0) +
      ((A : k) - ↑(A⁻¹ ^ 3)) * c.isCoquasitriangular.inv (gen 1 1) (gen 0 0) = 0 := by
  have h := congrArg (fun f : WithConv (QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2) →ₗ[k] k)
    => f.ofConv (gen 0 1 ⊗ₜ gen 1 0)) (isCoquasitriangular_inv_mul c.isCoquasitriangular).2
  have e : ∀ x y, (lift c.isCoquasitriangular.inv) (x ⊗ₜ y) =
      c.isCoquasitriangular.inv x y := fun _ _ => rfl
  simp [LinearMap.convMul_apply, LinearMap.convOne_apply, TensorProduct.comul_tmul, comul_gen,
    tmul_add, add_tmul, c.apply_gen, rMatrix, counit_gen, e] at h
  rw [Units.val_pow_eq_pow_val]; linear_combination h

section ClassicalLimit

theorem commute_of_eq_one {q : kˣ} (hq : q = 1) (x y : QuantumSLTwo k q) : Commute x y := by
  subst hq
  have rel {x y : FreeAlgebra k (Fin 2 × Fin 2)} (h : Rel k 1 x y) :
      RingQuot.mkAlgHom k (Rel k 1) x = RingQuot.mkAlgHom k (Rel k 1) y :=
    RingQuot.mkAlgHom_rel k h
  have rba := rel Rel.ba; have rca := rel Rel.ca; have rdb := rel Rel.db
  have rdc := rel Rel.dc; have rcb := rel Rel.cb; have rad := rel Rel.ad
  have rda := rel Rel.da
  clear rel
  simp only [map_mul, map_add, map_one, Units.val_one, inv_one, one_smul] at *
  have hgen (i j l m : Fin 2) : Commute (gen i j : QuantumSLTwo k 1) (gen l m) := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      first
      | exact Commute.refl _
      | exact rba | exact rba.symm | exact rca | exact rca.symm | exact rdb | exact rdb.symm
      | exact rdc | exact rdc.symm | exact rcb | exact rcb.symm
      | exact rad.trans rda.symm | exact rda.trans rad.symm
  have hg (i j : Fin 2) (y : QuantumSLTwo k 1) : Commute (gen i j) y := by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
    induction y using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
    | grade1 ij => exact hgen _ _ _ _
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
  | grade1 ij => exact hg _ _ y
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

variable {H : Type*} [Ring H] [HopfAlgebra k H]

def counitForm : H →ₗ[k] H →ₗ[k] k := (LinearMap.mul k k).compl₁₂ counit counit

@[simp] theorem counitForm_apply (x y : H) :
    (counitForm : H →ₗ[k] H →ₗ[k] k) x y = counit (R := k) x * counit (R := k) y := rfl

theorem toConv_lift_counitForm :
    WithConv.toConv (lift (counitForm : H →ₗ[k] H →ₗ[k] k)) = 1 :=
  WithConv.ext (TensorProduct.ext' fun x y => by simp; exact mul_comm _ _)

theorem toConv_lift_counitForm_comm :
    WithConv.toConv (lift (counitForm : H →ₗ[k] H →ₗ[k] k) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap) = 1 :=
  WithConv.ext (TensorProduct.ext' fun x y => by simp)

theorem mul'_map_counit_comul (x : H) :
    LinearMap.mul' k k (map counit counit (comul (R := k) x)) = counit (R := k) x := by
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

theorem isCoquasitriangular_counitForm (hc : ∀ x y : H, x * y = y * x) :
    HopfAlgebra.IsCoquasitriangular (counitForm : H →ₗ[k] H →ₗ[k] k) where
  isUnit := by rw [toConv_lift_counitForm]; exact isUnit_one
  apply_mul_right h g l := by
    have e : LinearMap.mul' k k ∘ₗ
        map ((counitForm : H →ₗ[k] H →ₗ[k] k).flip g) (counitForm.flip l) =
        (counit (R := k) g * counit (R := k) l) • (LinearMap.mul' k k ∘ₗ map counit counit) :=
      TensorProduct.ext' fun x y => by simp; ring
    rw [← LinearMap.comp_apply (LinearMap.mul' k k), e, LinearMap.smul_apply,
      LinearMap.comp_apply, mul'_map_counit_comul]
    simp; ring
  apply_mul_left g h l := by
    have e : LinearMap.mul' k k ∘ₗ map ((counitForm : H →ₗ[k] H →ₗ[k] k) g) (counitForm h) =
        (counit (R := k) g * counit (R := k) h) • (LinearMap.mul' k k ∘ₗ map counit counit) :=
      TensorProduct.ext' fun x y => by simp; ring
    rw [← LinearMap.comp_apply (LinearMap.mul' k k), e, LinearMap.smul_apply,
      LinearMap.comp_apply, mul'_map_counit_comul]
    simp
  comm h g := by
    have L (x y : H ⊗[k] H) : TensorProduct.lid k H (map (lift counitForm) (LinearMap.mul' k H)
        (tensorTensorTensorComm k H H H H (x ⊗ₜ y))) =
        TensorProduct.lid k H (counit.rTensor H x) *
          TensorProduct.lid k H (counit.rTensor H y) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul h₁ h₂ =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul g₁ g₂ => simp; module
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy', mul_add]
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx', add_mul]
    have R (x y : H ⊗[k] H) : TensorProduct.rid k H (map (LinearMap.mul' k H ∘ₗ
        (TensorProduct.comm k H H).toLinearMap) (lift counitForm)
        (tensorTensorTensorComm k H H H H (x ⊗ₜ y))) =
        TensorProduct.rid k H (counit.lTensor H y) *
          TensorProduct.rid k H (counit.lTensor H x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul h₁ h₂ =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul g₁ g₂ => simp; module
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy', add_mul]
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx', mul_add]
    rw [L, R, Coalgebra.rTensor_counit_comul, Coalgebra.rTensor_counit_comul,
      Coalgebra.lTensor_counit_comul, Coalgebra.lTensor_counit_comul]
    simpa using hc h g

def coRMatrixOne : CoRMatrix (k := ℚ) 1 where
  r := counitForm
  isCoquasitriangular := isCoquasitriangular_counitForm fun x y =>
    (commute_of_eq_one (one_pow 2) x y).eq
  apply_gen i j l m := by
    have hε (i j : Fin 2) : counit (R := ℚ) (gen i j : QuantumSLTwo ℚ (1 ^ 2)) =
        if i = j then 1 else 0 := by
      change counitAlgHom (gen i j : QuantumSLTwo ℚ (1 ^ 2)) = _
      simp [counitAlgHom]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [hε, rMatrix]

end ClassicalLimit

theorem isCoribbon_apply_mul_of_comul {H : Type*} [Ring H] [HopfAlgebra k H]
    {r : H →ₗ[k] H →ₗ[k] k} {θ : H →ₗ[k] k} (hθ : HopfAlgebra.IsCoribbon r θ) {g h : H}
    (hg : comul (R := k) g = g ⊗ₜ g) (hh : comul (R := k) h = h ⊗ₜ h) :
    θ (g * h) = r g h * r h g * (θ g * θ h) := by
  have := congrArg (fun f : WithConv (H ⊗[k] H →ₗ[k] k) => f.ofConv (g ⊗ₜ[k] h)) hθ.mul_apply
  simp [hg, hh, TensorProduct.comul_tmul] at this
  linear_combination this

theorem isCoribbon_rat :
    HopfAlgebra.IsCoribbon (LinearMap.mul ℚ ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) := by
  have h1 : WithConv.toConv (LinearMap.mul' ℚ ℚ) = (1 : WithConv (ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ)) := by
    rw [LinearMap.convOne_def]; congr 1; exact TensorProduct.ext' fun x y => by simp [mul_comm]
  have hl : lift (LinearMap.mul ℚ ℚ) = LinearMap.mul' ℚ ℚ := rfl
  have e2 : lift (LinearMap.mul ℚ ℚ) ∘ₗ (TensorProduct.comm ℚ ℚ ℚ).toLinearMap =
      LinearMap.mul' ℚ ℚ := TensorProduct.ext' fun x y => by simp [mul_comm]
  refine ⟨⟨by rw [hl, h1]; exact isUnit_one, fun h g l => by simp <;> ring,
    fun g h l => by simp <;> ring, fun h g => by simp⟩, ?_, fun x => ?_, ?_, by simp⟩
  · have : WithConv.toConv (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = 1 := by
      rw [LinearMap.convOne_def]; congr 1
    rw [this]; exact isUnit_one
  · rw [TensorProduct.lid_eq_rid]
  · rw [e2, hl, TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp, h1, one_mul,
      one_mul]

theorem coribbonStructure_coTwist_gen (A : kˣ) (c : CoribbonStructure k A) :
    c.coTwist (gen 0 0) = -(A : k) ^ 3 ∧ c.coTwist (gen 1 1) = -(A : k) ^ 3 ∧
      c.coTwist (gen 0 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [c.coTwist_gen]

theorem coribbonStructure_coTwist_ad_da_bc
    (c : CoribbonStructure ℚ (Units.mk0 (2 : ℚ) two_ne_zero)) :
    c.coTwist (gen 0 0 * gen 1 1) = 16 ∧ c.coTwist (gen 1 1 * gen 0 0) = 241 ∧
      c.coTwist (gen 0 1 * gen 1 0) = 60 := by
  have key (x y : QuantumSLTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero ^ 2)) :=
    congrArg (fun f : WithConv (QuantumSLTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) ⊗[ℚ]
      QuantumSLTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) →ₗ[ℚ] ℚ) => f.ofConv (x ⊗ₜ[ℚ] y))
      c.isCoribbon.mul_apply
  have had := key (gen 0 0) (gen 1 1)
  have hda := key (gen 1 1) (gen 0 0)
  have hbc := key (gen 0 1) (gen 1 0)
  simp [LinearMap.convMul_apply, TensorProduct.comul_tmul, comul_gen, tmul_add, add_tmul,
    c.apply_gen, c.coTwist_gen, rMatrix] at had hda hbc
  norm_num at had hda hbc
  exact ⟨by linarith [had], by linarith [hda], by linarith [hbc]⟩

def rGen (A : kˣ) (i j l m : Fin 2) : k := rMatrix A (j, m) (l, i)

def coTwistGen (A : kˣ) (i j : Fin 2) : k := if i = j then -(A : k) ^ 3 else 0

def twistGenMul (A : kˣ) (i j l m : Fin 2) : k :=
  ∑ n : Fin 2, ∑ t : Fin 2, ∑ p : Fin 2, ∑ s : Fin 2,
    rGen A l p i n * rGen A n t p s * coTwistGen A t j * coTwistGen A s m

theorem twistGenMul_rels (A : kˣ) :
    twistGenMul A 0 1 0 0 = ((A ^ 2 : kˣ) : k) * twistGenMul A 0 0 0 1 ∧
    twistGenMul A 1 0 0 0 = ((A ^ 2 : kˣ) : k) * twistGenMul A 0 0 1 0 ∧
    twistGenMul A 1 1 0 1 = ((A ^ 2 : kˣ) : k) * twistGenMul A 0 1 1 1 ∧
    twistGenMul A 1 1 1 0 = ((A ^ 2 : kˣ) : k) * twistGenMul A 1 0 1 1 ∧
    twistGenMul A 1 0 0 1 = twistGenMul A 0 1 1 0 ∧
    twistGenMul A 0 0 1 1 = 1 + (((A ^ 2)⁻¹ : kˣ) : k) * twistGenMul A 0 1 1 0 ∧
    twistGenMul A 1 1 0 0 = 1 + ((A ^ 2 : kˣ) : k) * twistGenMul A 0 1 1 0 := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twistGenMul, rGen, coTwistGen, rMatrix, Fin.sum_univ_two, Units.val_pow_eq_pow_val,
    ← inv_pow]
  set u : k := (A : k)
  set v : k := ((A⁻¹ : kˣ) : k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring_nf
  · linear_combination (-u ^ 4 * (u * v) ^ 2 + (u * v) ^ 5 + (u * v) ^ 4 + (u * v) ^ 3 +
      (u * v) ^ 2 + u * v + 1) * hA
  · linear_combination (u ^ 4 * (u * v) ^ 2 * (u * v - 1) + (u * v) ^ 5 + (u * v) ^ 4 +
      (u * v) ^ 3 + (u * v) ^ 2 + u * v + 1 - u ^ 8) * hA

def signChar : ℤˣ →* ℚ := (Int.castRingHom ℚ : ℤ →* ℚ).comp (Units.coeHom ℤ)

def signBichar (g : ℤˣ) : ℤˣ →* ℚ := if g = 1 then 1 else signChar

def signForm : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun g => (MonoidAlgebra.lift ℚ ℚ ℤˣ (signBichar g)).toLinearMap)
    ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

def signTwist : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ := (MonoidAlgebra.lift ℚ ℚ ℤˣ signChar).toLinearMap

theorem signForm_single (g h : ℤˣ) (a b : ℚ) :
    signForm (MonoidAlgebra.single g a) (MonoidAlgebra.single h b) = a * b * signBichar g h := by
  simp [signForm, MonoidAlgebra.lift_single]
  ring

theorem signTwist_single (g : ℤˣ) (a : ℚ) :
    signTwist (MonoidAlgebra.single g a) = a * signChar g := by
  simp [signTwist, MonoidAlgebra.lift_single]

theorem signBichar_sq (g h : ℤˣ) : signBichar g h * signBichar g h = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    simp [signBichar, signChar]

theorem signBichar_comm (g h : ℤˣ) : signBichar g h = signBichar h g := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    simp [signBichar, signChar]

theorem signBichar_mul (g g' h : ℤˣ) :
    signBichar (g * g') h = signBichar g h * signBichar g' h := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or g' with rfl | rfl <;>
    rcases Int.units_eq_one_or h with rfl | rfl <;> simp [signBichar, signChar]

theorem signChar_mul_self (g : ℤˣ) : signChar g * signChar g = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signChar]

theorem toConv_lift_signForm_mul_self :
    WithConv.toConv (lift signForm) * WithConv.toConv (lift signForm) = 1 := by
  apply WithConv.ext
  ext g h
  simp [LinearMap.convMul_apply, TensorProduct.comul_tmul, signForm_single, signBichar_sq]

theorem toConv_signTwist_mul_self :
    WithConv.toConv signTwist * WithConv.toConv signTwist = 1 := by
  apply WithConv.ext
  ext g
  simp [LinearMap.convMul_apply, signTwist_single, signChar_mul_self]

theorem isCoquasitriangular_signForm : HopfAlgebra.IsCoquasitriangular signForm where
  isUnit := ⟨⟨_, _, toConv_lift_signForm_mul_self, toConv_lift_signForm_mul_self⟩, rfl⟩
  apply_mul_right h g l := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single c a =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp_all [mul_add, TensorProduct.map_add_left]
    | single d b =>
    induction l using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp_all [add_mul, TensorProduct.map_add_right]
    | single e f =>
      simp [MonoidAlgebra.single_mul_single, signForm_single, signBichar_comm c, signBichar_mul]
      ring
  apply_mul_left g h l := by
    induction l using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single c a =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp_all [add_mul, TensorProduct.map_add_left]
    | single d b =>
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp_all [mul_add, TensorProduct.map_add_right]
    | single e f =>
      simp [MonoidAlgebra.single_mul_single, signForm_single, signBichar_mul]
      ring
  comm h g := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
    | single c a =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | single d b =>
      simp [MonoidAlgebra.single_mul_single, signForm_single, signBichar_comm c, mul_comm c]
      ring

theorem isCoribbon_signForm : HopfAlgebra.IsCoribbon signForm signTwist where
  isCoquasitriangular := isCoquasitriangular_signForm
  isUnit := ⟨⟨_, _, toConv_signTwist_mul_self, toConv_signTwist_mul_self⟩, rfl⟩
  central x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single c a => simp [signTwist_single, MonoidAlgebra.smul_single, mul_comm]
  mul_apply := by
    apply WithConv.ext
    ext g h
    simp [LinearMap.convMul_apply, TensorProduct.comul_tmul, signForm_single, signTwist_single,
      MonoidAlgebra.single_mul_single]
    rw [signBichar_comm h, signBichar_sq, one_mul]
  antipode_comp := by
    ext g
    simp [signTwist_single, Int.units_inv_eq_self]

def negOneChar {q : kˣ} (hq : q = 1) : QuantumSLTwo k q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => if ij.1 = ij.2 then -1 else 0, by
    subst hq; rintro _ _ ⟨⟩ <;> simp⟩

theorem negOneChar_gen {q : kˣ} (hq : q = 1) (i j : Fin 2) :
    negOneChar hq (gen i j : QuantumSLTwo k q) = if i = j then -1 else 0 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem isCoribbon_negOneChar {q : kˣ} (hq : q = 1) :
    HopfAlgebra.IsCoribbon (counitForm : QuantumSLTwo k q →ₗ[k] _)
      (negOneChar hq).toLinearMap := by
  have hc (x y : QuantumSLTwo k q) : x * y = y * x := (commute_of_eq_one hq x y).eq
  have sq : (Algebra.TensorProduct.lmul' k).comp
      ((Algebra.TensorProduct.map (negOneChar hq) (negOneChar hq)).comp comulAlgHom) =
      (counitAlgHom : QuantumSLTwo k q →ₐ[k] k) := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [comulAlgHom, counitAlgHom, negOneChar_gen]
  have cen : (Algebra.TensorProduct.lid k _).toAlgHom.comp
      ((Algebra.TensorProduct.map (negOneChar hq) (AlgHom.id k _)).comp comulAlgHom) =
      (Algebra.TensorProduct.rid k k _).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k _) (negOneChar hq)).comp
        (comulAlgHom : QuantumSLTwo k q →ₐ[k] _)) := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [comulAlgHom, negOneChar_gen]
  have hsq : WithConv.toConv (negOneChar hq).toLinearMap *
      WithConv.toConv (negOneChar hq).toLinearMap = 1 :=
    WithConv.ext (LinearMap.ext fun x => congr($sq x))
  refine ⟨isCoquasitriangular_counitForm hc, ⟨⟨_, _, hsq, hsq⟩, rfl⟩, fun x => ?_, ?_, ?_⟩
  · exact congr($cen x)
  · rw [toConv_lift_counitForm, toConv_lift_counitForm_comm, one_mul, one_mul]
    congr 1
    exact TensorProduct.ext' fun x y => by simp
  · refine LinearMap.ext fun x => ?_
    have hS (x : QuantumSLTwo k q) :
        HopfAlgebra.antipode k x = MulOpposite.unop (antipodeAlgHom x) := rfl
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    induction y using FreeAlgebra.induction with
    | grade0 r => simp [hS]
    | grade1 ij =>
      obtain ⟨i, j⟩ := ij
      subst hq
      fin_cases i <;> fin_cases j <;> simp [hS, antipodeAlgHom, negOneChar_gen]
    | mul a b ha hb =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul] at ha hb ⊢
      rw [hS, map_mul, MulOpposite.unop_mul, map_mul, ← hS, ← hS, ha, hb, mul_comm]
    | add a b ha hb =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add] at ha hb ⊢
      rw [ha, hb]

def coribbonStructureOne : CoribbonStructure ℚ 1 where
  toCoRMatrix := coRMatrixOne
  coTwist := (negOneChar (one_pow 2)).toLinearMap
  isCoribbon := isCoribbon_negOneChar (one_pow 2)
  coTwist_gen i j := by simp [negOneChar_gen]

section Braiding

variable {H V W : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem braiding_tmul (r : H →ₗ[k] H →ₗ[k] k) (ρV : LeftComodule k H V)
    (ρW : LeftComodule k H W) {v : V} {w : W} {g h : H} {v' : V} {w' : W}
    (hv : ρV.coact v = g ⊗ₜ v') (hw : ρW.coact w = h ⊗ₜ w') :
    LeftComodule.braiding r ρV ρW (v ⊗ₜ w) = r h g • (w' ⊗ₜ v') := by
  simp [LeftComodule.braiding, hv, hw]

theorem braiding_of_trivial [One H] (r : H →ₗ[k] H →ₗ[k] k) (ρV : LeftComodule k H V)
    (ρW : LeftComodule k H W) (hV : ∀ v, ρV.coact v = 1 ⊗ₜ v) (hW : ∀ w, ρW.coact w = 1 ⊗ₜ w)
    (hr : r 1 1 = 1) :
    LeftComodule.braiding r ρV ρW = (TensorProduct.comm k V W).toLinearMap :=
  TensorProduct.ext' fun v w => by simp [LeftComodule.braiding, hV, hW, hr]

end Braiding

section Cobraided

variable {H V W : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]
  [Ring V] [Algebra k V] [Ring W] [Algebra k W]

theorem cobraidedMul_one_tmul (r : H →ₗ[k] H →ₗ[k] k) (ρV : LeftComodule k H V)
    (ρW : LeftComodule k H W) (v : V) (w : W) :
    LeftComodule.cobraidedMul r ρV ρW ((1 ⊗ₜ w) ⊗ₜ (v ⊗ₜ 1)) =
      LeftComodule.braiding r ρW ρV (w ⊗ₜ v) := by
  simp only [LeftComodule.cobraidedMul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul]
  generalize LeftComodule.braiding r ρW ρV (w ⊗ₜ v) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]

theorem cobraidedMul_tmul (r : H →ₗ[k] H →ₗ[k] k) (ρV : LeftComodule k H V)
    (ρW : LeftComodule k H W) {v v' v₀ : V} {w w' w₀ : W} {g h : H}
    (hw : ρW.coact w = h ⊗ₜ w₀) (hv' : ρV.coact v' = g ⊗ₜ v₀) :
    LeftComodule.cobraidedMul r ρV ρW ((v ⊗ₜ w) ⊗ₜ (v' ⊗ₜ w')) =
      r g h • ((v * v₀) ⊗ₜ (w₀ * w')) := by
  simp [LeftComodule.cobraidedMul, LeftComodule.braiding, hw, hv', TensorProduct.smul_tmul']

end Cobraided

section Fusion

variable {H A : Type*} [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]

theorem fusionMul_tmul {r : H →ₗ[k] H →ₗ[k] k} (hr : HopfAlgebra.IsCoquasitriangular r)
    (ρ : LeftComodule k (H ⊗[k] H) A) {x y x' y' : A} {g g' h h' : H}
    (hx : ρ.coact x = (g ⊗ₜ g') ⊗ₜ x') (hy : ρ.coact y = (h ⊗ₜ h') ⊗ₜ y') :
    LeftComodule.fusionMul hr ρ (x ⊗ₜ y) =
      (counit (R := k) g * counit (R := k) h' * r h g') • (x' * y') := by
  simp [LeftComodule.fusionMul, hx, hy]
  congr 1
  ring

theorem fusionMul_tensor_left_right {V W : Type*} [Ring V] [Algebra k V] [Ring W] [Algebra k W]
    {r : H →ₗ[k] H →ₗ[k] k} (hr : HopfAlgebra.IsCoquasitriangular r)
    (ρV : LeftComodule k H V) (ρW : LeftComodule k H W) (ρ : LeftComodule k (H ⊗[k] H) (V ⊗[k] W))
    (hρ : ∀ v w, ρ.coact (v ⊗ₜ w) = tensorTensorTensorComm k H V H W (ρV.coact v ⊗ₜ ρW.coact w))
    (h1V : ρV.coact 1 = 1 ⊗ₜ 1) (h1W : ρW.coact 1 = 1 ⊗ₜ 1) (hr1 : r 1 1 = 1) (v : V) (w : W) :
    LeftComodule.fusionMul hr ρ ((v ⊗ₜ 1) ⊗ₜ (1 ⊗ₜ w)) = v ⊗ₜ w ∧
      LeftComodule.fusionMul hr ρ ((1 ⊗ₜ w) ⊗ₜ (v ⊗ₜ 1)) =
        LeftComodule.braiding r ρW ρV (w ⊗ₜ v) := by
  have eV := LinearMap.congr_fun ρV.counit_coact v
  have eW := LinearMap.congr_fun ρW.counit_coact w
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at eV eW
  constructor
  · conv_rhs => rw [← eV, ← eW]
    simp only [LeftComodule.fusionMul, LinearMap.comp_apply, map_tmul, hρ, h1V, h1W]
    generalize ρV.coact v = s
    generalize ρW.coact w = t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [add_tmul, map_add, hs, hs']
    | tmul g v' =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [tmul_add, map_add, ht, ht']
      | tmul h w' => simp [hr1, TensorProduct.smul_tmul', smul_smul, mul_comm]
  · simp only [LeftComodule.fusionMul, LeftComodule.braiding, LinearMap.comp_apply, map_tmul,
      hρ, h1V, h1W, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    generalize ρV.coact v = s
    generalize ρW.coact w = t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [add_tmul, tmul_add, map_add, hs, hs']
    | tmul g v' =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [add_tmul, tmul_add, map_add, ht, ht']
      | tmul h w' => simp [TensorProduct.smul_tmul']

theorem fusionCoact_apply (ρ : LeftComodule k (H ⊗[k] H) A) {x x' : A} {g g' : H}
    (hx : ρ.coact x = (g ⊗ₜ g') ⊗ₜ x') : LeftComodule.fusionCoact ρ x = (g * g') ⊗ₜ x' := by
  simp [LeftComodule.fusionCoact, hx]

end Fusion

section Transmutation

variable {H : Type*} [Ring H] [HopfAlgebra k H]

theorem sandwichComul_apply (μ : H ⊗[k] H →ₗ[k] H) {x x₁ y x₂ x₃ : H}
    (hx : comul (R := k) x = x₁ ⊗ₜ y) (hy : comul (R := k) y = x₂ ⊗ₜ x₃) :
    HopfAlgebra.sandwichComul μ x = x₂ ⊗ₜ μ (x₁ ⊗ₜ x₃) := by
  simp only [HopfAlgebra.sandwichComul, LinearMap.comp_apply, hx, LinearMap.lTensor_tmul, hy]
  simp

theorem transmutedMul_tmul (r : H →ₗ[k] H →ₗ[k] k) {x x' x₁ x₂ x₃ y y₁ y₂ : H}
    (hx : comul (R := k) x = x₁ ⊗ₜ x') (hx' : comul (R := k) x' = x₂ ⊗ₜ x₃)
    (hy : comul (R := k) y = y₁ ⊗ₜ y₂) :
    HopfAlgebra.transmutedMul r (x ⊗ₜ y) =
      r (HopfAlgebra.antipode k x₁ * x₃) (HopfAlgebra.antipode k y₁) • (x₂ * y₂) := by
  simp only [HopfAlgebra.transmutedMul, HopfAlgebra.sandwichComul, LinearMap.comp_apply,
    TensorProduct.map_tmul, hx, LinearMap.lTensor_tmul, hx']
  simp [hy]

theorem transmutedAntipode_apply (r : H →ₗ[k] H →ₗ[k] k) {x u u' x₁ x₂ x₃ x₄ : H}
    (hx : comul (R := k) x = u ⊗ₜ x₄) (hu : comul (R := k) u = x₁ ⊗ₜ u')
    (hu' : comul (R := k) u' = x₂ ⊗ₜ x₃) :
    HopfAlgebra.transmutedAntipode r x =
      r (HopfAlgebra.antipode k (HopfAlgebra.antipode k x₃) * HopfAlgebra.antipode k x₁) x₄ •
        HopfAlgebra.antipode k x₂ := by
  simp only [HopfAlgebra.transmutedAntipode, HopfAlgebra.sandwichComul, LinearMap.comp_apply,
    hx, LinearMap.rTensor_tmul, hu, LinearMap.lTensor_tmul, hu']
  simp

end Transmutation

theorem braided_exists_algHom_gen_eq_of_det (M : Matrix.SpecialLinearGroup (Fin 2) k) :
    ∃ f : BraidedQuantumSLTwo k 1 →ₐ[k] k, ∀ i j,
      f (BraidedQuantumSLTwo.gen i j) = (M : Matrix (Fin 2) (Fin 2) k) i j := by
  have hM := M.2
  rw [Matrix.det_fin_two] at hM
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij =>
    (M : Matrix (Fin 2) (Fin 2) k) ij.1 ij.2, ?_⟩, fun i j => ?_⟩
  · rintro _ _ ⟨⟩ <;> simp <;> first | ring1 | linear_combination hM
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braided_exists_algHom_antidiag (q : kˣ) :
    ∃ f : BraidedQuantumSLTwo k q →ₐ[k] k, ∀ i j,
      f (BraidedQuantumSLTwo.gen i j) = ![![0, 1], ![-((q⁻¹ : kˣ) : k) ^ 2, 0]] i j := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij =>
    ![![0, 1], ![-((q⁻¹ : kˣ) : k) ^ 2, 0]] ij.1 ij.2, ?_⟩, fun i j => ?_⟩
  · rintro _ _ ⟨⟩ <;> simp <;> linear_combination ((q : k) * ((q⁻¹ : kˣ) : k) + 1) * hq
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braided_exists_algHom_counit (q : kˣ) :
    ∃ f : BraidedQuantumSLTwo k q →ₐ[k] k, ∀ i j,
      f (BraidedQuantumSLTwo.gen i j) = if i = j then 1 else 0 := by
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij =>
    if ij.1 = ij.2 then 1 else 0, ?_⟩, fun i j => ?_⟩
  · rintro _ _ ⟨⟩ <;> simp
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braided_exists_algHom_counit_rat :
    ∃ f : BraidedQuantumSLTwo ℚ (Units.mk0 2 two_ne_zero) →ₐ[ℚ] ℚ, ∀ i j,
      f (BraidedQuantumSLTwo.gen i j) = if i = j then 1 else 0 :=
  braided_exists_algHom_counit _

def frobeniusIntOne : Frobenius ℤ 1 1 where
  toAlgHom := AlgHom.id ℤ _
  map_gen _ _ := (pow_one _).symm

section Skew

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

theorem pow_mul_of_skew {x y : R} {s : K} (h : y * x = s • (x * y)) (n : ℕ) :
    y ^ n * x = s ^ n • (x * y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      pow_succ', mul_comm s, mul_assoc]

theorem pow_mul_pow_of_skew {x y : R} {s : K} (h : y * x = s • (x * y)) (m n : ℕ) :
    y ^ m * x ^ n = s ^ (m * n) • (x ^ n * y ^ m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, pow_mul_of_skew h, mul_smul_comm,
      smul_smul, ← mul_assoc, ← pow_succ, ← pow_add, mul_add, mul_one]

theorem cube_rels {a b c d : R} {q q' : K} (hq : q * q' = 1) (h3 : 1 + q + q ^ 2 = 0)
    (rba : b * a = q • (a * b)) (rca : c * a = q • (a * c)) (rdb : d * b = q • (b * d))
    (rdc : d * c = q • (c * d)) (rcb : c * b = b * c) (rad : a * d = 1 + q' • (b * c))
    (rda : d * a = 1 + q • (b * c)) :
    a ^ 3 * d ^ 3 = 1 + b ^ 3 * c ^ 3 ∧ d ^ 3 * a ^ 3 = 1 + b ^ 3 * c ^ 3 := by
  have q3 : q ^ 3 = 1 := by linear_combination (q - 1) * h3
  have hq' : q' = q ^ 2 := by linear_combination (-q') * q3 + q ^ 2 * hq
  set x := b * c with hx
  have hbc : b ^ 3 * c ^ 3 = x ^ 3 := ((Commute.mul_pow rcb.symm) 3).symm
  have hxa : a * x = q • (x * a) := by
    have : x * a = q ^ 2 • (a * x) := by
      rw [hx, mul_assoc, rca, mul_smul_comm, ← mul_assoc, rba, smul_mul_assoc, smul_smul,
        mul_assoc, pow_two]
    rw [this, smul_smul, ← pow_succ', q3, one_smul]
  have hdx : d * x = q ^ 2 • (x * d) := by
    rw [hx, ← mul_assoc, rdb, smul_mul_assoc, mul_assoc, rdc, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_two]
  have stepA (n : ℕ) :
      a ^ (n + 1) * d ^ (n + 1) = (1 + (q' * q ^ n) • x) * (a ^ n * d ^ n) := by
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a, rad, add_mul, one_mul, smul_mul_assoc,
      mul_add, mul_smul_comm, ← mul_assoc, pow_mul_of_skew hxa, smul_mul_assoc, smul_smul,
      add_mul, one_mul, smul_mul_assoc, mul_assoc]
  have stepD (n : ℕ) : d ^ (n + 1) * a ^ (n + 1) =
      (1 + (q * (q ^ 2) ^ n) • x) * (d ^ n * a ^ n) := by
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc d, rda, add_mul, one_mul, smul_mul_assoc,
      mul_add, mul_smul_comm, ← mul_assoc, pow_mul_of_skew hdx, smul_mul_assoc, smul_smul,
      add_mul, one_mul, smul_mul_assoc, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [stepA 2, stepA 1, stepA 0, hbc]
    simp only [pow_zero, mul_one, add_mul, mul_add, one_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add, ← mul_assoc, pow_succ, hq']
    match_scalars <;>
      first
      | ring1
      | linear_combination (q ^ 6 + q ^ 3 + 1) * q3
      | linear_combination q ^ 2 * h3 | linear_combination -q ^ 2 * h3
      | linear_combination q ^ 5 * h3
  · rw [stepD 2, stepD 1, stepD 0, hbc]
    simp only [pow_zero, mul_one, add_mul, mul_add, one_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add, ← mul_assoc, pow_succ]
    match_scalars <;>
      first
      | ring1
      | linear_combination (q ^ 6 + q ^ 3 + 1) * q3
      | linear_combination q ^ 2 * h3 | linear_combination -q ^ 2 * h3
      | linear_combination q ^ 5 * h3 | linear_combination -q ^ 5 * h3
      | linear_combination q * (1 - q + q ^ 2) * h3
      | linear_combination -q * (1 - q + q ^ 2) * h3
      | linear_combination q ^ 4 * (1 - q + q ^ 2) * h3

end Skew

def frobeniusCube (q : kˣ) (h3 : 1 + (q : k) + (q : k) ^ 2 = 0) : Frobenius k q 3 where
  toAlgHom := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => gen ij.1 ij.2 ^ 3, by
    have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
    have q9 : (q : k) ^ (3 * 3) = 1 := by
      rw [pow_mul, show (q : k) ^ 3 = 1 by linear_combination ((q : k) - 1) * h3, one_pow]
    have rel {x y : FreeAlgebra k (Fin 2 × Fin 2)} (h : Rel k q x y) :
        RingQuot.mkAlgHom k (Rel k q) x = RingQuot.mkAlgHom k (Rel k q) y :=
      RingQuot.mkAlgHom_rel k h
    have rba := rel Rel.ba; have rca := rel Rel.ca; have rdb := rel Rel.db
    have rdc := rel Rel.dc; have rcb := rel Rel.cb; have rad := rel Rel.ad
    have rda := rel Rel.da
    simp only [map_mul, map_smul, map_add, map_one] at rba rca rdb rdc rcb rad rda
    obtain ⟨hA, hD⟩ := cube_rels hq h3 rba rca rdb rdc rcb rad rda
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Units.val_one,
        inv_one, one_smul, hA, hD]
    · rw [pow_mul_pow_of_skew rba, q9, one_smul]
    · rw [pow_mul_pow_of_skew rca, q9, one_smul]
    · rw [pow_mul_pow_of_skew rdb, q9, one_smul]
    · rw [pow_mul_pow_of_skew rdc, q9, one_smul]
    · rw [pow_mul_pow_of_skew (s := (1 : k)) (by rw [one_smul, rcb]), one_pow, one_smul]⟩
  map_gen _ _ :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

def omega : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

theorem one_add_omega_add_sq : 1 + (omega : ℂ) + (omega : ℂ) ^ 2 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simpa [omega, Finset.sum_range_succ, add_assoc] using h

def frobeniusC3 : Frobenius ℂ omega 3 :=
  frobeniusCube omega one_add_omega_add_sq

theorem frobenius_isEmpty_zero [Nontrivial k] (q : kˣ) : IsEmpty (Frobenius k q 0) := by
  refine ⟨fun F => ?_⟩
  have h := congrArg (fun x => counitAlgHom (q := q) (F.toAlgHom x))
    (RingQuot.mkAlgHom_rel k (Rel.ad (k := k) (q := 1)))
  simp only [map_mul, map_add, map_one, map_smul] at h
  simp [F.map_gen] at h

theorem frobenius_toAlgHom_eq {q : kˣ} {N : ℕ} (F G : Frobenius k q N) :
    F.toAlgHom = G.toAlgHom := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j⟩
  exact (F.map_gen i j).trans (G.map_gen i j).symm

def centralFrobeniusIntOne : CentralFrobenius ℤ 1 1 where
  toFrobenius := frobeniusIntOne
  isPrimitiveRoot := by rw [Units.val_one]; exact IsPrimitiveRoot.one
  odd := odd_one

def centralFrobeniusC3 : CentralFrobenius ℂ omega 3 where
  toFrobenius := frobeniusC3
  isPrimitiveRoot := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  odd := ⟨1, rfl⟩

section CentralPlumbing

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

theorem commute_pow_left_of_skew {x y : R} {s : K} (h : y * x = s • (x * y)) {N : ℕ}
    (hN : s ^ N = 1) : Commute (x ^ N) y := by
  have := pow_mul_pow_of_skew h 1 N
  simp only [pow_one, one_mul, hN, one_smul] at this
  exact this.symm

theorem commute_pow_right_of_skew {x y : R} {s : K} (h : y * x = s • (x * y)) {N : ℕ}
    (hN : s ^ N = 1) : Commute (y ^ N) x := by
  have := pow_mul_pow_of_skew h N 1
  simp only [pow_one, mul_one, hN, one_smul] at this
  exact this

theorem mul_pow_succ_of_det {x y z : R} {s t : K} (hst : s * t = 1)
    (hzy : z * y = 1 + s • x) (hyz : y * z = 1 + t • x) (hxy : x * y = s ^ 2 • (y * x))
    (n : ℕ) :
    z * y ^ (n + 1) = y ^ (n + 1) * z + (t * (s ^ (2 * (n + 1)) - 1)) • (y ^ n * x) := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_mul, hzy, hyz, add_assoc, ← add_smul]
    congr 2
    linear_combination (-s) * hst
  | succ n ih =>
    calc z * y ^ (n + 1 + 1) = z * y ^ (n + 1) * y := by rw [pow_succ y (n + 1), mul_assoc]
      _ = y ^ (n + 1) * (z * y) + (t * (s ^ (2 * (n + 1)) - 1)) • (y ^ n * (x * y)) := by
          rw [ih, add_mul, mul_assoc, smul_mul_assoc, mul_assoc]
      _ = y ^ (n + 1) + s • (y ^ (n + 1) * x) +
            (t * (s ^ (2 * (n + 1)) - 1) * s ^ 2) • (y ^ (n + 1) * x) := by
          rw [hzy, hxy, mul_add (y ^ (n + 1)), mul_one (y ^ (n + 1)), mul_smul_comm,
            mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]
      _ = y ^ (n + 1) + t • (y ^ (n + 1) * x) +
            (t * (s ^ (2 * (n + 1 + 1)) - 1)) • (y ^ (n + 1) * x) := by
          rw [add_assoc, add_assoc, ← add_smul, ← add_smul]
          congr 2
          linear_combination (-s) * hst
      _ = y ^ (n + 1 + 1) * z + (t * (s ^ (2 * (n + 1 + 1)) - 1)) • (y ^ (n + 1) * x) := by
          rw [pow_succ y (n + 1), mul_assoc, hyz, mul_add (y ^ (n + 1)), mul_one (y ^ (n + 1)),
            mul_smul_comm]

theorem commute_pow_of_det {x y z : R} {s t : K} (hst : s * t = 1)
    (hzy : z * y = 1 + s • x) (hyz : y * z = 1 + t • x) (hxy : x * y = s ^ 2 • (y * x))
    {N : ℕ} (hN : s ^ N = 1) : Commute (y ^ N) z := by
  cases N with
  | zero => rw [pow_zero]; exact Commute.one_left z
  | succ n =>
    have h := mul_pow_succ_of_det hst hzy hyz hxy n
    have h2 : s ^ (2 * (n + 1)) = 1 := by rw [mul_comm, pow_mul, hN, one_pow]
    rw [h2, sub_self, mul_zero, zero_smul, add_zero] at h
    exact h.symm

end CentralPlumbing

theorem gen_rels (q : kˣ) :
    (gen 0 1 : QuantumSLTwo k q) * gen 0 0 = (q : k) • (gen 0 0 * gen 0 1) ∧
    (gen 1 0 : QuantumSLTwo k q) * gen 0 0 = (q : k) • (gen 0 0 * gen 1 0) ∧
    (gen 1 1 : QuantumSLTwo k q) * gen 0 1 = (q : k) • (gen 0 1 * gen 1 1) ∧
    (gen 1 1 : QuantumSLTwo k q) * gen 1 0 = (q : k) • (gen 1 0 * gen 1 1) ∧
    (gen 1 0 : QuantumSLTwo k q) * gen 0 1 = (1 : k) • (gen 0 1 * gen 1 0) ∧
    (gen 0 0 : QuantumSLTwo k q) * gen 1 1 = 1 + ((q⁻¹ : kˣ) : k) • (gen 0 1 * gen 1 0) ∧
    (gen 1 1 : QuantumSLTwo k q) * gen 0 0 = 1 + (q : k) • (gen 0 1 * gen 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ba (k := k) (q := q))
  · simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ca (k := k) (q := q))
  · simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.db (k := k) (q := q))
  · simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.dc (k := k) (q := q))
  · simpa only [map_mul, one_smul] using RingQuot.mkAlgHom_rel k (Rel.cb (k := k) (q := q))
  · simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel k (Rel.ad (k := k) (q := q))
  · simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel k (Rel.da (k := k) (q := q))

theorem gen_pow_commute_gen {q : kˣ} {N : ℕ} (hN : (q : k) ^ N = 1) (i j l m : Fin 2) :
    Commute (gen i j ^ N : QuantumSLTwo k q) (gen l m) := by
  obtain ⟨rba, rca, rdb, rdc, rcb, rad, rda⟩ := gen_rels (k := k) q
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  have hq' : (q : k) ^ 2 * ((q⁻¹ : kˣ) : k) ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  have hN' : ((q⁻¹ : kˣ) : k) ^ N = 1 := by
    calc ((q⁻¹ : kˣ) : k) ^ N = ((q : k) * ((q⁻¹ : kˣ) : k)) ^ N := by rw [mul_pow, hN, one_mul]
      _ = 1 := by rw [hq, one_pow]
  have h1 : (1 : k) ^ N = 1 := one_pow N
  set x : QuantumSLTwo k q := gen 0 1 * gen 1 0 with hx
  have hxa : x * gen 0 0 = (q : k) ^ 2 • (gen 0 0 * x) := by
    rw [hx, mul_assoc, rca, mul_smul_comm, ← mul_assoc, rba, smul_mul_assoc, smul_smul,
      mul_assoc, pow_two]
  have hdx : gen 1 1 * x = (q : k) ^ 2 • (x * gen 1 1) := by
    rw [hx, ← mul_assoc, rdb, smul_mul_assoc, mul_assoc, rdc, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_two]
  have hxd : x * gen 1 1 = ((q⁻¹ : kˣ) : k) ^ 2 • (gen 1 1 * x) := by
    rw [hdx, smul_smul, mul_comm (((q⁻¹ : kˣ) : k) ^ 2), hq', one_smul]
  have hqi : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := by rw [mul_comm, hq]
  have cad : Commute (gen 0 0 ^ N : QuantumSLTwo k q) (gen 1 1) :=
    commute_pow_of_det hq rda rad hxa hN
  have cda : Commute (gen 1 1 ^ N : QuantumSLTwo k q) (gen 0 0) :=
    commute_pow_of_det hqi rad rda hxd hN'
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    first
    | exact Commute.pow_left (Commute.refl _) N
    | exact cad | exact cda
    | exact commute_pow_left_of_skew rba hN | exact commute_pow_right_of_skew rba hN
    | exact commute_pow_left_of_skew rca hN | exact commute_pow_right_of_skew rca hN
    | exact commute_pow_left_of_skew rdb hN | exact commute_pow_right_of_skew rdb hN
    | exact commute_pow_left_of_skew rdc hN | exact commute_pow_right_of_skew rdc hN
    | exact commute_pow_left_of_skew rcb h1 | exact commute_pow_right_of_skew rcb h1

theorem gen_pow_mem_center {q : kˣ} {N : ℕ} (hN : (q : k) ^ N = 1) (i j : Fin 2) :
    (gen i j ^ N : QuantumSLTwo k q) ∈ Subalgebra.center k (QuantumSLTwo k q) := by
  rw [Subalgebra.mem_center_iff]
  intro g
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k q) g
  induction w using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 lm => exact (gen_pow_commute_gen hN i j lm.1 lm.2).symm
  | mul u v hu hv => rw [map_mul]; exact Commute.mul_left hu hv
  | add u v hu hv => rw [map_add]; exact Commute.add_left hu hv

theorem centralFrobenius_toAlgHom_mem_center {q : kˣ} {N : ℕ} (F : CentralFrobenius k q N)
    (x : QuantumSLTwo k 1) :
    F.toAlgHom x ∈ Subalgebra.center k (QuantumSLTwo k q) := by
  have hN : (q : k) ^ N = 1 := F.isPrimitiveRoot.pow_eq_one
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k 1) x
  induction w using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 ij =>
    show F.toAlgHom (gen ij.1 ij.2) ∈ _
    rw [F.map_gen ij.1 ij.2]
    exact gen_pow_mem_center hN ij.1 ij.2
  | mul u v hu hv => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ hu hv
  | add u v hu hv => rw [map_add, map_add]; exact Subalgebra.add_mem _ hu hv

theorem centralFrobenius_commute {q : kˣ} {N : ℕ} (F : CentralFrobenius k q N)
    (x : QuantumSLTwo k 1) (y : QuantumSLTwo k q) : Commute (F.toAlgHom x) y :=
  ((Subalgebra.mem_center_iff.1 (centralFrobenius_toAlgHom_mem_center F x)) y).symm

theorem centralFrobenius_I_two :
    Nonempty (Frobenius ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 2) ∧
      IsEmpty (CentralFrobenius ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 2) := by
  refine ⟨?_, ⟨fun F => (Nat.not_odd_iff_even.2 even_two) F.odd⟩⟩
  have pow_mul_of_skew : ∀ {x y : QuantumSLTwo ℂ (Units.mk0 Complex.I Complex.I_ne_zero)}
      {s : ℂ}, y * x = s • (x * y) → ∀ n : ℕ, y ^ n * x = s ^ n • (x * y ^ n) := by
    intro x y s h n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
        pow_succ', mul_comm s, mul_assoc]
  have skew : ∀ {x y : QuantumSLTwo ℂ (Units.mk0 Complex.I Complex.I_ne_zero)} {s : ℂ},
      y * x = s • (x * y) → s ^ 4 = 1 → y ^ 2 * x ^ 2 = x ^ 2 * y ^ 2 := by
    intro x y s h hs
    have h2 := pow_mul_of_skew h 2
    rw [pow_two x, ← mul_assoc, h2, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul,
      ← pow_add, ← mul_assoc, ← pow_two, hs, one_smul]
  set Q := Units.mk0 Complex.I Complex.I_ne_zero with hQ
  have hQv : (Q : ℂ) = Complex.I := Units.val_mk0 _
  have hQi : ((Q⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
    rw [Units.val_inv_eq_inv_val, hQv, Complex.inv_I]
  have rba : (QuantumSLTwo.gen 0 1 : QuantumSLTwo ℂ Q) * QuantumSLTwo.gen 0 0 =
      Complex.I • (QuantumSLTwo.gen 0 0 * QuantumSLTwo.gen 0 1) := by
    rw [← hQv]
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel ℂ (QuantumSLTwo.Rel.ba (k := ℂ) (q := Q))
  have rca : (QuantumSLTwo.gen 1 0 : QuantumSLTwo ℂ Q) * QuantumSLTwo.gen 0 0 =
      Complex.I • (QuantumSLTwo.gen 0 0 * QuantumSLTwo.gen 1 0) := by
    rw [← hQv]
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel ℂ (QuantumSLTwo.Rel.ca (k := ℂ) (q := Q))
  have rdb : (QuantumSLTwo.gen 1 1 : QuantumSLTwo ℂ Q) * QuantumSLTwo.gen 0 1 =
      Complex.I • (QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 1) := by
    rw [← hQv]
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel ℂ (QuantumSLTwo.Rel.db (k := ℂ) (q := Q))
  have rdc : (QuantumSLTwo.gen 1 1 : QuantumSLTwo ℂ Q) * QuantumSLTwo.gen 1 0 =
      Complex.I • (QuantumSLTwo.gen 1 0 * QuantumSLTwo.gen 1 1) := by
    rw [← hQv]
    simpa only [map_mul, map_smul] using
      RingQuot.mkAlgHom_rel ℂ (QuantumSLTwo.Rel.dc (k := ℂ) (q := Q))
  have rcb : (QuantumSLTwo.gen 1 0 : QuantumSLTwo ℂ Q) * QuantumSLTwo.gen 0 1 =
      QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 0 := by
    simpa only [map_mul] using RingQuot.mkAlgHom_rel ℂ (QuantumSLTwo.Rel.cb (k := ℂ) (q := Q))
  have rad : (QuantumSLTwo.gen 0 0 : QuantumSLTwo ℂ Q) * QuantumSLTwo.gen 1 1 =
      1 + (-Complex.I) • (QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 0) := by
    rw [← hQi]
    simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel ℂ (QuantumSLTwo.Rel.ad (k := ℂ) (q := Q))
  have rda : (QuantumSLTwo.gen 1 1 : QuantumSLTwo ℂ Q) * QuantumSLTwo.gen 0 0 =
      1 + Complex.I • (QuantumSLTwo.gen 0 1 * QuantumSLTwo.gen 1 0) := by
    rw [← hQv]
    simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel ℂ (QuantumSLTwo.Rel.da (k := ℂ) (q := Q))
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  set a : QuantumSLTwo ℂ Q := QuantumSLTwo.gen 0 0 with ha
  set b : QuantumSLTwo ℂ Q := QuantumSLTwo.gen 0 1 with hb
  set c : QuantumSLTwo ℂ Q := QuantumSLTwo.gen 1 0 with hc
  set d : QuantumSLTwo ℂ Q := QuantumSLTwo.gen 1 1 with hd
  have hxa : a * (b * c) = (-1 : ℂ) • ((b * c) * a) := by
    have h : (b * c) * a = (-1 : ℂ) • (a * (b * c)) := by
      calc b * c * a = b * (c * a) := mul_assoc _ _ _
        _ = Complex.I • (b * a * c) := by rw [rca, mul_smul_comm, mul_assoc]
        _ = Complex.I • (Complex.I • (a * b) * c) := by rw [rba]
        _ = (-1 : ℂ) • (a * (b * c)) := by
            rw [smul_mul_assoc, smul_smul, ← pow_two, Complex.I_sq, mul_assoc]
    rw [h, smul_smul, neg_one_mul, neg_neg, one_smul]
  have hdx : d * (b * c) = (-1 : ℂ) • ((b * c) * d) := by
    calc d * (b * c) = d * b * c := (mul_assoc _ _ _).symm
      _ = Complex.I • (b * d * c) := by rw [rdb, smul_mul_assoc]
      _ = Complex.I • (b * (Complex.I • (c * d))) := by rw [mul_assoc, rdc]
      _ = (-1 : ℂ) • ((b * c) * d) := by
          rw [mul_smul_comm, smul_smul, ← pow_two, Complex.I_sq, mul_assoc]
  have hbc : b ^ 2 * c ^ 2 = (b * c) * (b * c) := by
    calc b ^ 2 * c ^ 2 = b * (b * c) * c := by simp only [pow_two, mul_assoc]
      _ = b * (c * b) * c := by rw [rcb]
      _ = (b * c) * (b * c) := by simp only [mul_assoc]
  have hAD : a ^ 2 * d ^ 2 = 1 + b ^ 2 * c ^ 2 := by
    calc a ^ 2 * d ^ 2 = a * (a * d) * d := by simp only [pow_two, mul_assoc]
      _ = (1 + (-Complex.I) • (b * c)) + (-Complex.I) • (a * (b * c) * d) := by
          rw [rad, mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc, rad]
      _ = (1 + (-Complex.I) • (b * c)) +
            (-Complex.I) • ((-1 : ℂ) • ((b * c) * (1 + (-Complex.I) • (b * c)))) := by
          rw [hxa, smul_mul_assoc, mul_assoc, rad]
      _ = 1 + b ^ 2 * c ^ 2 := by
          rw [hbc, mul_add, mul_one, mul_smul_comm]
          match_scalars <;>
            first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq
  have hDA : d ^ 2 * a ^ 2 = 1 + b ^ 2 * c ^ 2 := by
    calc d ^ 2 * a ^ 2 = d * (d * a) * a := by simp only [pow_two, mul_assoc]
      _ = (1 + Complex.I • (b * c)) + Complex.I • (d * (b * c) * a) := by
          rw [rda, mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc, rda]
      _ = (1 + Complex.I • (b * c)) +
            Complex.I • ((-1 : ℂ) • ((b * c) * (1 + Complex.I • (b * c)))) := by
          rw [hdx, smul_mul_assoc, mul_assoc, rda]
      _ = 1 + b ^ 2 * c ^ 2 := by
          rw [hbc, mul_add, mul_one, mul_smul_comm]
          match_scalars <;>
            first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq
  refine ⟨⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun ij => QuantumSLTwo.gen ij.1 ij.2 ^ 2,
    ?_⟩, fun _ _ =>
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩⟩
  rintro _ _ ⟨⟩ <;>
    simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Units.val_one,
      inv_one, one_smul]
  · exact skew rba hI4
  · exact skew rca hI4
  · exact skew rdb hI4
  · exact skew rdc hI4
  · exact ((Commute.pow_pow (rcb : Commute c b) 2 2))
  · exact hAD
  · exact hDA

theorem centralFrobenius_zmod3_near_miss :
    Nonempty (Frobenius (ZMod 3) 1 3) ∧ Odd 3 ∧ IsEmpty (CentralFrobenius (ZMod 3) 1 3) := by
  refine ⟨⟨frobeniusCube 1 (by rw [Units.val_one]; decide)⟩, ⟨1, rfl⟩, ⟨fun F => ?_⟩⟩
  have h := F.isPrimitiveRoot.eq_orderOf
  rw [Units.val_one, orderOf_one] at h
  exact absurd h (by decide)

section SquarePlumbing

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

theorem sq_mul_sq_of_skew {x y : R} {s : K} (h : y * x = s • (x * y)) (hs : s ^ 4 = 1) :
    y ^ 2 * x ^ 2 = x ^ 2 * y ^ 2 := by
  have h2 : y ^ 2 * x = s ^ 2 • (x * y ^ 2) := by
    rw [pow_two, mul_assoc, h, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      ← pow_two, mul_assoc]
  rw [pow_two x, ← mul_assoc, h2, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul,
    ← pow_add, ← mul_assoc, ← pow_two, hs, one_smul]

end SquarePlumbing

def frobeniusSq (q : kˣ) (h4 : (q : k) ^ 4 = 1)
    (hi : ((q⁻¹ : kˣ) : k) + ((q⁻¹ : kˣ) : k) ^ 3 = 0) (h3 : (q : k) + (q : k) ^ 3 = 0) :
    Frobenius k q 2 where
  toAlgHom := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => gen ij.1 ij.2 ^ 2, by
    obtain ⟨rba, rca, rdb, rdc, rcb, rad, rda⟩ := gen_rels (k := k) q
    have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
    set a : QuantumSLTwo k q := gen 0 0
    set b : QuantumSLTwo k q := gen 0 1
    set c : QuantumSLTwo k q := gen 1 0
    set d : QuantumSLTwo k q := gen 1 1
    set p : k := ((q⁻¹ : kˣ) : k)
    have hcb : c * b = b * c := by rw [rcb, one_smul]
    have hxa : a * (b * c) = p ^ 2 • ((b * c) * a) := by
      have h : (b * c) * a = (q : k) ^ 2 • (a * (b * c)) := by
        rw [mul_assoc, rca, mul_smul_comm, ← mul_assoc, rba, smul_mul_assoc, smul_smul, ← pow_two,
          mul_assoc]
      rw [h, smul_smul, ← mul_pow, mul_comm p, hq, one_pow, one_smul]
    have hdx : d * (b * c) = (q : k) ^ 2 • ((b * c) * d) := by
      rw [← mul_assoc, rdb, smul_mul_assoc, mul_assoc, rdc, mul_smul_comm, smul_smul, ← pow_two,
        ← mul_assoc]
    have hbc : b ^ 2 * c ^ 2 = (b * c) * (b * c) := by
      calc b ^ 2 * c ^ 2 = b * (b * c) * c := by simp only [pow_two, mul_assoc]
        _ = b * (c * b) * c := by rw [hcb]
        _ = (b * c) * (b * c) := by simp only [mul_assoc]
    have hp4 : p ^ 4 = 1 := by rw [← one_pow 4, ← hq, mul_pow, h4, one_mul]
    have hAD : a ^ 2 * d ^ 2 = 1 + b ^ 2 * c ^ 2 := by
      calc a ^ 2 * d ^ 2 = a * (a * d) * d := by simp only [pow_two, mul_assoc]
        _ = (1 + p • (b * c)) + p • (a * (b * c) * d) := by
            rw [rad, mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc, rad]
        _ = (1 + p • (b * c)) + p • (p ^ 2 • ((b * c) * (1 + p • (b * c)))) := by
            rw [hxa, smul_mul_assoc, mul_assoc, rad]
        _ = 1 + b ^ 2 * c ^ 2 := by
            rw [hbc, mul_add, mul_one, mul_smul_comm]
            match_scalars <;> first | ring1 | linear_combination hi | linear_combination hp4
    have hDA : d ^ 2 * a ^ 2 = 1 + b ^ 2 * c ^ 2 := by
      calc d ^ 2 * a ^ 2 = d * (d * a) * a := by simp only [pow_two, mul_assoc]
        _ = (1 + (q : k) • (b * c)) + (q : k) • (d * (b * c) * a) := by
            rw [rda, mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc, rda]
        _ = (1 + (q : k) • (b * c)) +
              (q : k) • ((q : k) ^ 2 • ((b * c) * (1 + (q : k) • (b * c)))) := by
            rw [hdx, smul_mul_assoc, mul_assoc, rda]
        _ = 1 + b ^ 2 * c ^ 2 := by
            rw [hbc, mul_add, mul_one, mul_smul_comm]
            match_scalars <;> first | ring1 | linear_combination h3 | linear_combination h4
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Units.val_one,
        inv_one, one_smul]
    · exact sq_mul_sq_of_skew rba h4
    · exact sq_mul_sq_of_skew rca h4
    · exact sq_mul_sq_of_skew rdb h4
    · exact sq_mul_sq_of_skew rdc h4
    · exact Commute.pow_pow hcb 2 2
    · exact hAD
    · exact hDA⟩
  map_gen _ _ := (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem centralFrobenius_dual2_near_miss :
    ∃ q : (DualNumber (ZMod 2))ˣ, (q : DualNumber (ZMod 2)) = 1 + DualNumber.eps ∧
      Nonempty (Frobenius (DualNumber (ZMod 2)) q 2) ∧
      IsPrimitiveRoot (q : DualNumber (ZMod 2)) 2 ∧
      IsEmpty (CentralFrobenius (DualNumber (ZMod 2)) q 2) := by
  have h2 : (2 : DualNumber (ZMod 2)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (DualNumber (ZMod 2))) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have hsq : (1 + DualNumber.eps : DualNumber (ZMod 2)) * (1 + DualNumber.eps) = 1 := by
    linear_combination (DualNumber.eps_mul_eps (R := ZMod 2)) +
      (DualNumber.eps : DualNumber (ZMod 2)) * h2
  let q : (DualNumber (ZMod 2))ˣ := ⟨1 + DualNumber.eps, 1 + DualNumber.eps, hsq, hsq⟩
  have hqv : (q : DualNumber (ZMod 2)) = 1 + DualNumber.eps := rfl
  have hqi : ((q⁻¹ : (DualNumber (ZMod 2))ˣ) : DualNumber (ZMod 2)) = 1 + DualNumber.eps := rfl
  have hq2 : (q : DualNumber (ZMod 2)) ^ 2 = 1 := by rw [pow_two, hqv, hsq]
  have hne : (q : DualNumber (ZMod 2)) ≠ 1 := by
    intro h
    have := congrArg TrivSqZeroExt.snd h
    rw [hqv, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, DualNumber.snd_eps, zero_add] at this
    exact absurd this (by decide)
  refine ⟨q, hqv, ⟨frobeniusSq q ?_ ?_ ?_⟩, ?_, ⟨fun F => (Nat.not_odd_iff_even.2 even_two) F.odd⟩⟩
  · rw [show 4 = 2 * 2 from rfl, pow_mul, hq2, one_pow]
  · rw [hqi]
    linear_combination (3 + DualNumber.eps) * (DualNumber.eps_mul_eps (R := ZMod 2)) +
      (1 + 2 * DualNumber.eps) * h2
  · rw [hqv]
    linear_combination (3 + DualNumber.eps) * (DualNumber.eps_mul_eps (R := ZMod 2)) +
      (1 + 2 * DualNumber.eps) * h2
  · refine IsPrimitiveRoot.mk_of_lt _ two_pos hq2 fun l hl hl2 => ?_
    obtain rfl : l = 1 := by omega
    rw [pow_one]; exact hne

theorem frobenius_I_two_not_commute :
    ∀ F : Frobenius ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 2,
      ¬ Commute (F.toAlgHom (gen 0 0)) (gen 0 1) := by
  intro F h
  rw [F.map_gen] at h
  set Q := Units.mk0 Complex.I Complex.I_ne_zero
  have hQv : (Q : ℂ) = Complex.I := Units.val_mk0 _
  have hQi : ((Q⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
    rw [Units.val_inv_eq_inv_val, hQv, Complex.inv_I]
  let M : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun ij =>
    if ij = (0, 0) then !![1, 0; 0, Complex.I] else if ij = (0, 1) then !![0, 1; 0, 0]
    else if ij = (1, 0) then 0 else !![1, 0; 0, -Complex.I]
  let ρ : QuantumSLTwo ℂ Q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ M, by
      rintro _ _ ⟨⟩ <;>
        simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply] <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Prod.mk.injEq, one_ne_zero, and_false, ↓reduceIte, Fin.zero_eta,
          Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Fin.sum_univ_two, mul_one, Matrix.cons_val_one, mul_zero, add_zero,
          hQv, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
          Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul,
          Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, zero_add, Matrix.empty_mul,
          Equiv.symm_apply_apply, Matrix.smul_apply, M, Fin.mk_one, one_mul, zero_mul, and_true,
          zero_ne_one, and_self, Matrix.zero_apply, Finset.sum_const_zero, Pi.zero_apply, mul_neg,
          Complex.I_mul_I, neg_neg, hQi, smul_zero, Matrix.add_apply, Matrix.one_apply_eq,
          neg_zero, ne_eq, not_false_eq_true, Matrix.one_apply_ne, neg_mul]⟩
  have hρ (i j : Fin 2) : ρ (gen i j) = M (i, j) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have := congrArg (fun X => ρ X 0 1) h.eq
  simp only [Fin.isValue, pow_two, map_mul, hρ, ↓reduceIte, Matrix.cons_mul, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul,
    Matrix.empty_vecMul, add_zero, Matrix.smul_cons, smul_eq_mul, mul_zero, Complex.I_mul_I,
    Matrix.smul_empty, zero_add, Matrix.empty_mul, Equiv.symm_apply_apply, Prod.mk.injEq,
    one_ne_zero, and_false, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_one,
    mul_neg, M] at this
  exact two_ne_zero (by linear_combination this : (2 : ℂ) = 0)

theorem isPrimitiveRoot_sq_of_orderOf (a A : ℂˣ) (hA : A = a ^ 2) (N : ℕ) (hN : orderOf a = N)
    (hodd : Odd N) : IsPrimitiveRoot ((A ^ 2 : ℂˣ) : ℂ) N := by
  rw [IsPrimitiveRoot.coe_units_iff, hA, ← pow_mul]
  have h := IsPrimitiveRoot.orderOf a
  rw [hN] at h
  exact h.pow_of_coprime _ (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hodd))

section TransmutationOne

section

variable {H : Type*} [Ring H] [HopfAlgebra k H]

theorem transmutedMul_counitForm (x y : H) :
    HopfAlgebra.transmutedMul (counitForm : H →ₗ[k] H →ₗ[k] k) (x ⊗ₜ y) = x * y := by
  have L (X Y : H ⊗[k] H) : TensorProduct.rid k H (map (LinearMap.mul' k H)
      (lift (counitForm : H →ₗ[k] H →ₗ[k] k)) (tensorTensorTensorComm k H H H H (X ⊗ₜ Y))) =
      TensorProduct.rid k H (counit.lTensor H X) * TensorProduct.rid k H (counit.lTensor H Y) := by
    induction X using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero, zero_mul]
    | tmul a m =>
      induction Y using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul, rid_tmul, mul_zero]
      | tmul b s =>
        simp only [counitForm, tensorTensorTensorComm_tmul, map_tmul, LinearMap.mul'_apply,
          lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply_apply, rid_tmul,
          LinearMap.lTensor_tmul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        module
      | add Y Y' hY hY' => simp only [tmul_add, map_add, hY, hY', mul_add]
    | add X X' hX hX' => simp only [add_tmul, map_add, hX, hX', add_mul]
  have hS (Y : H ⊗[k] H) : TensorProduct.rid k H (counit.lTensor H
      ((HopfAlgebra.antipode k).lTensor H (TensorProduct.comm k H H Y))) =
      TensorProduct.lid k H (counit.rTensor H Y) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [comm_tmul, LinearMap.lTensor_tmul, HopfAlgebra.counit_antipode,
        rid_tmul, LinearMap.rTensor_tmul, lid_tmul]
    | add Y Y' hY hY' => simp only [map_add, hY, hY']
  have hC (W : H ⊗[k] (H ⊗[k] H)) : TensorProduct.rid k H (counit.lTensor H
      ((LinearMap.mul' k H ∘ₗ map (HopfAlgebra.antipode k) .id).lTensor H
        (TensorProduct.assoc k H H H ((TensorProduct.comm k H H).toLinearMap.rTensor H
          ((TensorProduct.assoc k H H H).symm W))))) =
      TensorProduct.lid k H (LinearMap.rTensor H (Coalgebra.counit (R := k) (A := H))
        (LinearMap.lTensor H ((TensorProduct.rid k H).toLinearMap ∘ₗ
          LinearMap.lTensor H (Coalgebra.counit (R := k) (A := H))) W)) := by
    induction W using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a bc =>
      induction bc using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero]
      | tmul b c =>
        simp only [assoc_symm_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, comm_tmul,
          assoc_tmul, LinearMap.lTensor_tmul, LinearMap.coe_comp, Function.comp_apply, map_tmul,
          LinearMap.id_coe, id_eq, LinearMap.mul'_apply, Bialgebra.counit_mul,
          HopfAlgebra.counit_antipode, rid_tmul, tmul_smul, map_smul, lid_tmul]
        module
      | add Y Y' hY hY' => simp only [tmul_add, map_add, hY, hY']
    | add W W' hW hW' => simp only [map_add, hW, hW']
  have hid : ((TensorProduct.rid k H).toLinearMap ∘ₗ (counit : H →ₗ[k] k).lTensor H) ∘ₗ comul =
      LinearMap.id :=
    LinearMap.ext fun z => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        lTensor_counit_comul, rid_tmul, one_smul, LinearMap.id_coe, id_eq]
  simp only [HopfAlgebra.transmutedMul, HopfAlgebra.sandwichComul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_tmul]
  rw [L, hC, hS, ← LinearMap.lTensor_comp_apply, hid, LinearMap.lTensor_id, LinearMap.id_apply,
    Coalgebra.rTensor_counit_comul, Coalgebra.rTensor_counit_comul]
  simp only [lid_tmul, one_smul]

end

variable {q : kˣ}

theorem val_inv_eq_one_of_val_eq_one (hq : (q : k) = 1) : ((q⁻¹ : kˣ) : k) = 1 := by
  calc ((q⁻¹ : kˣ) : k) = ((q⁻¹ : kˣ) : k) * (q : k) := by rw [hq, mul_one]
    _ = 1 := q.inv_mul

def toBraidedOfEqOne (hq : (q : k) = 1) : QuantumSLTwo k q →ₐ[k] BraidedQuantumSLTwo k q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => BraidedQuantumSLTwo.gen ij.1 ij.2, by
    have hqi := val_inv_eq_one_of_val_eq_one hq
    have rel {x y : FreeAlgebra k (Fin 2 × Fin 2)} (h : BraidedQuantumSLTwo.Rel k q x y) :
        RingQuot.mkAlgHom k (BraidedQuantumSLTwo.Rel k q) x =
          RingQuot.mkAlgHom k (BraidedQuantumSLTwo.Rel k q) y :=
      RingQuot.mkAlgHom_rel k h
    have rba := rel .ba; have rca := rel .ca; have rda := rel .da; have rbc := rel .bc
    have rdb := rel .db; have rcd := rel .cd; have rdet := rel .det
    simp only [map_mul, map_sub, map_one, hq, hqi, one_pow, one_smul, sub_self, zero_smul,
      add_zero] at rba rca rda rbc rdb rcd rdet
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, hq, hqi, one_smul]
    · exact rba
    · exact rca
    · exact rdb
    · exact rcd.symm
    · exact rbc.symm
    · rw [← rdet, rbc]; abel
    · rw [rda, ← rdet, rbc]; abel⟩

theorem toBraidedOfEqOne_gen (hq : (q : k) = 1) (i j : Fin 2) :
    toBraidedOfEqOne hq (gen i j) = BraidedQuantumSLTwo.gen i j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

def ofBraidedOfEqOne (hq : (q : k) = 1) : BraidedQuantumSLTwo k q →ₐ[k] QuantumSLTwo k q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => gen ij.1 ij.2, by
    have hqi := val_inv_eq_one_of_val_eq_one hq
    have rel {x y : FreeAlgebra k (Fin 2 × Fin 2)} (h : Rel k q x y) :
        RingQuot.mkAlgHom k (Rel k q) x = RingQuot.mkAlgHom k (Rel k q) y :=
      RingQuot.mkAlgHom_rel k h
    have rba := rel .ba; have rca := rel .ca; have rdb := rel .db; have rdc := rel .dc
    have rcb := rel .cb; have rad := rel .ad; have rda := rel .da
    simp only [map_mul, hq, one_smul] at rba rca rdb rdc rcb
    simp only [map_mul, map_add, map_one, hq, hqi, one_smul] at rad rda
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_sub, map_one, FreeAlgebra.lift_ι_apply, hq, hqi, one_pow, one_smul,
        sub_self, zero_smul, add_zero]
    · exact rba
    · exact rca
    · exact rda.trans rad.symm
    · exact rcb.symm
    · exact rdb
    · exact rdc.symm
    · rw [rad, rcb]; abel⟩

theorem ofBraidedOfEqOne_gen (hq : (q : k) = 1) (i j : Fin 2) :
    ofBraidedOfEqOne hq (BraidedQuantumSLTwo.gen i j) = gen i j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

def braidedEquivOfEqOne (hq : (q : k) = 1) : QuantumSLTwo k q ≃ₐ[k] BraidedQuantumSLTwo k q :=
  AlgEquiv.ofAlgHom (toBraidedOfEqOne hq) (ofBraidedOfEqOne hq)
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun ij => by
      simp only [Function.comp_apply]
      exact (congrArg _ (ofBraidedOfEqOne_gen hq ij.1 ij.2)).trans
        (toBraidedOfEqOne_gen hq ij.1 ij.2))))
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun ij => by
      simp only [Function.comp_apply]
      exact (congrArg _ (toBraidedOfEqOne_gen hq ij.1 ij.2)).trans
        (ofBraidedOfEqOne_gen hq ij.1 ij.2))))

def transmutationOne : BraidedQuantumSLTwo.Transmutation (k := ℚ) 1 coRMatrixOne where
  ψ := (braidedEquivOfEqOne (q := (1 : ℚˣ) ^ 2) (by rw [one_pow, Units.val_one])).toLinearEquiv
  map_one := map_one (braidedEquivOfEqOne _)
  map_gen i j := toBraidedOfEqOne_gen _ i j
  map_mul x y := by
    rw [show coRMatrixOne.r = counitForm from rfl, transmutedMul_counitForm]
    exact map_mul (braidedEquivOfEqOne _) x y

theorem transmutation_one_unique :
    ∀ T : BraidedQuantumSLTwo.Transmutation (k := ℚ) 1 coRMatrixOne,
      T.ψ = transmutationOne.ψ := by
  intro T
  have hT (x y : QuantumSLTwo ℚ ((1 : ℚˣ) ^ 2)) : T.ψ (x * y) = T.ψ x * T.ψ y := by
    rw [← T.map_mul, show coRMatrixOne.r = counitForm from rfl, transmutedMul_counitForm]
  let f : QuantumSLTwo ℚ ((1 : ℚˣ) ^ 2) →ₐ[ℚ] BraidedQuantumSLTwo ℚ ((1 : ℚˣ) ^ 2) :=
    AlgHom.ofLinearMap T.ψ.toLinearMap T.map_one hT
  have hf : f = toBraidedOfEqOne (by rw [one_pow, Units.val_one]) :=
    RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun ij =>
      (T.map_gen ij.1 ij.2).trans (toBraidedOfEqOne_gen _ ij.1 ij.2).symm))
  exact LinearEquiv.ext fun x => congrArg (fun g : QuantumSLTwo ℚ ((1 : ℚˣ) ^ 2) →ₐ[ℚ]
    BraidedQuantumSLTwo ℚ ((1 : ℚˣ) ^ 2) => g x) hf

end TransmutationOne

end QuantumSLTwoSanity

noncomputable section

open TensorProduct Coalgebra QuantumSLTwo
open scoped Coalgebra

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

def lMat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) k := Matrix.of fun l m => rMatrix A (j, m) (l, i)

def lAlgHom : QuantumSLTwo k (A ^ 2) →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => lMat A ij.1 ij.2, by
    have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
    rintro _ _ ⟨⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [lMat, rMatrix, Matrix.mul_apply, Units.val_pow_eq_pow_val,
        ← inv_pow] <;> ring_nf <;>
      linear_combination ((A : k) * ((A⁻¹ : kˣ) : k) ^ 3 - (A : k) ^ 2) * hA⟩

theorem lAlgHom_gen (i j : Fin 2) : lAlgHom A (gen i j) = lMat A i j := by
  simp [lAlgHom]

def lTwo : QuantumSLTwo k (A ^ 2) →ₐ[k] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  (Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) k).toAlgHom.comp
    ((Algebra.TensorProduct.map (lAlgHom A) (lAlgHom A)).comp comulAlgHom)

theorem lTwo_gen (i j : Fin 2) :
    lTwo A (gen i j) = Matrix.kronecker (lMat A i 0) (lMat A 0 j) +
      Matrix.kronecker (lMat A i 1) (lMat A 1 j) := by
  simp [lTwo, comulAlgHom, lAlgHom_gen]

def xMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  Matrix.of fun p s => rMatrix A p.swap s.swap

def vVec : Fin 2 × Fin 2 → k :=
  fun p => if p = (1, 0) then 1 else if p = (0, 1) then -((A⁻¹ : kˣ) : k) ^ 2 else 0

theorem xMat_comm_gen (i j : Fin 2) : xMat A * lTwo A (gen i j) = lTwo A (gen i j) * xMat A := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  rw [lTwo_gen]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [xMat, lMat, rMatrix, Matrix.mul_apply, Fintype.sum_prod_type] <;>
    ring_nf <;>
    first
    | linear_combination ((A : k) * ((A⁻¹ : kˣ) : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 5) * hA
    | linear_combination (((A⁻¹ : kˣ) : k) ^ 5 - (A : k) * ((A⁻¹ : kˣ) : k) ^ 2) * hA

theorem lTwo_mulVec_gen (i j : Fin 2) :
    Matrix.mulVec (lTwo A (gen i j)) (vVec A) =
      counitAlgHom (gen i j : QuantumSLTwo k (A ^ 2)) • vVec A := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  rw [lTwo_gen]
  ext ⟨a, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [vVec, counitAlgHom, lMat, rMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply] <;>
    ring_nf <;>
    linear_combination (((A⁻¹ : kˣ) : k) ^ 4 - (A : k) * ((A⁻¹ : kˣ) : k)) * hA

theorem xMat_comm (x : QuantumSLTwo k (A ^ 2)) : xMat A * lTwo A x = lTwo A x * xMat A := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | grade1 ij => exact xMat_comm_gen A ij.1 ij.2
  | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]

theorem lTwo_mulVec (x : QuantumSLTwo k (A ^ 2)) :
    Matrix.mulVec (lTwo A x) (vVec A) = counitAlgHom x • vVec A := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  | grade1 ij => exact lTwo_mulVec_gen A ij.1 ij.2
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul,
      map_mul, mul_comm]
  | add a b ha hb => rw [map_add, map_add, Matrix.add_mulVec, ha, hb, map_add, add_smul]

def coef (i j : Fin 2) : QuantumSLTwo k (A ^ 2) →ₗ[k] k :=
  Matrix.entryLinearMap k k i j ∘ₗ (lAlgHom A).toLinearMap

theorem coef_mul_coef (i j l m : Fin 2) (x : QuantumSLTwo k (A ^ 2)) :
    (WithConv.toConv (coef A i j) * WithConv.toConv (coef A l m)) x =
      lTwo A x (i, l) (j, m) := by
  rw [LinearMap.convMul_apply]
  change LinearMap.mul' k k (map (coef A i j) (coef A l m) (comulAlgHom x)) = _
  simp only [lTwo, AlgHom.comp_apply]
  generalize comulAlgHom x = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp [coef]
  | add y z hy hz => simp only [map_add, hy, hz, Matrix.add_apply]

theorem mul'_map_coef (i j l m : Fin 2) (x : QuantumSLTwo k (A ^ 2)) :
    LinearMap.mul' k k (map (coef A i j) (coef A l m) (comul x)) = lTwo A x (i, l) (j, m) :=
  coef_mul_coef A i j l m x

theorem lTwo_rels (x : QuantumSLTwo k (A ^ 2)) :
    lTwo A x (0, 0) (0, 1) = (A : k) ^ 2 * lTwo A x (0, 0) (1, 0) ∧
    lTwo A x (0, 1) (0, 0) = (A : k) ^ 2 * lTwo A x (1, 0) (0, 0) ∧
    lTwo A x (0, 1) (1, 1) = (A : k) ^ 2 * lTwo A x (1, 0) (1, 1) ∧
    lTwo A x (1, 1) (0, 1) = (A : k) ^ 2 * lTwo A x (1, 1) (1, 0) ∧
    lTwo A x (0, 1) (1, 0) = lTwo A x (1, 0) (0, 1) ∧
    lTwo A x (1, 0) (1, 0) = counitAlgHom x + ((A⁻¹ : kˣ) : k) ^ 2 * lTwo A x (1, 0) (0, 1) ∧
    lTwo A x (0, 1) (0, 1) = counitAlgHom x + (A : k) ^ 2 * lTwo A x (1, 0) (0, 1) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have hX := xMat_comm A x
  have hv := lTwo_mulVec A x
  have c1 := congrFun (congrFun hX (0, 0)) (1, 0)
  have c2 := congrFun (congrFun hX (1, 0)) (0, 0)
  have c3 := congrFun (congrFun hX (1, 0)) (1, 1)
  have c4 := congrFun (congrFun hX (1, 1)) (1, 0)
  have c5 := congrFun (congrFun hX (1, 0)) (1, 0)
  have v1 := congrFun hv (1, 0)
  have v2 := congrFun hv (0, 1)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, xMat, rMatrix, Matrix.mulVec, dotProduct,
    vVec] at c1 c2 c3 c4 c5 v1 v2
  set M := lTwo A x
  set u : k := (A : k)
  set v : k := ((A⁻¹ : kˣ) : k)
  have r5 : M (0, 1) (1, 0) = M (1, 0) (0, 1) := by
    linear_combination u * c5 - (M (0, 1) (1, 0) - M (1, 0) (0, 1)) * hA
  refine ⟨?_, ?_, ?_, ?_, r5, ?_, ?_⟩
  · linear_combination (-u) * c1 - M (0, 0) (0, 1) * hA
  · linear_combination u * c2 - M (0, 1) (0, 0) * hA
  · linear_combination u * c3 - M (0, 1) (1, 1) * hA
  · linear_combination (-u) * c4 - M (1, 1) (0, 1) * hA
  · linear_combination v1
  · linear_combination (-u ^ 2) * v2 + u ^ 2 * r5 -
      (u * v + 1) * (M (0, 1) (0, 1) - counitAlgHom x) * hA

def phi : QuantumSLTwo k (A ^ 2) →ₐ[k] (WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] k))ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij =>
      MulOpposite.op (WithConv.toConv (coef A ij.1 ij.2)), by
    rintro _ _ ⟨⟩ <;> apply MulOpposite.unop_injective <;>
      simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply,
        MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul, MulOpposite.unop_add,
        MulOpposite.unop_one] <;>
      apply WithConv.ext <;> ext x <;> simp only [LinearMap.convMul_apply, mul'_map_coef,
        WithConv.ofConv_smul, WithConv.ofConv_add, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.convOne_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] <;>
      first
      | exact (lTwo_rels A x).1 | exact (lTwo_rels A x).2.1 | exact (lTwo_rels A x).2.2.1
      | exact (lTwo_rels A x).2.2.2.1 | exact (lTwo_rels A x).2.2.2.2.1
      | exact (lTwo_rels A x).2.2.2.2.2.1 | exact (lTwo_rels A x).2.2.2.2.2.2⟩

theorem phi_gen (i j : Fin 2) :
    phi A (gen i j) = MulOpposite.op (WithConv.toConv (coef A i j)) := by
  simp [phi]

def rForm : QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2) →ₗ[k] k :=
  ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
    (phi A).toLinearMap).flip

theorem rForm_apply (x y : QuantumSLTwo k (A ^ 2)) :
    rForm A x y = (MulOpposite.unop (phi A y)).ofConv x := rfl

theorem rForm_gen (i j l m : Fin 2) : rForm A (gen i j) (gen l m) = rMatrix A (j, m) (l, i) := by
  simp [rForm_apply, phi_gen, coef, lAlgHom_gen, lMat]

theorem rForm_apply_mul_right (h g l : QuantumSLTwo k (A ^ 2)) :
    rForm A h (l * g) =
      LinearMap.mul' k k (map ((rForm A).flip g) ((rForm A).flip l) (comul h)) := by
  rw [rForm_apply, map_mul, MulOpposite.unop_mul, LinearMap.convMul_apply]
  rfl

theorem rForm_apply_one (x : QuantumSLTwo k (A ^ 2)) :
    rForm A x 1 = counit (R := k) x := by
  simp [rForm_apply]

theorem comul_mul' (x y : QuantumSLTwo k (A ^ 2)) :
    comul (R := k) (x * y) = comul (R := k) x * comul (R := k) y :=
  map_mul comulAlgHom x y

theorem rForm_apply_mul_left (g h l : QuantumSLTwo k (A ^ 2)) :
    rForm A (g * h) l = LinearMap.mul' k k (map (rForm A g) (rForm A h) (comul l)) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ l
  induction y using FreeAlgebra.induction generalizing g h with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp [rForm_apply_one, Bialgebra.counit_mul, Algebra.TensorProduct.one_def]
  | grade1 ij =>
    obtain ⟨i, j⟩ := ij
    have hc : comul (R := k) (gen i j : QuantumSLTwo k (A ^ 2)) =
        gen i 0 ⊗ₜ gen 0 j + gen i 1 ⊗ₜ gen 1 j := by
      change comulAlgHom _ = _
      simp [comulAlgHom]
    simp only [rForm_apply, phi_gen] at *
    rw [hc]
    simp [coef, Matrix.mul_apply, rForm_apply, phi_gen]
  | mul a b ha hb =>
    rw [map_mul (RingQuot.mkAlgHom k (Rel k (A ^ 2))) a b, rForm_apply_mul_right, comul_mul',
      comul_mul']
    set X := RingQuot.mkAlgHom k (Rel k (A ^ 2)) a
    set Y := RingQuot.mkAlgHom k (Rel k (A ^ 2)) b
    rw [← (ℛ k g).eq, ← (ℛ k h).eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply, hb, ha]
    rw [← (ℛ k X).eq, ← (ℛ k Y).eq]
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      TensorProduct.map_tmul, LinearMap.mul'_apply, rForm_apply_mul_right]
    rw [← (ℛ k g).eq, ← (ℛ k h).eq]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply,
      LinearMap.flip_apply]
    simp only [Finset.sum_comm (s := (ℛ k X).index) (t := (ℛ k Y).index)]
    simp only [Finset.sum_comm (s := (ℛ k g).index) (t := (ℛ k Y).index)]
    simp only [Finset.sum_comm (s := (ℛ k h).index) (t := (ℛ k Y).index)]
    simp only [Finset.sum_comm (s := (ℛ k g).index) (t := (ℛ k X).index)]
    simp only [Finset.sum_comm (s := (ℛ k h).index) (t := (ℛ k X).index)]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | add a b ha hb =>
    simp only [map_add, ha, hb]

def rho (y : QuantumSLTwo k (A ^ 2)) :
    WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2)) :=
  WithConv.toConv (Algebra.linearMap k _ ∘ₗ (rForm A).flip y)

def cst (z : QuantumSLTwo k (A ^ 2)) :
    WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2)) :=
  WithConv.toConv (LinearMap.smulRight counit z)

theorem algebraMap_mul'_map (f g : QuantumSLTwo k (A ^ 2) →ₗ[k] k)
    (w : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2)) :
    algebraMap k (QuantumSLTwo k (A ^ 2)) (LinearMap.mul' k k (map f g w)) =
      LinearMap.mul' k (QuantumSLTwo k (A ^ 2))
        (map (Algebra.linearMap k (QuantumSLTwo k (A ^ 2)) ∘ₗ f)
        (Algebra.linearMap k (QuantumSLTwo k (A ^ 2)) ∘ₗ g) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem convMul_cst (f : WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2)))
    (z h : QuantumSLTwo k (A ^ 2)) : (f * cst A z).ofConv h = f.ofConv h * z := by
  rw [LinearMap.convMul_apply]
  have : map f.ofConv (cst A z).ofConv (comul h) =
      map f.ofConv (LinearMap.toSpanSingleton k _ z) (counit.lTensor _ (comul h)) := by
    rw [LinearMap.map_lTensor]; congr 2
  rw [this, Coalgebra.lTensor_counit_comul]
  simp

theorem cst_convMul (f : WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2)))
    (z h : QuantumSLTwo k (A ^ 2)) : (cst A z * f).ofConv h = z * f.ofConv h := by
  rw [LinearMap.convMul_apply]
  have : map (cst A z).ofConv f.ofConv (comul h) =
      map (LinearMap.toSpanSingleton k _ z) f.ofConv (counit.rTensor _ (comul h)) := by
    rw [LinearMap.map_rTensor]; congr 2
  rw [this, Coalgebra.rTensor_counit_comul]
  simp

theorem rho_mul (y z : QuantumSLTwo k (A ^ 2)) : rho A (y * z) = rho A z * rho A y := by
  ext h
  rw [LinearMap.convMul_apply]
  simp only [rho, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
    rForm_apply_mul_right]
  exact algebraMap_mul'_map A _ _ _

theorem cst_mul (y z : QuantumSLTwo k (A ^ 2)) : cst A (y * z) = cst A y * cst A z := by
  ext h
  rw [convMul_cst]
  simp [cst, smul_mul_assoc]

theorem rho_cst (y z : QuantumSLTwo k (A ^ 2)) : rho A y * cst A z = cst A z * rho A y := by
  ext h
  rw [convMul_cst, cst_convMul]
  simp [rho, Algebra.commutes]

theorem rho_one : rho A (1 : QuantumSLTwo k (A ^ 2)) = 1 := by
  ext h
  simp [rho, rForm_apply_one]

theorem cst_one : cst A (1 : QuantumSLTwo k (A ^ 2)) = 1 := by
  ext h
  simp [cst, Algebra.algebraMap_eq_smul_one]

theorem rho_add (y z : QuantumSLTwo k (A ^ 2)) : rho A (y + z) = rho A y + rho A z := by
  ext h; simp [rho]

theorem rho_smul (c : k) (y : QuantumSLTwo k (A ^ 2)) : rho A (c • y) = c • rho A y := by
  ext h; simp [rho]; rw [Algebra.smul_def]

theorem cst_add (y z : QuantumSLTwo k (A ^ 2)) : cst A (y + z) = cst A y + cst A z := by
  ext h; simp [cst]

theorem cst_smul (c : k) (y : QuantumSLTwo k (A ^ 2)) : cst A (c • y) = c • cst A y := by
  ext h; simp [cst, smul_comm c]

def eL : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2) →ₗ[k]
    WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2)) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun y z => rho A y * WithConv.toConv LinearMap.id * cst A z)
    (by intros; simp [rho_add, add_mul]) (by intros; simp [rho_smul, smul_mul_assoc])
    (by intros; simp [cst_add, mul_add]) (by intros; simp [cst_smul, mul_smul_comm]))

def eR : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2) →ₗ[k]
    WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2)) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun y z => cst A y * WithConv.toConv LinearMap.id * rho A z)
    (by intros; simp [cst_add, add_mul]) (by intros; simp [cst_smul, smul_mul_assoc])
    (by intros; simp [rho_add, mul_add]) (by intros; simp [rho_smul, mul_smul_comm]))

theorem comm_left_eq (h g : QuantumSLTwo k (A ^ 2)) :
    TensorProduct.lid k _ (map (lift (rForm A)) (LinearMap.mul' k (QuantumSLTwo k (A ^ 2)))
      (tensorTensorTensorComm k _ _ _ _ (comul (R := k) h ⊗ₜ comul (R := k) g))) =
      (eL A (comul g)).ofConv h := by
  generalize comul (R := k) g = v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    simp only [eL, lift.tmul, LinearMap.mk₂_apply]
    rw [convMul_cst, LinearMap.convMul_apply]
    generalize comul (R := k) h = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x x' => simp [rho, Algebra.smul_def, mul_assoc]
    | add u u' hu hu' => simp only [tmul_add, add_tmul, map_add, hu, hu', add_mul]
  | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv', WithConv.ofConv_add,
      LinearMap.add_apply]

theorem comm_right_eq (h g : QuantumSLTwo k (A ^ 2)) :
    TensorProduct.rid k _ (map (LinearMap.mul' k (QuantumSLTwo k (A ^ 2)) ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap) (lift (rForm A))
      (tensorTensorTensorComm k _ _ _ _ (comul (R := k) h ⊗ₜ comul (R := k) g))) =
      (eR A (comul g)).ofConv h := by
  generalize comul (R := k) g = v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    simp only [eR, lift.tmul, LinearMap.mk₂_apply, mul_assoc]
    rw [cst_convMul, LinearMap.convMul_apply]
    generalize comul (R := k) h = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x x' => simp [rho, Algebra.smul_def, mul_assoc, Algebra.commutes]
    | add u u' hu hu' => simp only [tmul_add, add_tmul, map_add, hu, hu', mul_add]
  | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv', WithConv.ofConv_add,
      LinearMap.add_apply]

theorem mul_swap_aux {R : Type*} [Ring R] (a b c d x : R) (hab : a * b = b * a)
    (hcd : c * d = d * c) : a * (b * x * c) * d = b * (a * x * d) * c :=
  calc a * (b * x * c) * d = (a * b) * x * (c * d) := by simp only [mul_assoc]
    _ = (b * a) * x * (d * c) := by rw [hab, hcd]
    _ = b * (a * x * d) * c := by simp only [mul_assoc]

theorem eL_comul_mul (g g' : QuantumSLTwo k (A ^ 2))
    (hg : eL A (comul g) = eR A (comul g)) (hg' : eL A (comul g') = eR A (comul g')) :
    eL A (comul (g * g')) = eR A (comul (g * g')) := by
  have e1 : eL A (comul g) = ∑ i ∈ (ℛ k g).index,
      rho A ((ℛ k g).left i) * WithConv.toConv LinearMap.id * cst A ((ℛ k g).right i) := by
    rw [← (ℛ k g).eq]; simp [map_sum, eL]
  have e2 : eR A (comul g) = ∑ i ∈ (ℛ k g).index,
      cst A ((ℛ k g).left i) * WithConv.toConv LinearMap.id * rho A ((ℛ k g).right i) := by
    rw [← (ℛ k g).eq]; simp [map_sum, eR]
  have e3 : eL A (comul g') = ∑ j ∈ (ℛ k g').index,
      rho A ((ℛ k g').left j) * WithConv.toConv LinearMap.id * cst A ((ℛ k g').right j) := by
    rw [← (ℛ k g').eq]; simp [map_sum, eL]
  have e4 : eR A (comul g') = ∑ j ∈ (ℛ k g').index,
      cst A ((ℛ k g').left j) * WithConv.toConv LinearMap.id * rho A ((ℛ k g').right j) := by
    rw [← (ℛ k g').eq]; simp [map_sum, eR]
  rw [comul_mul', ← (ℛ k g).eq, ← (ℛ k g').eq, Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, eL, eR, lift.tmul,
    LinearMap.mk₂_apply, rho_mul, cst_mul]
  calc _ = ∑ j ∈ (ℛ k g').index,
        rho A ((ℛ k g').left j) * eL A (comul g) * cst A ((ℛ k g').right j) := by
          rw [e1, Finset.sum_comm]
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ∑ j ∈ (ℛ k g').index,
        rho A ((ℛ k g').left j) * eR A (comul g) * cst A ((ℛ k g').right j) := by rw [hg]
    _ = ∑ i ∈ (ℛ k g).index,
        cst A ((ℛ k g).left i) * eL A (comul g') * rho A ((ℛ k g).right i) := by
          rw [e2, e3]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          exact mul_swap_aux (R := WithConv (QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2)))
            _ _ _ _ _ (rho_cst A _ _) (rho_cst A _ _)
    _ = ∑ i ∈ (ℛ k g).index,
        cst A ((ℛ k g).left i) * eR A (comul g') * rho A ((ℛ k g).right i) := by rw [hg']
    _ = _ := by
          rw [e4]
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem rForm_one_apply (y : QuantumSLTwo k (A ^ 2)) : rForm A 1 y = counit (R := k) y := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp [rForm_apply_one]
  | grade1 ij =>
    obtain ⟨i, j⟩ := ij
    change rForm A 1 (gen i j) = counitAlgHom (gen i j : QuantumSLTwo k (A ^ 2))
    simp [rForm_apply, phi_gen, coef, counitAlgHom, Matrix.one_apply]
  | mul a b ha hb =>
    rw [map_mul, rForm_apply_mul_right, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    simp [ha, hb, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem inv_left_aux (u : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2))
    (g : QuantumSLTwo k (A ^ 2)) :
    LinearMap.mul' k k (map (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id)
      (lift (rForm A)) (tensorTensorTensorComm k _ _ _ _ (u ⊗ₜ comul (R := k) g))) =
      rForm A (LinearMap.mul' k _ ((HopfAlgebra.antipode k).rTensor _ u)) g := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, rForm_apply_mul_left]
    generalize comul (R := k) g = v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp
    | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
  | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu', LinearMap.add_apply]

theorem inv_right_aux (u : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2))
    (g : QuantumSLTwo k (A ^ 2)) :
    LinearMap.mul' k k (map (lift (rForm A))
      (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id)
      (tensorTensorTensorComm k _ _ _ _ (u ⊗ₜ comul (R := k) g))) =
      rForm A (LinearMap.mul' k _ ((HopfAlgebra.antipode k).lTensor _ u)) g := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, rForm_apply_mul_left]
    generalize comul (R := k) g = v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp
    | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
  | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu', LinearMap.add_apply]

theorem rForm_isUnit : IsUnit (WithConv.toConv (lift (rForm A))) := by
  refine ⟨⟨_, WithConv.toConv (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id),
    ?_, ?_⟩, rfl⟩
  · apply WithConv.ext
    apply TensorProduct.ext'
    intro h g
    rw [LinearMap.convMul_apply, TensorProduct.comul_tmul]
    refine (inv_right_aux A _ g).trans ?_
    simp [Algebra.algebraMap_eq_smul_one, rForm_one_apply, mul_comm]
  · apply WithConv.ext
    apply TensorProduct.ext'
    intro h g
    rw [LinearMap.convMul_apply, TensorProduct.comul_tmul]
    refine (inv_left_aux A _ g).trans ?_
    simp [Algebra.algebraMap_eq_smul_one, rForm_one_apply, mul_comm]

theorem comul_gen (i j : Fin 2) : comul (R := k) (gen i j : QuantumSLTwo k (A ^ 2)) =
    gen i 0 ⊗ₜ gen 0 j + gen i 1 ⊗ₜ gen 1 j := by
  change comulAlgHom _ = _
  simp [comulAlgHom]

def mOne (h : QuantumSLTwo k (A ^ 2)) : Matrix (Fin 2) (Fin 2) (QuantumSLTwo k (A ^ 2)) :=
  Matrix.of fun l p => (rho A (gen l p) * WithConv.toConv LinearMap.id).ofConv h

def mTwo (h : QuantumSLTwo k (A ^ 2)) : Matrix (Fin 2) (Fin 2) (QuantumSLTwo k (A ^ 2)) :=
  Matrix.of fun p m => (WithConv.toConv LinearMap.id * rho A (gen p m)).ofConv h

theorem mOne_mul (h h' : QuantumSLTwo k (A ^ 2)) : mOne A (h * h') = mOne A h * mOne A h' := by
  ext l p
  simp only [mOne, Matrix.mul_apply, Matrix.of_apply, LinearMap.convMul_apply]
  rw [comul_mul', ← (ℛ k h).eq, ← (ℛ k h').eq, Finset.sum_mul_sum]
  simp [map_sum, rho, rForm_apply_mul_left, comul_gen, Finset.mul_sum, Finset.sum_mul,
    Fin.sum_univ_two, Finset.sum_add_distrib, ← Algebra.smul_def, smul_mul_smul_comm, add_smul,
    mul_comm]
  simp only [Finset.smul_sum, add_mul, Finset.sum_add_distrib, smul_mul_assoc, ← Algebra.smul_def,
    smul_smul]
  congr 1 <;> rw [Finset.sum_comm] <;>
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_ <;> rw [mul_comm]

theorem mTwo_mul (h h' : QuantumSLTwo k (A ^ 2)) : mTwo A (h * h') = mTwo A h * mTwo A h' := by
  ext l p
  simp only [mTwo, Matrix.mul_apply, Matrix.of_apply, LinearMap.convMul_apply]
  rw [comul_mul', ← (ℛ k h).eq, ← (ℛ k h').eq, Finset.sum_mul_sum]
  simp [map_sum, rho, rForm_apply_mul_left, comul_gen, Finset.mul_sum, Finset.sum_mul,
    Fin.sum_univ_two, Finset.sum_add_distrib, ← Algebra.smul_def, smul_mul_smul_comm, add_smul,
    mul_comm]
  have hc (c : k) (x : QuantumSLTwo k (A ^ 2)) : x * algebraMap k _ c = c • x := by
    rw [← Algebra.commutes, Algebra.smul_def]
  simp only [mul_assoc, hc, ← Algebra.smul_def, mul_smul_comm, mul_add, Finset.sum_add_distrib,
    smul_smul]
  congr 1 <;> rw [Finset.sum_comm] <;>
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_ <;>
    rw [smul_mul_assoc, smul_smul, mul_comm (rForm A _ _)]

theorem counit_gen (i j : Fin 2) :
    counit (R := k) (gen i j : QuantumSLTwo k (A ^ 2)) = if i = j then 1 else 0 := by
  change counitAlgHom _ = _
  simp [counitAlgHom]

theorem mOne_one : mOne A (1 : QuantumSLTwo k (A ^ 2)) = 1 := by
  ext l p
  simp [mOne, LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, rho,
    rForm_one_apply, Matrix.one_apply, counit_gen]

theorem mTwo_one : mTwo A (1 : QuantumSLTwo k (A ^ 2)) = 1 := by
  ext l p
  simp [mTwo, LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, rho,
    rForm_one_apply, Matrix.one_apply, counit_gen]

theorem rel_ba : (gen 0 1 : QuantumSLTwo k (A ^ 2)) * gen 0 0 =
    ((A ^ 2 : kˣ) : k) • (gen 0 0 * gen 0 1) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ba (k := k) (q := A ^ 2))

theorem rel_ca : (gen 1 0 : QuantumSLTwo k (A ^ 2)) * gen 0 0 =
    ((A ^ 2 : kˣ) : k) • (gen 0 0 * gen 1 0) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ca (k := k) (q := A ^ 2))

theorem rel_db : (gen 1 1 : QuantumSLTwo k (A ^ 2)) * gen 0 1 =
    ((A ^ 2 : kˣ) : k) • (gen 0 1 * gen 1 1) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.db (k := k) (q := A ^ 2))

theorem rel_dc : (gen 1 1 : QuantumSLTwo k (A ^ 2)) * gen 1 0 =
    ((A ^ 2 : kˣ) : k) • (gen 1 0 * gen 1 1) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.dc (k := k) (q := A ^ 2))

theorem rel_cb : (gen 1 0 : QuantumSLTwo k (A ^ 2)) * gen 0 1 = gen 0 1 * gen 1 0 := by
  simpa only [map_mul] using RingQuot.mkAlgHom_rel k (Rel.cb (k := k) (q := A ^ 2))

theorem rel_ad : (gen 0 0 : QuantumSLTwo k (A ^ 2)) * gen 1 1 =
    1 + (((A ^ 2)⁻¹ : kˣ) : k) • (gen 0 1 * gen 1 0) := by
  simpa only [map_mul, map_smul, map_add, map_one] using
    RingQuot.mkAlgHom_rel k (Rel.ad (k := k) (q := A ^ 2))

theorem rel_da : (gen 1 1 : QuantumSLTwo k (A ^ 2)) * gen 0 0 =
    1 + ((A ^ 2 : kˣ) : k) • (gen 0 1 * gen 1 0) := by
  simpa only [map_mul, map_smul, map_add, map_one] using
    RingQuot.mkAlgHom_rel k (Rel.da (k := k) (q := A ^ 2))

def tMat : Matrix (Fin 2) (Fin 2) (QuantumSLTwo k (A ^ 2)) := Matrix.of fun i j => gen i j

theorem mOne_gen (i j l p : Fin 2) : mOne A (gen i j) l p =
    rMatrix A (0, p) (l, i) • gen 0 j + rMatrix A (1, p) (l, i) • gen 1 j := by
  simp [mOne, LinearMap.convMul_apply, comul_gen, rho, rForm_gen, Algebra.smul_def]

theorem mTwo_gen (i j p m : Fin 2) : mTwo A (gen i j) p m =
    rMatrix A (j, m) (p, 0) • gen i 0 + rMatrix A (j, m) (p, 1) • gen i 1 := by
  simp [mTwo, LinearMap.convMul_apply, comul_gen, rho, rForm_gen, Algebra.smul_def,
    Algebra.commutes]

theorem rtt_gen (i j : Fin 2) :
    mOne A (gen i j) * tMat A = tMat A * mTwo A (gen i j) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  ext l m
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mOne_gen, mTwo_gen, tMat, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
      rel_cb, rel_ad, rel_da, smul_add, smul_smul] <;>
    match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;>
    first
    | linear_combination (A : k) * hA
    | linear_combination (-(A : k)) * hA
    | linear_combination ((A⁻¹ : kˣ) : k) * (1 + (A : k) * ((A⁻¹ : kˣ) : k)) * hA
    | linear_combination (-((A⁻¹ : kˣ) : k)) * (1 + (A : k) * ((A⁻¹ : kˣ) : k)) * hA

theorem mOne_add (h h' : QuantumSLTwo k (A ^ 2)) : mOne A (h + h') = mOne A h + mOne A h' := by
  ext; simp [mOne]

theorem mTwo_add (h h' : QuantumSLTwo k (A ^ 2)) : mTwo A (h + h') = mTwo A h + mTwo A h' := by
  ext; simp [mTwo]

theorem mOne_algebraMap (c : k) :
    mOne A (algebraMap k (QuantumSLTwo k (A ^ 2)) c) = c • 1 := by
  rw [Algebra.algebraMap_eq_smul_one, ← mOne_one A]
  ext; simp [mOne]

theorem mTwo_algebraMap (c : k) :
    mTwo A (algebraMap k (QuantumSLTwo k (A ^ 2)) c) = c • 1 := by
  rw [Algebra.algebraMap_eq_smul_one, ← mTwo_one A]
  ext; simp [mTwo]

theorem rtt (h : QuantumSLTwo k (A ^ 2)) : mOne A h * tMat A = tMat A * mTwo A h := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ h
  induction y using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, mOne_algebraMap, mTwo_algebraMap]; simp
  | grade1 ij => exact rtt_gen A ij.1 ij.2
  | mul a b ha hb => rw [map_mul, mOne_mul, mTwo_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, mOne_add, mTwo_add, add_mul, mul_add, ha, hb]

theorem eL_comul_gen (l m : Fin 2) :
    eL A (comul (R := k) (gen l m : QuantumSLTwo k (A ^ 2))) =
      eR A (comul (R := k) (gen l m : QuantumSLTwo k (A ^ 2))) := by
  ext h
  have := congrFun (congrFun (rtt A h) l) m
  simp only [Matrix.mul_apply, Fin.sum_univ_two, tMat, Matrix.of_apply, mOne, mTwo] at this
  simp only [comul_gen, map_add, eL, eR, lift.tmul, LinearMap.mk₂_apply, WithConv.ofConv_add,
    LinearMap.add_apply, convMul_cst]
  simp only [mul_assoc, cst_convMul]
  exact this

theorem eL_comul (g : QuantumSLTwo k (A ^ 2)) : eL A (comul (R := k) g) = eR A (comul g) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ g
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    simp [eL, eR, rho_one, cst_one]
  | grade1 ij => exact eL_comul_gen A ij.1 ij.2
  | mul a b ha hb => rw [map_mul]; exact eL_comul_mul A _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

theorem rForm_isCoquasitriangular : HopfAlgebra.IsCoquasitriangular (rForm A) where
  isUnit := rForm_isUnit A
  apply_mul_right := rForm_apply_mul_right A
  apply_mul_left := rForm_apply_mul_left A
  comm h g := by rw [comm_left_eq, comm_right_eq, eL_comul]

def coRMatrix : CoRMatrix A where
  r := rForm A
  isCoquasitriangular := rForm_isCoquasitriangular A
  apply_gen := rForm_gen A

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

def emb {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] (f : WithConv (C →ₗ[k] k)) :
    WithConv (C →ₗ[k] H) := toConv (Algebra.linearMap k H ∘ₗ f.ofConv)

theorem emb_mul {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (f g : WithConv (C →ₗ[k] k)) : (emb (f * g) : WithConv (C →ₗ[k] H)) = emb f * emb g :=
  congrArg toConv (LinearMap.algHom_comp_convMul_distrib (Algebra.ofId k H) f g)

theorem mul'_map_emb_left {X : Type*} [AddCommGroup X] [Module k X]
    (f : H ⊗[k] H →ₗ[k] k) (g : X →ₗ[k] H) (w : (H ⊗[k] H) ⊗[k] X) :
    LinearMap.mul' k H (map (emb (toConv f)).ofConv g w) = TensorProduct.lid k H (map f g w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [emb, Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem mul'_map_emb_right {X : Type*} [AddCommGroup X] [Module k X]
    (f : H ⊗[k] H →ₗ[k] k) (g : X →ₗ[k] H) (w : X ⊗[k] (H ⊗[k] H)) :
    LinearMap.mul' k H (map g (emb (toConv f)).ofConv w) = TensorProduct.rid k H (map g f w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [emb, Algebra.smul_def, Algebra.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {r : H →ₗ[k] H →ₗ[k] k}

theorem comm_conv (hr : HopfAlgebra.IsCoquasitriangular r) :
    (emb (toConv (lift r)) : WithConv (H ⊗[k] H →ₗ[k] H)) * toConv (LinearMap.mul' k H) =
      toConv (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap) *
        emb (toConv (lift r)) := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro h g
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, TensorProduct.comul_tmul,
    mul'_map_emb_left, mul'_map_emb_right]
  exact hr.comm h g

theorem conv_comp_comm {B : Type*} [Ring B] [Algebra k B] (F G : H ⊗[k] H →ₗ[k] B) :
    toConv (F ∘ₗ (TensorProduct.comm k H H).toLinearMap) *
      toConv (G ∘ₗ (TensorProduct.comm k H H).toLinearMap) =
      toConv ((toConv F * toConv G).ofConv ∘ₗ (TensorProduct.comm k H H).toLinearMap) := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro h g
  simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  rw [← (ℛ k h).eq, ← (ℛ k g).eq]
  simp only [sum_tmul, tmul_sum, map_sum]
  rw [Finset.sum_comm]
  rfl

theorem comm_comp_comm :
    (TensorProduct.comm k H H).toLinearMap ∘ₗ (TensorProduct.comm k H H).toLinearMap =
      LinearMap.id :=
  TensorProduct.ext' fun _ _ => rfl

theorem comm21_conv (hr : HopfAlgebra.IsCoquasitriangular r) :
    (emb (toConv (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap)) :
        WithConv (H ⊗[k] H →ₗ[k] H)) *
      toConv (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap) =
      toConv (LinearMap.mul' k H) *
        emb (toConv (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap)) := by
  have h := congrArg (fun F : WithConv (H ⊗[k] H →ₗ[k] H) =>
    toConv (F.ofConv ∘ₗ (TensorProduct.comm k H H).toLinearMap)) (comm_conv hr)
  rw [← conv_comp_comm, ← conv_comp_comm] at h
  simpa [emb, LinearMap.comp_assoc, comm_comp_comm] using h

def qForm (r : H →ₗ[k] H →ₗ[k] k) : WithConv (H ⊗[k] H →ₗ[k] k) :=
  toConv (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap) * toConv (lift r)

theorem qForm_comm (hr : HopfAlgebra.IsCoquasitriangular r) :
    (emb (qForm r) : WithConv (H ⊗[k] H →ₗ[k] H)) * toConv (LinearMap.mul' k H) =
      toConv (LinearMap.mul' k H) * emb (qForm r) := by
  rw [qForm, emb_mul, mul_assoc, comm_conv hr, ← mul_assoc, comm21_conv hr, mul_assoc]

end CoribbonGen

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {r : H →ₗ[k] H →ₗ[k] k}

def pairLeft (r : H →ₗ[k] H →ₗ[k] k) (f : WithConv (H ⊗[k] H →ₗ[k] H)) :
    WithConv ((H ⊗[k] H) ⊗[k] H →ₗ[k] k) :=
  toConv (lift r ∘ₗ map f.ofConv LinearMap.id)

theorem pairLeft_mul (hr : HopfAlgebra.IsCoquasitriangular r)
    (f g : WithConv (H ⊗[k] H →ₗ[k] H)) :
    pairLeft r (f * g) = pairLeft r f * pairLeft r g := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro w z
  simp only [pairLeft, LinearMap.convMul_apply, TensorProduct.comul_tmul, LinearMap.coe_comp,
    Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, lift.tmul]
  generalize comul (R := k) w = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
    rw [hr.apply_mul_left]
    generalize comul (R := k) z = v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp
    | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
  | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu', LinearMap.add_apply]

theorem pairLeft_emb (h1 : ∀ z, r 1 z = counit (R := k) z) (f : H ⊗[k] H →ₗ[k] k) :
    pairLeft r (emb (toConv f)) = toConv (LinearMap.mul' k k ∘ₗ map f counit) := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro w z
  simp [pairLeft, emb, Algebra.algebraMap_eq_smul_one, h1]

theorem ybe_conv (hr : HopfAlgebra.IsCoquasitriangular r) (h1 : ∀ z, r 1 z = counit (R := k) z) :
    toConv (LinearMap.mul' k k ∘ₗ map (lift r) counit) *
        pairLeft r (toConv (LinearMap.mul' k H)) =
      pairLeft r (toConv (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap)) *
        toConv (LinearMap.mul' k k ∘ₗ map (lift r) counit) := by
  have h := congrArg (pairLeft r) (comm_conv hr)
  rwa [pairLeft_mul hr, pairLeft_mul hr, pairLeft_emb h1] at h

end CoribbonGen

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {r : H →ₗ[k] H →ₗ[k] k}

theorem qForm_one_tmul (h1 : ∀ z, r 1 z = counit (R := k) z)
    (h1' : ∀ z, r z 1 = counit (R := k) z) (y : H) :
    (qForm r).ofConv (1 ⊗ₜ y) = counit (R := k) y := by
  rw [qForm, LinearMap.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one]
  rw [← (ℛ k y).eq]
  simp [Algebra.TensorProduct.one_def, tmul_sum, map_sum, h1, h1']

theorem qForm_tmul_one (h1 : ∀ z, r 1 z = counit (R := k) z)
    (h1' : ∀ z, r z 1 = counit (R := k) z) (x : H) :
    (qForm r).ofConv (x ⊗ₜ 1) = counit (R := k) x := by
  rw [qForm, LinearMap.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one]
  rw [← (ℛ k x).eq]
  simp [Algebra.TensorProduct.one_def, sum_tmul, map_sum, h1, h1']

def twMul (r : H →ₗ[k] H →ₗ[k] k) : H ⊗[k] H →ₗ[k] H :=
  (emb (qForm r) * toConv (LinearMap.mul' k H)).ofConv

theorem twMul_one_tmul (h1 : ∀ z, r 1 z = counit (R := k) z)
    (h1' : ∀ z, r z 1 = counit (R := k) z) (y : H) : twMul r (1 ⊗ₜ y) = y := by
  rw [twMul, LinearMap.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one]
  rw [← (ℛ k y).eq]
  simp [Algebra.TensorProduct.one_def, tmul_sum, map_sum, emb, qForm_one_tmul h1 h1',
    ← Algebra.smul_def, Coalgebra.sum_counit_smul]

theorem twMul_tmul_one (h1 : ∀ z, r 1 z = counit (R := k) z)
    (h1' : ∀ z, r z 1 = counit (R := k) z) (x : H) : twMul r (x ⊗ₜ 1) = x := by
  rw [twMul, LinearMap.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one]
  rw [← (ℛ k x).eq]
  simp [Algebra.TensorProduct.one_def, sum_tmul, map_sum, emb, qForm_tmul_one h1 h1',
    ← Algebra.smul_def, Coalgebra.sum_counit_smul]

end CoribbonGen

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {r : H →ₗ[k] H →ₗ[k] k}

theorem map_comp_comul_eq {F G : H ⊗[k] H →ₗ[k] H} :
    map F G ∘ₗ comul =
      (toConv ((Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap ∘ₗ F) *
        toConv ((Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap ∘ₗ
          G)).ofConv := by
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.convMul_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  generalize comul (R := k) (x ⊗ₜ[k] y) = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem comul_comp_mul' :
    comul ∘ₗ LinearMap.mul' k H =
      (toConv ((Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap ∘ₗ
          LinearMap.mul' k H) *
        toConv ((Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap ∘ₗ
          LinearMap.mul' k H)).ofConv := by
  rw [← map_comp_comul_eq]
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
    Bialgebra.comul_mul, TensorProduct.comul_tmul]
  rw [← (ℛ k x).eq, ← (ℛ k y).eq]
  simp [Finset.sum_mul, Finset.mul_sum, tmul_sum, sum_tmul, map_sum]

theorem comul_twMul :
    comul ∘ₗ twMul r = map (twMul r) (LinearMap.mul' k H) ∘ₗ comul := by
  rw [map_comp_comul_eq, twMul]
  have e := LinearMap.algHom_comp_convMul_distrib (Bialgebra.comulAlgHom k H)
    (emb (qForm r)) (toConv (LinearMap.mul' k H))
  have e2 := LinearMap.algHom_comp_convMul_distrib
    (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
    (emb (qForm r)) (toConv (LinearMap.mul' k H))
  have hc : (Bialgebra.comulAlgHom k H).toLinearMap = comul := rfl
  rw [hc] at e
  rw [e, e2, comul_comp_mul', toConv_ofConv, toConv_ofConv, mul_assoc]
  congr 2
  apply WithConv.ext
  apply LinearMap.ext
  intro w
  simp [emb, Algebra.TensorProduct.algebraMap_apply]

theorem comul_twMul' (hr : HopfAlgebra.IsCoquasitriangular r) :
    comul ∘ₗ twMul r = map (LinearMap.mul' k H) (twMul r) ∘ₗ comul := by
  rw [map_comp_comul_eq, twMul, qForm_comm hr]
  have e := LinearMap.algHom_comp_convMul_distrib (Bialgebra.comulAlgHom k H)
    (toConv (LinearMap.mul' k H)) (emb (qForm r))
  have e2 := LinearMap.algHom_comp_convMul_distrib
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
    (toConv (LinearMap.mul' k H)) (emb (qForm r))
  have hc : (Bialgebra.comulAlgHom k H).toLinearMap = comul := rfl
  rw [hc] at e
  rw [e, e2, comul_comp_mul', toConv_ofConv, toConv_ofConv, mul_assoc]
  congr 3
  apply WithConv.ext
  apply LinearMap.ext
  intro w
  simp [emb, Algebra.TensorProduct.algebraMap_apply]
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end CoribbonGen

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {r : H →ₗ[k] H →ₗ[k] k}

theorem eq_sum_of_comul_comp (T : H →ₗ[k] H)
    (hT : comul ∘ₗ T = map LinearMap.id T ∘ₗ comul) (x : H) :
    T x = ∑ i ∈ (ℛ k x).index, counit (R := k) (T ((ℛ k x).right i)) • (ℛ k x).left i := by
  have h := congrArg (fun w => TensorProduct.rid k H (counit.lTensor H w))
    (LinearMap.congr_fun hT x)
  simp only [LinearMap.coe_comp, Function.comp_apply, lTensor_counit_comul] at h
  rw [← (ℛ k x).eq] at h
  simpa [map_sum] using h

theorem eq_sum_of_comul_comp' (T : H →ₗ[k] H)
    (hT : comul ∘ₗ T = map T LinearMap.id ∘ₗ comul) (x : H) :
    T x = ∑ i ∈ (ℛ k x).index, counit (R := k) (T ((ℛ k x).left i)) • (ℛ k x).right i := by
  have h := congrArg (fun w => TensorProduct.lid k H (counit.rTensor H w))
    (LinearMap.congr_fun hT x)
  simp only [LinearMap.coe_comp, Function.comp_apply, rTensor_counit_comul] at h
  rw [← (ℛ k x).eq] at h
  simpa [map_sum] using h

theorem central_of_comul (T : H →ₗ[k] H)
    (hT1 : comul ∘ₗ T = map T LinearMap.id ∘ₗ comul)
    (hT2 : comul ∘ₗ T = map LinearMap.id T ∘ₗ comul) (x : H) :
    TensorProduct.lid k H (map (counit ∘ₗ T) LinearMap.id (comul x)) =
      TensorProduct.rid k H (map LinearMap.id (counit ∘ₗ T) (comul x)) := by
  rw [← (ℛ k x).eq]
  have h1 := eq_sum_of_comul_comp' T hT1 x
  have h2 := eq_sum_of_comul_comp T hT2 x
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.id_apply,
    TensorProduct.lid_tmul, TensorProduct.rid_tmul]
  rw [← h1, ← h2]

theorem counit_twMul (w : H ⊗[k] H) :
    counit (R := k) (twMul r w) = (qForm r).ofConv w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [twMul, LinearMap.convMul_apply, TensorProduct.comul_tmul, ← (ℛ k a).eq,
      ← (ℛ k b).eq]
    have hid : comul ∘ₗ (LinearMap.id : H →ₗ[k] H) = map LinearMap.id LinearMap.id ∘ₗ comul := by
      simp
    have ha := eq_sum_of_comul_comp LinearMap.id hid a
    have hb := eq_sum_of_comul_comp LinearMap.id hid b
    simp only [LinearMap.id_apply] at ha hb
    conv_rhs => rw [ha, hb]
    simp [map_sum, tmul_sum, sum_tmul, emb, Algebra.algebraMap_eq_smul_one, ← smul_tmul',
      Bialgebra.counit_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | add a b ha hb => simp only [map_add, ha, hb]

theorem mul_apply_of_comul (T : H →ₗ[k] H)
    (hT2 : comul ∘ₗ T = map LinearMap.id T ∘ₗ comul)
    (hmul : T ∘ₗ LinearMap.mul' k H = twMul r ∘ₗ map T T) :
    toConv ((counit ∘ₗ T) ∘ₗ LinearMap.mul' k H) =
      toConv (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap) * toConv (lift r) *
        toConv (LinearMap.mul' k k ∘ₗ map (counit ∘ₗ T) (counit ∘ₗ T)) := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro x y
  have hm := LinearMap.congr_fun hmul (x ⊗ₜ y)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply,
    TensorProduct.map_tmul] at hm
  rw [← qForm, LinearMap.convMul_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply, hm, counit_twMul,
    eq_sum_of_comul_comp T hT2 x, eq_sum_of_comul_comp T hT2 y, TensorProduct.comul_tmul]
  conv_rhs => rw [← (ℛ k x).eq, ← (ℛ k y).eq]
  simp [map_sum, tmul_sum, sum_tmul, Finset.mul_sum, ← smul_tmul', map_smul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end CoribbonGen

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {r : H →ₗ[k] H →ₗ[k] k}

theorem one_apply_eq_counit (hr : HopfAlgebra.IsCoquasitriangular r) (z : H) :
    r 1 z = counit (R := k) z := by
  obtain ⟨u, hu⟩ := hr.isUnit
  set g : WithConv (H →ₗ[k] k) :=
    toConv ((↑u⁻¹ : WithConv (H ⊗[k] H →ₗ[k] k)).ofConv ∘ₗ TensorProduct.mk k H H 1)
  set f : WithConv (H →ₗ[k] k) := toConv (r 1)
  have hff : f * f = f := by
    apply WithConv.ext; apply LinearMap.ext; intro l
    simp only [f, LinearMap.convMul_apply]
    conv_rhs => rw [← mul_one (1 : H), hr.apply_mul_left]
  have hfg : f * g = 1 := by
    apply WithConv.ext; apply LinearMap.ext; intro l
    have h := congrArg (fun F : WithConv (H ⊗[k] H →ₗ[k] k) => F.ofConv (1 ⊗ₜ l))
      (u.mul_inv)
    have hu' : (↑u : WithConv (H ⊗[k] H →ₗ[k] k)).ofConv = lift r := by rw [hu]
    simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one] at h
    rw [LinearMap.convMul_apply]
    rw [← (ℛ k l).eq] at h ⊢
    simpa [f, g, map_sum, tmul_sum, Algebra.TensorProduct.one_def, hu'] using h
  have : f = 1 := by rw [← mul_one f, ← hfg, ← mul_assoc, hff]
  simpa [f] using LinearMap.congr_fun (congrArg WithConv.ofConv this) z

theorem apply_one_eq_counit (hr : HopfAlgebra.IsCoquasitriangular r) (z : H) :
    r z 1 = counit (R := k) z := by
  obtain ⟨u, hu⟩ := hr.isUnit
  set g : WithConv (H →ₗ[k] k) :=
    toConv ((↑u⁻¹ : WithConv (H ⊗[k] H →ₗ[k] k)).ofConv ∘ₗ (TensorProduct.mk k H H).flip 1)
  set f : WithConv (H →ₗ[k] k) := toConv (r.flip 1)
  have hff : f * f = f := by
    apply WithConv.ext; apply LinearMap.ext; intro l
    simp only [f, LinearMap.convMul_apply]
    conv_rhs => rw [LinearMap.flip_apply, ← mul_one (1 : H), hr.apply_mul_right]
  have hfg : f * g = 1 := by
    apply WithConv.ext; apply LinearMap.ext; intro l
    have h := congrArg (fun F : WithConv (H ⊗[k] H →ₗ[k] k) => F.ofConv (l ⊗ₜ 1))
      (u.mul_inv)
    have hu' : (↑u : WithConv (H ⊗[k] H →ₗ[k] k)).ofConv = lift r := by rw [hu]
    simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one] at h
    rw [LinearMap.convMul_apply]
    rw [← (ℛ k l).eq] at h ⊢
    simpa [f, g, map_sum, sum_tmul, Algebra.TensorProduct.one_def, hu'] using h
  have : f = 1 := by rw [← mul_one f, ← hfg, ← mul_assoc, hff]
  simpa [f] using LinearMap.congr_fun (congrArg WithConv.ofConv this) z

end CoribbonGen

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

theorem qForm_gen (i j l m : Fin 2) :
    (CoribbonGen.qForm (rForm A)).ofConv (gen i j ⊗ₜ gen l m) =
      ∑ p : Fin 2, ∑ s : Fin 2, rMatrix A (p, s) (i, l) * rMatrix A (j, m) (p, s) := by
  rw [CoribbonGen.qForm, LinearMap.convMul_apply, TensorProduct.comul_tmul, comul_gen,
    comul_gen]
  simp [rForm_gen, Fin.sum_univ_two, tmul_add, add_tmul]

end QSLTwoSkewPairing

open TensorProduct Coalgebra QuantumSLTwo LaurentPolynomial

namespace QSLTwoSkewPairing

def unitT : (LaurentPolynomial ℤ)ˣ := (isUnit_T 1).unit

def coRMatrixLaurent : CoRMatrix (k := LaurentPolynomial ℤ) unitT := coRMatrix unitT

theorem unitT_inv_ne_one : ((unitT⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ≠ 1 := by
  intro h
  have h1 : (unitT : (LaurentPolynomial ℤ)ˣ) = 1 := by
    rw [← inv_inj, inv_one]; exact Units.ext h
  have h2 : (T 1 : LaurentPolynomial ℤ) = T 0 := by
    rw [T_zero]; exact congrArg Units.val h1
  have h3 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) h2
  simp only [T_apply] at h3
  norm_num at h3

theorem coRMatrixLaurent_r_ne :
    coRMatrixLaurent.r (gen 0 0) (gen 1 1) ≠
      counit (R := LaurentPolynomial ℤ) (gen 0 0 : QuantumSLTwo _ (unitT ^ 2)) *
        counit (R := LaurentPolynomial ℤ) (gen 1 1 : QuantumSLTwo _ (unitT ^ 2)) := by
  rw [coRMatrixLaurent, coRMatrix, CoRMatrix.apply_gen, counit_gen, counit_gen]
  simpa [rMatrix] using unitT_inv_ne_one

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

theorem twMul_gen (i j l m : Fin 2) :
    CoribbonGen.twMul (rForm A) (gen i j ⊗ₜ gen l m) =
      ∑ s : Fin 2, ∑ p : Fin 2, (CoribbonGen.qForm (rForm A)).ofConv (gen i s ⊗ₜ gen l p) •
        ((gen s j : QuantumSLTwo k (A ^ 2)) * gen p m) := by
  rw [CoribbonGen.twMul, LinearMap.convMul_apply, TensorProduct.comul_tmul, comul_gen,
    comul_gen]
  simp [Fin.sum_univ_two, tmul_add, add_tmul, CoribbonGen.emb, Algebra.smul_def]
  abel

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {r : H →ₗ[k] H →ₗ[k] k}

def pull {C D B : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] [AddCommGroup D]
    [Module k D] [Coalgebra k D] [Ring B] [Algebra k B] (p : C →ₗc[k] D)
    (f : WithConv (D →ₗ[k] B)) : WithConv (C →ₗ[k] B) := toConv (f.ofConv ∘ₗ p.toLinearMap)

theorem pull_mul {C D B : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] [AddCommGroup D]
    [Module k D] [Coalgebra k D] [Ring B] [Algebra k B] (p : C →ₗc[k] D)
    (f g : WithConv (D →ₗ[k] B)) :
    pull p (f * g) = pull p f * pull p g :=
  WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib f g p)

variable (k H) in
def p12 : (H ⊗[k] H) ⊗[k] H →ₗc[k] H ⊗[k] H :=
  (Coalgebra.TensorProduct.rid k k (H ⊗[k] H)).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id k (H ⊗[k] H)) (Coalgebra.counitCoalgHom k H))

variable (k H) in
def p13 : (H ⊗[k] H) ⊗[k] H →ₗc[k] H ⊗[k] H :=
  Coalgebra.TensorProduct.map ((Coalgebra.TensorProduct.rid k k H).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id k H) (Coalgebra.counitCoalgHom k H)))
    (CoalgHom.id k H)

variable (k H) in
def p23 : (H ⊗[k] H) ⊗[k] H →ₗc[k] H ⊗[k] H :=
  Coalgebra.TensorProduct.map ((Coalgebra.TensorProduct.lid k H).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (Coalgebra.counitCoalgHom k H) (CoalgHom.id k H)))
    (CoalgHom.id k H)

variable (k H) in
def sw : H ⊗[k] H →ₗc[k] H ⊗[k] H := (Bialgebra.TensorProduct.comm k H H).toCoalgEquiv.toCoalgHom

variable (k H) in
def s12 : (H ⊗[k] H) ⊗[k] H →ₗc[k] (H ⊗[k] H) ⊗[k] H :=
  Coalgebra.TensorProduct.map (sw k H) (CoalgHom.id k H)

variable (k H) in
def cyc : (H ⊗[k] H) ⊗[k] H →ₗc[k] (H ⊗[k] H) ⊗[k] H :=
  (Bialgebra.TensorProduct.comm k H (H ⊗[k] H)).toCoalgEquiv.toCoalgHom.comp
    (Coalgebra.TensorProduct.assoc k k H H H).toCoalgHom

variable (k H) in
def mL : (H ⊗[k] H) ⊗[k] H →ₗc[k] H ⊗[k] H :=
  Coalgebra.TensorProduct.map (Bialgebra.mulCoalgHom k H) (CoalgHom.id k H)

@[simp] theorem p12_tmul (x y z : H) :
    p12 k H ((x ⊗ₜ y) ⊗ₜ z) = counit (R := k) z • (x ⊗ₜ[k] y) := rfl

@[simp] theorem p13_tmul (x y z : H) :
    p13 k H ((x ⊗ₜ y) ⊗ₜ z) = (counit (R := k) y • x) ⊗ₜ[k] z := rfl

@[simp] theorem p23_tmul (x y z : H) :
    p23 k H ((x ⊗ₜ y) ⊗ₜ z) = (counit (R := k) x • y) ⊗ₜ[k] z := rfl

@[simp] theorem sw_tmul (x y : H) : sw k H (x ⊗ₜ y) = y ⊗ₜ[k] x := rfl

@[simp] theorem s12_tmul (x y z : H) : s12 k H ((x ⊗ₜ y) ⊗ₜ z) = (y ⊗ₜ[k] x) ⊗ₜ[k] z := rfl

@[simp] theorem cyc_tmul (x y z : H) : cyc k H ((x ⊗ₜ y) ⊗ₜ z) = (y ⊗ₜ[k] z) ⊗ₜ[k] x := rfl

@[simp] theorem mL_tmul (x y z : H) : mL k H ((x ⊗ₜ y) ⊗ₜ z) = (x * y) ⊗ₜ[k] z := rfl

theorem p12_tmul' (a : H ⊗[k] H) (z : H) :
    p12 k H (a ⊗ₜ z) = counit (R := k) z • a := rfl

theorem mL_tmul' (b : H ⊗[k] H) (z : H) :
    mL k H (b ⊗ₜ z) = LinearMap.mul' k H b ⊗ₜ[k] z := rfl

variable (k H) in
def mR : (H ⊗[k] H) ⊗[k] H →ₗc[k] H ⊗[k] H :=
  (Coalgebra.TensorProduct.map (CoalgHom.id k H) (Bialgebra.mulCoalgHom k H)).comp
    (Coalgebra.TensorProduct.assoc k k H H H).toCoalgHom

@[simp] theorem mR_tmul (x y z : H) : mR k H ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ[k] (y * z) := rfl

theorem mR_assoc_symm (x : H) (b : H ⊗[k] H) :
    mR k H ((TensorProduct.assoc k H H H).symm (x ⊗ₜ b)) = x ⊗ₜ[k] LinearMap.mul' k H b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => rfl
  | add b b' hb hb' => simp only [tmul_add, map_add, hb, hb']

theorem emb_pull {C D : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] [AddCommGroup D]
    [Module k D] [Coalgebra k D] (p : C →ₗc[k] D) (f : WithConv (D →ₗ[k] k)) :
    (emb (pull p f) : WithConv (C →ₗ[k] H)) = pull p (emb f) := rfl

def fwd (r : H →ₗ[k] H →ₗ[k] k) : WithConv (H ⊗[k] H →ₗ[k] k) := toConv (lift r)

def bwd (r : H →ₗ[k] H →ₗ[k] k) : WithConv (H ⊗[k] H →ₗ[k] k) :=
  toConv (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap)

theorem qForm_eq (r : H →ₗ[k] H →ₗ[k] k) : qForm r = bwd r * fwd r := rfl

theorem bwd_eq (r : H →ₗ[k] H →ₗ[k] k) : bwd r = toConv (lift r.flip) :=
  WithConv.ext (TensorProduct.ext' fun _ _ => rfl)

def a12 (r : H →ₗ[k] H →ₗ[k] k) := pull (p12 k H) (fwd r)
def a21 (r : H →ₗ[k] H →ₗ[k] k) := pull (p12 k H) (bwd r)
def a13 (r : H →ₗ[k] H →ₗ[k] k) := pull (p13 k H) (fwd r)
def a31 (r : H →ₗ[k] H →ₗ[k] k) := pull (p13 k H) (bwd r)
def a23 (r : H →ₗ[k] H →ₗ[k] k) := pull (p23 k H) (fwd r)
def a32 (r : H →ₗ[k] H →ₗ[k] k) := pull (p23 k H) (bwd r)

theorem cyc_a12 : pull (cyc k H) (a12 r) = a23 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem cyc_a13 : pull (cyc k H) (a13 r) = a21 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem cyc_a23 : pull (cyc k H) (a23 r) = a31 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem cyc_a21 : pull (cyc k H) (a21 r) = a32 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem cyc_a31 : pull (cyc k H) (a31 r) = a12 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem cyc_a32 : pull (cyc k H) (a32 r) = a13 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem s12_a12 : pull (s12 k H) (a12 r) = a21 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem s12_a13 : pull (s12 k H) (a13 r) = a23 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem s12_a23 : pull (s12 k H) (a23 r) = a13 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem s12_a31 : pull (s12 k H) (a31 r) = a32 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]
theorem s12_a32 : pull (s12 k H) (a32 r) = a31 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]

theorem a12_eq : toConv (LinearMap.mul' k k ∘ₗ map (lift r) counit) = a12 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, a12, a21, a13, a31, a23, a32, fwd, bwd, mul_comm]

theorem conv13_23_aux (f g : H →ₗ[k] H →ₗ[k] k) (u w v : H ⊗[k] H) :
    LinearMap.mul' k k (map (pull (p13 k H) (toConv (lift f))).ofConv
        (pull (p23 k H) (toConv (lift g))).ofConv
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _
        (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (u ⊗ₜ w) ⊗ₜ v))) =
    LinearMap.mul' k k (map (f (TensorProduct.rid k H (counit.lTensor H u)))
      (g (TensorProduct.lid k H (counit.rTensor H w))) v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' =>
    simp only [add_tmul, map_add, TensorProduct.map_add_left, LinearMap.add_apply, hu, hu']
  | tmul a a' =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' =>
      simp only [add_tmul, tmul_add, map_add, TensorProduct.map_add_right, LinearMap.add_apply,
        hw, hw']
    | tmul b b' =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
      | tmul c d =>
        simp [pull]
        ring

theorem conv13_23 (f g : H →ₗ[k] H →ₗ[k] k) (x y z : H) :
    (pull (p13 k H) (toConv (lift f)) * pull (p23 k H) (toConv (lift g))).ofConv
      ((x ⊗ₜ y) ⊗ₜ z) = LinearMap.mul' k k (map (f x) (g y) (comul z)) := by
  rw [LinearMap.convMul_apply, TensorProduct.comul_tmul, TensorProduct.comul_tmul]
  exact (conv13_23_aux f g _ _ _).trans (by simp)

theorem pairLeft_mul' (hr : HopfAlgebra.IsCoquasitriangular r) :
    pairLeft r (toConv (LinearMap.mul' k H)) = a13 r * a23 r := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  rw [a13, a23, fwd, conv13_23]
  simp [pairLeft, hr.apply_mul_left]

theorem pull_s12_pairLeft :
    pull (s12 k H) (pairLeft r (toConv (LinearMap.mul' k H))) =
      pairLeft r (toConv (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap)) := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, pairLeft]

theorem pairLeft_mul'_comm (hr : HopfAlgebra.IsCoquasitriangular r) :
    pairLeft r (toConv (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap)) =
      a23 r * a13 r := by
  rw [← pull_s12_pairLeft, pairLeft_mul' hr, pull_mul, s12_a13, s12_a23]

theorem ybe123 (hr : HopfAlgebra.IsCoquasitriangular r) :
    a12 r * a13 r * a23 r = a23 r * a13 r * a12 r := by
  have h := ybe_conv hr (one_apply_eq_counit hr)
  rwa [a12_eq, pairLeft_mul' hr, pairLeft_mul'_comm hr, ← mul_assoc] at h

theorem ybe231 (hr : HopfAlgebra.IsCoquasitriangular r) :
    a23 r * a21 r * a31 r = a31 r * a21 r * a23 r := by
  have h := congrArg (pull (cyc k H)) (ybe123 hr)
  simpa only [pull_mul, cyc_a12, cyc_a13, cyc_a23] using h

theorem ybe312 (hr : HopfAlgebra.IsCoquasitriangular r) :
    a31 r * a32 r * a12 r = a12 r * a32 r * a31 r := by
  have h := congrArg (pull (cyc k H)) (ybe231 hr)
  simpa only [pull_mul, cyc_a23, cyc_a21, cyc_a31] using h

theorem ybe321 (hr : HopfAlgebra.IsCoquasitriangular r) :
    a32 r * a31 r * a21 r = a21 r * a31 r * a32 r := by
  have h := congrArg (pull (s12 k H)) (ybe312 hr)
  simpa only [pull_mul, s12_a31, s12_a32, s12_a12] using h

theorem reassoc3 {R : Type*} [Monoid R] {a b c a' b' c' : R} (h : a * b * c = a' * b' * c')
    (x : R) : a * (b * (c * x)) = a' * (b' * (c' * x)) := by
  simp only [← mul_assoc, h]

theorem cocycle_atoms (hr : HopfAlgebra.IsCoquasitriangular r) :
    (a21 r * a12 r) * ((a32 r * a31 r) * (a13 r * a23 r)) =
      (a32 r * a23 r) * ((a21 r * a31 r) * (a13 r * a12 r)) := by
  simp only [mul_assoc]
  rw [← reassoc3 (ybe312 hr) (a13 r * a23 r)]
  have e1 : a12 r * (a13 r * a23 r) = a23 r * (a13 r * a12 r) := by
    simpa only [mul_assoc] using ybe123 hr
  rw [e1, ← reassoc3 (ybe321 hr), ← reassoc3 (ybe231 hr) (a13 r * a12 r)]

theorem pull_mL_fwd (hr : HopfAlgebra.IsCoquasitriangular r) :
    pull (mL k H) (fwd r) = a13 r * a23 r := by
  rw [← pairLeft_mul' hr]
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, pairLeft, fwd]

theorem pull_mL_bwd (hr : HopfAlgebra.IsCoquasitriangular r) :
    pull (mL k H) (bwd r) = a32 r * a31 r := by
  have e : a32 r * a31 r = pull (s12 k H) (a31 r * a32 r) := by
    rw [pull_mul, s12_a31, s12_a32]
  rw [e]
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  have h := conv13_23 r.flip r.flip y x z
  rw [← bwd_eq] at h
  have h2 : (pull (s12 k H) (a31 r * a32 r)).ofConv ((x ⊗ₜ y) ⊗ₜ z) =
      (a31 r * a32 r).ofConv ((y ⊗ₜ x) ⊗ₜ z) := rfl
  rw [h2, a31, a32, h, ← hr.apply_mul_right]
  simp [pull, bwd]

theorem pull_sw_fwd : pull (sw k H) (fwd r) = bwd r := by
  apply WithConv.ext; apply TensorProduct.ext'; intro x y
  simp [pull, fwd, bwd]

theorem pull_sw_bwd : pull (sw k H) (bwd r) = fwd r := by
  apply WithConv.ext; apply TensorProduct.ext'; intro x y
  simp [pull, fwd, bwd]

theorem pull_sw_fwd_bwd : pull (sw k H) (fwd r * bwd r) = qForm r := by
  rw [pull_mul, qForm_eq, pull_sw_fwd, pull_sw_bwd]

theorem pull_mR_qForm :
    pull (mR k H) (qForm r) = pull (cyc k H) (pull (mL k H) (fwd r * bwd r)) := by
  rw [← pull_sw_fwd_bwd]
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull]

theorem qForm_cocycle (hr : HopfAlgebra.IsCoquasitriangular r) :
    pull (p12 k H) (qForm r) * pull (mL k H) (qForm r) =
      pull (p23 k H) (qForm r) * pull (mR k H) (qForm r) := by
  rw [pull_mR_qForm, qForm_eq, pull_mul, pull_mul, pull_mul, pull_mul, pull_mul, pull_mL_fwd hr,
    pull_mL_bwd hr, pull_mul, pull_mul, cyc_a13, cyc_a23, cyc_a32, cyc_a31]
  exact cocycle_atoms hr

theorem twMul_mL : (toConv (twMul r ∘ₗ (mL k H).toLinearMap) : WithConv _) =
    emb (pull (mL k H) (qForm r)) * pull (mL k H) (toConv (LinearMap.mul' k H)) := by
  rw [emb_pull, ← pull_mul]; rfl

theorem twMul_mR : (toConv (twMul r ∘ₗ (mR k H).toLinearMap) : WithConv _) =
    emb (pull (mR k H) (qForm r)) * pull (mR k H) (toConv (LinearMap.mul' k H)) := by
  rw [emb_pull, ← pull_mul]; rfl

theorem collapse12_aux (φ : WithConv (H ⊗[k] H →ₗ[k] k)) (G : (H ⊗[k] H) ⊗[k] H →ₗ[k] H)
    (u : (H ⊗[k] H) ⊗[k] (H ⊗[k] H)) (v : H ⊗[k] H) :
    LinearMap.mul' k H (map (emb (pull (p12 k H) φ) : WithConv (_ →ₗ[k] H)).ofConv G
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (u ⊗ₜ v))) =
    LinearMap.mul' k H (map (emb φ : WithConv (_ →ₗ[k] H)).ofConv
      (G ∘ₗ (TensorProduct.mk k (H ⊗[k] H) H).flip
        (TensorProduct.lid k H (counit.rTensor H v))) u) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v v' hv hv' =>
    simp only [tmul_add, map_add, LinearMap.comp_add, TensorProduct.map_add_right,
      LinearMap.add_apply, hv, hv']
  | tmul c d =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu']
    | tmul a b =>
      simp [emb, pull, p12_tmul', Algebra.algebraMap_eq_smul_one, smul_smul]

theorem collapse12 (φ : WithConv (H ⊗[k] H →ₗ[k] k)) (G : (H ⊗[k] H) ⊗[k] H →ₗ[k] H)
    (x y z : H) :
    ((emb (pull (p12 k H) φ) : WithConv (_ →ₗ[k] H)) * toConv G).ofConv ((x ⊗ₜ y) ⊗ₜ z) =
      LinearMap.mul' k H (map (emb φ : WithConv (_ →ₗ[k] H)).ofConv
        (G ∘ₗ (TensorProduct.mk k (H ⊗[k] H) H).flip z) (comul (x ⊗ₜ[k] y))) := by
  rw [LinearMap.convMul_apply, TensorProduct.comul_tmul]
  exact (collapse12_aux φ G _ _).trans (by simp)

theorem twMul_tmul (x y : H) : twMul r (x ⊗ₜ y) =
    LinearMap.mul' k H (map (emb (qForm r) : WithConv (_ →ₗ[k] H)).ofConv (LinearMap.mul' k H)
      (comul (x ⊗ₜ[k] y))) := LinearMap.convMul_apply _ _ _

theorem twMul_twMul_left (x y z : H) : twMul r (twMul r (x ⊗ₜ y) ⊗ₜ z) =
    (emb (pull (p12 k H) (qForm r)) * (emb (pull (mL k H) (qForm r)) *
      pull (mL k H) (toConv (LinearMap.mul' k H)))).ofConv ((x ⊗ₜ y) ⊗ₜ z) := by
  rw [← twMul_mL, collapse12, twMul_tmul x y]
  generalize comul (R := k) (x ⊗ₜ[k] y) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [emb, ← Algebra.smul_def, mL_tmul', ← smul_tmul']
  | add u u' hu hu' => simp only [map_add, add_tmul, hu, hu']

theorem collapse23_aux (φ : WithConv (H ⊗[k] H →ₗ[k] k)) (G : (H ⊗[k] H) ⊗[k] H →ₗ[k] H)
    (ux uy uz : H ⊗[k] H) :
    LinearMap.mul' k H (map (emb (pull (p23 k H) φ) : WithConv (_ →ₗ[k] H)).ofConv G
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _
        (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (ux ⊗ₜ uy) ⊗ₜ uz))) =
    LinearMap.mul' k H (map (emb φ : WithConv (_ →ₗ[k] H)).ofConv
      (G ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
        TensorProduct.mk k H (H ⊗[k] H) (TensorProduct.lid k H (counit.rTensor H ux)))
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (uy ⊗ₜ uz))) := by
  induction ux using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' =>
    simp only [add_tmul, map_add, LinearMap.comp_add, TensorProduct.map_add_right,
      LinearMap.add_apply, hu, hu']
  | tmul a a' =>
    induction uy using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [add_tmul, tmul_add, map_add, hw, hw']
    | tmul b b' =>
      induction uz using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
      | tmul c c' =>
        simp [emb, pull, Algebra.algebraMap_eq_smul_one, smul_smul, ← smul_tmul', mul_comm]

theorem collapse23 (φ : WithConv (H ⊗[k] H →ₗ[k] k)) (G : (H ⊗[k] H) ⊗[k] H →ₗ[k] H)
    (x y z : H) :
    ((emb (pull (p23 k H) φ) : WithConv (_ →ₗ[k] H)) * toConv G).ofConv ((x ⊗ₜ y) ⊗ₜ z) =
      LinearMap.mul' k H (map (emb φ : WithConv (_ →ₗ[k] H)).ofConv
        (G ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ TensorProduct.mk k H (H ⊗[k] H) x)
        (comul (y ⊗ₜ[k] z))) := by
  rw [LinearMap.convMul_apply]
  simp only [TensorProduct.comul_tmul]
  exact (collapse23_aux φ G _ _ _).trans (by simp)

theorem twMul_twMul_right (x y z : H) : twMul r (x ⊗ₜ twMul r (y ⊗ₜ z)) =
    (emb (pull (p23 k H) (qForm r)) * (emb (pull (mR k H) (qForm r)) *
      pull (mR k H) (toConv (LinearMap.mul' k H)))).ofConv ((x ⊗ₜ y) ⊗ₜ z) := by
  rw [← twMul_mR, collapse23, twMul_tmul y z]
  generalize comul (R := k) (y ⊗ₜ[k] z) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [emb, ← Algebra.smul_def, mR_assoc_symm]
  | add u u' hu hu' => simp only [map_add, tmul_add, hu, hu']

theorem pull_mL_mul : pull (mL k H) (toConv (LinearMap.mul' k H)) =
    pull (mR k H) (toConv (LinearMap.mul' k H)) := by
  apply WithConv.ext; apply TensorProduct.ext_threefold; intro x y z
  simp [pull, mul_assoc]

theorem twMul_assoc (hr : HopfAlgebra.IsCoquasitriangular r) (x y z : H) :
    twMul r (twMul r (x ⊗ₜ y) ⊗ₜ z) = twMul r (x ⊗ₜ twMul r (y ⊗ₜ z)) := by
  rw [twMul_twMul_left, twMul_twMul_right, ← mul_assoc, ← mul_assoc, ← emb_mul, ← emb_mul,
    qForm_cocycle hr, pull_mL_mul]

theorem twMul_smul_left (c : k) (x y : H) :
    twMul r ((c • x) ⊗ₜ y) = c • twMul r (x ⊗ₜ y) := by
  rw [← smul_tmul', map_smul]

theorem twMul_smul_right (c : k) (x y : H) :
    twMul r (x ⊗ₜ (c • y)) = c • twMul r (x ⊗ₜ y) := by
  rw [tmul_smul, map_smul]

def Tw (r : H →ₗ[k] H →ₗ[k] k) (_hr : HopfAlgebra.IsCoquasitriangular r) : Type _ := H

namespace Tw

variable (hr : HopfAlgebra.IsCoquasitriangular r)

instance : AddCommGroup (Tw r hr) := inferInstanceAs (AddCommGroup H)

instance : Module k (Tw r hr) := inferInstanceAs (Module k H)

instance : Ring (Tw r hr) where
  __ := (inferInstance : AddCommGroup (Tw r hr))
  mul x y := twMul r ((x : H) ⊗ₜ[k] (y : H))
  one := (1 : H)
  left_distrib x y z :=
    (congrArg (twMul r) (tmul_add (x : H) (y : H) (z : H))).trans (map_add _ _ _)
  right_distrib x y z :=
    (congrArg (twMul r) (add_tmul (x : H) (y : H) (z : H))).trans (map_add _ _ _)
  zero_mul x := (congrArg (twMul r) (zero_tmul H (x : H))).trans (map_zero _)
  mul_zero x := (congrArg (twMul r) (tmul_zero H (x : H))).trans (map_zero _)
  mul_assoc x y z := twMul_assoc hr x y z
  one_mul x := twMul_one_tmul (one_apply_eq_counit hr) (apply_one_eq_counit hr) x
  mul_one x := twMul_tmul_one (one_apply_eq_counit hr) (apply_one_eq_counit hr) x

def of : H ≃ₗ[k] Tw r hr := LinearEquiv.refl k H

theorem of_mul_of (x y : H) : of hr x * of hr y = of hr (twMul r (x ⊗ₜ y)) := rfl

theorem mul_def (x y : Tw r hr) :
    x * y = of hr (twMul r ((of hr).symm x ⊗ₜ (of hr).symm y)) := rfl

instance : Algebra k (Tw r hr) :=
  Algebra.ofModule
    (fun c x y => by
      rw [mul_def, mul_def, map_smul, ← smul_tmul', map_smul, map_smul])
    (fun c x y => by
      rw [mul_def, mul_def, map_smul, tmul_smul, map_smul, map_smul])

theorem of_one : of hr (1 : H) = 1 := rfl

end Tw

theorem comul_map_mul_left (T : H →ₗ[k] H)
    (hmul : ∀ x y, T (x * y) = twMul r (T x ⊗ₜ T y)) (x y : H)
    (hx : comul (R := k) (T x) = map T LinearMap.id (comul x))
    (hy : comul (R := k) (T y) = map T LinearMap.id (comul y)) :
    comul (R := k) (T (x * y)) = map T LinearMap.id (comul (x * y)) := by
  have h := LinearMap.congr_fun (comul_twMul (r := r)) (T x ⊗ₜ T y)
  simp only [LinearMap.comp_apply] at h
  rw [hmul, h, TensorProduct.comul_tmul, hx, hy, Bialgebra.comul_mul]
  generalize comul (R := k) x = u
  generalize comul (R := k) y = v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [add_tmul, map_add, add_mul, hu, hu']
  | tmul a a' =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [tmul_add, map_add, mul_add, hv, hv']
    | tmul b b' => simp [hmul]

theorem comul_map_mul_right (hr : HopfAlgebra.IsCoquasitriangular r) (T : H →ₗ[k] H)
    (hmul : ∀ x y, T (x * y) = twMul r (T x ⊗ₜ T y)) (x y : H)
    (hx : comul (R := k) (T x) = map LinearMap.id T (comul x))
    (hy : comul (R := k) (T y) = map LinearMap.id T (comul y)) :
    comul (R := k) (T (x * y)) = map LinearMap.id T (comul (x * y)) := by
  have h := LinearMap.congr_fun (comul_twMul' hr) (T x ⊗ₜ T y)
  simp only [LinearMap.comp_apply] at h
  rw [hmul, h, TensorProduct.comul_tmul, hx, hy, Bialgebra.comul_mul]
  generalize comul (R := k) x = u
  generalize comul (R := k) y = v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [add_tmul, map_add, add_mul, hu, hu']
  | tmul a a' =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [tmul_add, map_add, mul_add, hv, hv']
    | tmul b b' => simp [hmul]

end CoribbonGen

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

open CoribbonGen in
theorem twrel_ba : CoribbonGen.twMul (rForm A) (gen 0 1 ⊗ₜ gen 0 0) =
    ((A ^ 2 : kˣ) : k) • CoribbonGen.twMul (rForm A) (gen 0 0 ⊗ₜ gen 0 1) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twMul_gen, qForm_gen, Fin.sum_univ_two]
  simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
    rel_cb, rel_ad, rel_da, smul_add, smul_smul, add_smul]
  match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;> grind

open CoribbonGen in
theorem twrel_ca : CoribbonGen.twMul (rForm A) (gen 1 0 ⊗ₜ gen 0 0) =
    ((A ^ 2 : kˣ) : k) • CoribbonGen.twMul (rForm A) (gen 0 0 ⊗ₜ gen 1 0) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twMul_gen, qForm_gen, Fin.sum_univ_two]
  simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
    rel_cb, rel_ad, rel_da, smul_add, smul_smul, add_smul]
  match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;> grind

open CoribbonGen in
theorem twrel_db : CoribbonGen.twMul (rForm A) (gen 1 1 ⊗ₜ gen 0 1) =
    ((A ^ 2 : kˣ) : k) • CoribbonGen.twMul (rForm A) (gen 0 1 ⊗ₜ gen 1 1) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twMul_gen, qForm_gen, Fin.sum_univ_two]
  simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
    rel_cb, rel_ad, rel_da, smul_add, smul_smul, add_smul]
  match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;> grind

open CoribbonGen in
theorem twrel_dc : CoribbonGen.twMul (rForm A) (gen 1 1 ⊗ₜ gen 1 0) =
    ((A ^ 2 : kˣ) : k) • CoribbonGen.twMul (rForm A) (gen 1 0 ⊗ₜ gen 1 1) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twMul_gen, qForm_gen, Fin.sum_univ_two]
  simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
    rel_cb, rel_ad, rel_da, smul_add, smul_smul, add_smul]
  match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;> grind

open CoribbonGen in
theorem twrel_cb : CoribbonGen.twMul (rForm A) (gen 1 0 ⊗ₜ gen 0 1) =
    CoribbonGen.twMul (rForm A) (gen 0 1 ⊗ₜ gen 1 0) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twMul_gen, qForm_gen, Fin.sum_univ_two]
  simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
    rel_cb, rel_ad, rel_da, smul_add, smul_smul, add_smul]
  match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;> grind

open CoribbonGen in
theorem twrel_ad : ((A : k) ^ 3 * (A : k) ^ 3) • CoribbonGen.twMul (rForm A) (gen 0 0 ⊗ₜ gen 1 1) =
    1 + ((((A ^ 2)⁻¹ : kˣ) : k) * ((A : k) ^ 3 * (A : k) ^ 3)) •
      CoribbonGen.twMul (rForm A) (gen 0 1 ⊗ₜ gen 1 0) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twMul_gen, qForm_gen, Fin.sum_univ_two]
  simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
    rel_cb, rel_ad, rel_da, smul_add, smul_smul, add_smul]
  match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;> grind

open CoribbonGen in
theorem twrel_da : ((A : k) ^ 3 * (A : k) ^ 3) • CoribbonGen.twMul (rForm A) (gen 1 1 ⊗ₜ gen 0 0) =
    1 + (((A ^ 2 : kˣ) : k) * ((A : k) ^ 3 * (A : k) ^ 3)) •
      CoribbonGen.twMul (rForm A) (gen 0 1 ⊗ₜ gen 1 0) := by
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  simp only [twMul_gen, qForm_gen, Fin.sum_univ_two]
  simp [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, rel_ba, rel_ca, rel_db, rel_dc,
    rel_cb, rel_ad, rel_da, smul_add, smul_smul, add_smul]
  match_scalars <;> simp [Units.val_pow_eq_pow_val, ← inv_pow] <;> ring_nf <;> grind

abbrev TwQ : Type _ := CoribbonGen.Tw (rForm A) (rForm_isCoquasitriangular A)

def tgen (i j : Fin 2) : TwQ A := CoribbonGen.Tw.of (rForm_isCoquasitriangular A) (gen i j)

def twistHom : QuantumSLTwo k (A ^ 2) →ₐ[k] TwQ A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => (-(A : k) ^ 3) • tgen A ij.1 ij.2, by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply, smul_mul_assoc,
        mul_smul_comm, smul_smul, neg_mul_neg, tgen, CoribbonGen.Tw.of_mul_of] <;>
      first
      | exact twrel_ad A
      | exact twrel_da A
      | (simp only [twrel_ba, twrel_ca, twrel_db, twrel_dc, twrel_cb, map_smul, smul_smul]
         first
         | done
         | (congr 1; ring))⟩

theorem twistHom_gen (i j : Fin 2) :
    twistHom A (gen i j) = (-(A : k) ^ 3) • tgen A i j := by
  simp [twistHom]

def tLin : QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2) :=
  (CoribbonGen.Tw.of (rForm_isCoquasitriangular A)).symm.toLinearMap ∘ₗ (twistHom A).toLinearMap

theorem tLin_gen (i j : Fin 2) : tLin A (gen i j) = (-(A : k) ^ 3) • gen i j :=
  twistHom_gen A i j

theorem tLin_mul (x y : QuantumSLTwo k (A ^ 2)) :
    tLin A (x * y) = CoribbonGen.twMul (rForm A) (tLin A x ⊗ₜ tLin A y) :=
  map_mul (twistHom A) x y

theorem tLin_algebraMap (c : k) :
    tLin A (algebraMap k (QuantumSLTwo k (A ^ 2)) c) = c • 1 :=
  ((twistHom A).commutes c).trans (Algebra.algebraMap_eq_smul_one c)

theorem comul_tLin (x : QuantumSLTwo k (A ^ 2)) :
    comul (R := k) (tLin A x) = map (tLin A) LinearMap.id (comul x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, tLin_algebraMap, Algebra.algebraMap_eq_smul_one]
    have h1 : tLin A 1 = 1 := by simpa using tLin_algebraMap A 1
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def, h1]
  | grade1 ij =>
    obtain ⟨i, j⟩ := ij
    change comul (R := k) (tLin A (gen i j)) = map (tLin A) LinearMap.id (comul (gen i j))
    rw [tLin_gen, map_smul, comul_gen, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      tLin_gen, tLin_gen, smul_add, smul_tmul', smul_tmul']
    rfl
  | mul a b ha hb =>
    rw [map_mul]
    exact CoribbonGen.comul_map_mul_left (tLin A) (tLin_mul A) _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

theorem comul_tLin' (x : QuantumSLTwo k (A ^ 2)) :
    comul (R := k) (tLin A x) = map LinearMap.id (tLin A) (comul x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, tLin_algebraMap, Algebra.algebraMap_eq_smul_one]
    have h1 : tLin A 1 = 1 := by simpa using tLin_algebraMap A 1
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def, h1]
  | grade1 ij =>
    obtain ⟨i, j⟩ := ij
    change comul (R := k) (tLin A (gen i j)) = map LinearMap.id (tLin A) (comul (gen i j))
    rw [tLin_gen, map_smul, comul_gen, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      tLin_gen, tLin_gen, smul_add, tmul_smul, tmul_smul]
    rfl
  | mul a b ha hb =>
    rw [map_mul]
    exact CoribbonGen.comul_map_mul_right (rForm_isCoquasitriangular A) (tLin A) (tLin_mul A)
      _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

def coTwist : QuantumSLTwo k (A ^ 2) →ₗ[k] k := counit ∘ₗ tLin A

theorem coTwist_gen (i j : Fin 2) :
    coTwist A (gen i j) = if i = j then -(A : k) ^ 3 else 0 := by
  simp [coTwist, tLin_gen, counit_gen]

theorem coTwist_central (x : QuantumSLTwo k (A ^ 2)) :
    TensorProduct.lid k _ (map (coTwist A) LinearMap.id (comul x)) =
      TensorProduct.rid k _ (map LinearMap.id (coTwist A) (comul x)) :=
  CoribbonGen.central_of_comul (tLin A) (LinearMap.ext (comul_tLin A))
    (LinearMap.ext (comul_tLin' A)) x

theorem coTwist_mul_apply :
    toConv (coTwist A ∘ₗ LinearMap.mul' k (QuantumSLTwo k (A ^ 2))) =
      toConv (lift (rForm A) ∘ₗ (TensorProduct.comm k _ _).toLinearMap) * toConv (lift (rForm A)) *
        toConv (LinearMap.mul' k k ∘ₗ map (coTwist A) (coTwist A)) :=
  CoribbonGen.mul_apply_of_comul (tLin A) (LinearMap.ext (comul_tLin' A))
    (TensorProduct.ext' (tLin_mul A))

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv

namespace CoribbonGen

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {r : H →ₗ[k] H →ₗ[k] k}

theorem conv_comm_of_central (θ ψ : H →ₗ[k] k)
    (hc : ∀ x, TensorProduct.lid k H (map θ LinearMap.id (comul x)) =
      TensorProduct.rid k H (map LinearMap.id θ (comul x))) :
    toConv θ * toConv ψ = toConv ψ * toConv θ := by
  apply WithConv.ext; apply LinearMap.ext; intro x
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  have h1 : ∀ u : H ⊗[k] H, LinearMap.mul' k k (map θ ψ u) =
      ψ (TensorProduct.lid k H (map θ LinearMap.id u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
  have h2 : ∀ u : H ⊗[k] H, LinearMap.mul' k k (map ψ θ u) =
      ψ (TensorProduct.rid k H (map LinearMap.id θ u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add u u' hu hu' => simp only [map_add, hu, hu']
  exact (h1 _).trans ((congrArg ψ (hc x)).trans (h2 _).symm)

theorem Tw.of_symm_one (hr : HopfAlgebra.IsCoquasitriangular r) :
    (Tw.of hr).symm (1 : Tw r hr) = (1 : H) := rfl

theorem qForm_map_twist (hr : HopfAlgebra.IsCoquasitriangular r) (T : H →ₐ[k] Tw r hr) (x : H) :
    (qForm r).ofConv (map ((Tw.of hr).symm.toLinearMap ∘ₗ T.toLinearMap)
      (((Tw.of hr).symm.toLinearMap ∘ₗ T.toLinearMap) ∘ₗ HopfAlgebra.antipode k) (comul x)) =
      counit (R := k) x := by
  have hA : toConv T.toLinearMap * toConv (T.toLinearMap ∘ₗ HopfAlgebra.antipode k) =
      (1 : WithConv (H →ₗ[k] Tw r hr)) := by
    have e := LinearMap.algHom_comp_convMul_distrib T (toConv (LinearMap.id : H →ₗ[k] H))
      (toConv (HopfAlgebra.antipode k))
    rw [LinearMap.id_mul_antipode] at e
    apply WithConv.ext
    refine e.symm.trans ?_
    ext y
    simp
  have hB := congrArg (fun f : WithConv (H →ₗ[k] Tw r hr) =>
    counit (R := k) ((Tw.of hr).symm (f.ofConv x))) hA
  simp only [LinearMap.convMul_apply, LinearMap.convOne_apply] at hB
  have hC : ∀ u : H ⊗[k] H, counit (R := k) ((Tw.of hr).symm (LinearMap.mul' k (Tw r hr)
      (map T.toLinearMap (T.toLinearMap ∘ₗ HopfAlgebra.antipode k) u))) =
      (qForm r).ofConv (map ((Tw.of hr).symm.toLinearMap ∘ₗ T.toLinearMap)
        (((Tw.of hr).symm.toLinearMap ∘ₗ T.toLinearMap) ∘ₗ HopfAlgebra.antipode k) u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, Tw.mul_def,
        LinearEquiv.symm_apply_apply]
      exact counit_twMul _
    | add u u' hu hu' => simp only [map_add, hu, hu']
  refine (hC _).symm.trans (hB.trans ?_)
  simp [Algebra.algebraMap_eq_smul_one, Tw.of_symm_one]

theorem twist_mul_inv (TL S' : H →ₗ[k] H)
    (hT1 : comul ∘ₗ TL = map TL LinearMap.id ∘ₗ comul)
    (hQ : ∀ x, (qForm r).ofConv (map TL (TL ∘ₗ S') (comul x)) = counit (R := k) x) :
    toConv (counit ∘ₗ TL) *
      toConv (((qForm r).ofConv ∘ₗ map LinearMap.id (TL ∘ₗ S')) ∘ₗ comul) = 1 := by
  apply WithConv.ext; apply LinearMap.ext; intro x
  rw [LinearMap.convMul_apply, LinearMap.convOne_apply]
  have e1 : map (counit ∘ₗ TL) (((qForm r).ofConv ∘ₗ map LinearMap.id (TL ∘ₗ S')) ∘ₗ comul)
      (comul x) = map (counit ∘ₗ TL) ((qForm r).ofConv ∘ₗ map LinearMap.id (TL ∘ₗ S'))
        (TensorProduct.assoc k H H H (comul.rTensor H (comul x))) := by
    rw [Coalgebra.coassoc_apply]
    generalize comul (R := k) x = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
  have key : ∀ u : H ⊗[k] H, LinearMap.mul' k k (map (counit ∘ₗ TL)
      ((qForm r).ofConv ∘ₗ map LinearMap.id (TL ∘ₗ S'))
        (TensorProduct.assoc k H H H (comul.rTensor H u))) =
      (qForm r).ofConv (map TL (TL ∘ₗ S') u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
    | tmul a c =>
      have ha := eq_sum_of_comul_comp' TL hT1 a
      rw [LinearMap.rTensor_tmul, ← (ℛ k a).eq, TensorProduct.map_tmul, ha]
      simp [sum_tmul, map_sum, ← smul_tmul']
  exact (congrArg (LinearMap.mul' k k) e1).trans ((key _).trans ((hQ x).trans (by simp)))

end CoribbonGen

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

theorem coTwist_isUnit : IsUnit (toConv (coTwist A)) := by
  have h := CoribbonGen.twist_mul_inv (r := rForm A) (tLin A) (HopfAlgebra.antipode k)
    (LinearMap.ext (comul_tLin A))
    (fun x => CoribbonGen.qForm_map_twist (rForm_isCoquasitriangular A) (twistHom A) x)
  have hc := CoribbonGen.conv_comm_of_central (coTwist A)
    (((CoribbonGen.qForm (rForm A)).ofConv ∘ₗ
      map LinearMap.id (tLin A ∘ₗ HopfAlgebra.antipode k)) ∘ₗ comul) (coTwist_central A)
  exact ⟨⟨toConv (coTwist A), _, h, hc.symm.trans h⟩, rfl⟩

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

theorem antipode_gen (i j : Fin 2) :
    HopfAlgebra.antipode k (gen i j : QuantumSLTwo k (A ^ 2)) =
      ![![gen 1 1, -((A ^ 2 : kˣ) : k) • gen 0 1],
        ![-(((A ^ 2)⁻¹ : kˣ) : k) • gen 1 0, gen 0 0]] i j := by
  change MulOpposite.unop (antipodeAlgHom (gen i j)) = _
  simp [antipodeAlgHom]

def antiSS : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2) →ₗ[k]
    QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2) :=
  (TensorProduct.comm k _ _).toLinearMap ∘ₗ map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)

theorem antiSS_tmul (x y : QuantumSLTwo k (A ^ 2)) :
    antiSS A (x ⊗ₜ y) = HopfAlgebra.antipode k y ⊗ₜ HopfAlgebra.antipode k x := rfl

theorem antiSS_mul (u v : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2)) :
    antiSS A (u * v) = antiSS A v * antiSS A u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [add_mul, mul_add, map_add, hu, hu']
  | tmul a a' =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [add_mul, mul_add, map_add, hv, hv']
    | tmul b b' => simp [antiSS, HopfAlgebra.antipode_mul_antidistrib]

theorem neg_smul_tmul (c : k) (x y : QuantumSLTwo k (A ^ 2)) :
    ((-c) • x) ⊗ₜ[k] y = -((c • x) ⊗ₜ[k] y) :=
  (congrArg (fun z => z ⊗ₜ[k] y) (neg_smul c x)).trans (neg_tmul (c • x) y)

theorem comul_antipode (x : QuantumSLTwo k (A ^ 2)) :
    comul (R := k) (HopfAlgebra.antipode k x) = antiSS A (comul x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp [antiSS, Bialgebra.comul_one, Algebra.TensorProduct.one_def, HopfAlgebra.antipode_one]
  | grade1 ij =>
    obtain ⟨i, j⟩ := ij
    change comul (R := k) (HopfAlgebra.antipode k (gen i j)) = antiSS A (comul (gen i j))
    rw [comul_gen, map_add, antiSS_tmul, antiSS_tmul]
    fin_cases i <;> fin_cases j <;>
      simp [antipode_gen, comul_gen, smul_add, tmul_smul, smul_tmul', smul_smul, neg_tmul] <;>
      (try simp [← mul_pow]) <;>
      first
      | done
      | (rw [add_comm]; done)
      | (refine Eq.trans ?_ (add_comm _ _)
         congr 1
         exact (neg_smul_tmul A _ _ _).symm)
  | mul a b ha hb =>
    rw [map_mul, HopfAlgebra.antipode_mul_antidistrib, comul_mul', comul_mul', antiSS_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

theorem rForm_mul_inv : toConv (lift (rForm A)) *
    toConv (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id) = 1 := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro h g
  rw [LinearMap.convMul_apply, TensorProduct.comul_tmul]
  refine (inv_right_aux A _ g).trans ?_
  simp [Algebra.algebraMap_eq_smul_one, rForm_one_apply, mul_comm]

theorem rForm_antipode_aux (l g : QuantumSLTwo k (A ^ 2))
    (u : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2)) :
    LinearMap.mul' k k (map (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id)
      (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k))
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (u ⊗ₜ (l ⊗ₜ[k] g)))) =
    LinearMap.mul' k k (map ((rForm A).flip (HopfAlgebra.antipode k g)) ((rForm A).flip l)
      (antiSS A u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antiSS_tmul, mul_comm]
  | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu']

theorem rForm_antipode_aux2 (x : QuantumSLTwo k (A ^ 2))
    (v : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2)) :
    LinearMap.mul' k k (map (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id)
      (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k))
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (comul x ⊗ₜ v))) =
    rForm A (HopfAlgebra.antipode k x)
      (LinearMap.mul' k _ ((HopfAlgebra.antipode k).lTensor _ v)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul l g =>
    rw [rForm_antipode_aux A, ← comul_antipode, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      rForm_apply_mul_right]
  | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']

theorem rForm_antipode_antipode (x y : QuantumSLTwo k (A ^ 2)) :
    rForm A (HopfAlgebra.antipode k x) (HopfAlgebra.antipode k y) = rForm A x y := by
  have h2 : toConv (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id) *
      toConv (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)) = 1 := by
    apply WithConv.ext
    apply TensorProduct.ext'
    intro a b
    rw [LinearMap.convMul_apply, TensorProduct.comul_tmul]
    refine (rForm_antipode_aux2 A a _).trans ?_
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply]
    simp [Algebra.algebraMap_eq_smul_one, rForm_apply_one, mul_comm]
  have h3 : toConv (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)) =
      toConv (lift (rForm A)) := by
    rw [← one_mul (toConv (lift (rForm A) ∘ₗ map (HopfAlgebra.antipode k)
      (HopfAlgebra.antipode k))), ← rForm_mul_inv A, mul_assoc, h2, mul_one]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv h3) (x ⊗ₜ y)

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

theorem qForm_antipode_aux (p q : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2)) :
    LinearMap.mul' k k (map (lift (rForm A) ∘ₗ (TensorProduct.comm k _ _).toLinearMap)
      (lift (rForm A))
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (antiSS A p ⊗ₜ antiSS A q))) =
    LinearMap.mul' k k (map (lift (rForm A) ∘ₗ (TensorProduct.comm k _ _).toLinearMap)
      (lift (rForm A))
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (q ⊗ₜ p))) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p p' hp hp' => simp only [add_tmul, tmul_add, map_add, hp, hp']
  | tmul a a' =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q q' hq hq' => simp only [add_tmul, tmul_add, map_add, hq, hq']
    | tmul b b' => simp [antiSS_tmul, rForm_antipode_antipode, mul_comm]

theorem qForm_antipode (u v : QuantumSLTwo k (A ^ 2)) :
    (CoribbonGen.qForm (rForm A)).ofConv
      (HopfAlgebra.antipode k v ⊗ₜ HopfAlgebra.antipode k u) =
      (CoribbonGen.qForm (rForm A)).ofConv (u ⊗ₜ v) := by
  rw [CoribbonGen.qForm, LinearMap.convMul_apply, LinearMap.convMul_apply,
    TensorProduct.comul_tmul, TensorProduct.comul_tmul, comul_antipode, comul_antipode]
  exact qForm_antipode_aux A _ _

theorem twMul_antipode_aux (p q : QuantumSLTwo k (A ^ 2) ⊗[k] QuantumSLTwo k (A ^ 2)) :
    LinearMap.mul' k _ (map (CoribbonGen.emb (CoribbonGen.qForm (rForm A)) :
        WithConv (_ →ₗ[k] QuantumSLTwo k (A ^ 2))).ofConv (LinearMap.mul' k _)
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (antiSS A q ⊗ₜ antiSS A p))) =
    HopfAlgebra.antipode k (LinearMap.mul' k _ (map (LinearMap.mul' k _)
      (CoribbonGen.emb (CoribbonGen.qForm (rForm A)) :
        WithConv (_ →ₗ[k] QuantumSLTwo k (A ^ 2))).ofConv
      (AlgebraTensorModule.tensorTensorTensorComm k k k k _ _ _ _ (p ⊗ₜ q)))) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p p' hp hp' => simp only [add_tmul, tmul_add, map_add, hp, hp']
  | tmul a a' =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q q' hq hq' => simp only [add_tmul, tmul_add, map_add, hq, hq']
    | tmul b b' =>
      simp [antiSS_tmul, CoribbonGen.emb, qForm_antipode, HopfAlgebra.antipode_mul_antidistrib,
        Algebra.algebraMap_eq_smul_one]

theorem twMul_antipode (u v : QuantumSLTwo k (A ^ 2)) :
    CoribbonGen.twMul (rForm A) (HopfAlgebra.antipode k v ⊗ₜ HopfAlgebra.antipode k u) =
      HopfAlgebra.antipode k (CoribbonGen.twMul (rForm A) (u ⊗ₜ v)) := by
  have h2 : CoribbonGen.twMul (rForm A) (u ⊗ₜ v) =
      (toConv (LinearMap.mul' k (QuantumSLTwo k (A ^ 2))) *
        CoribbonGen.emb (CoribbonGen.qForm (rForm A))).ofConv (u ⊗ₜ v) := by
    rw [CoribbonGen.twMul, CoribbonGen.qForm_comm (rForm_isCoquasitriangular A)]
  rw [h2, CoribbonGen.twMul, LinearMap.convMul_apply, LinearMap.convMul_apply,
    TensorProduct.comul_tmul, TensorProduct.comul_tmul, comul_antipode, comul_antipode]
  exact twMul_antipode_aux A _ _

theorem tLin_antipode (x : QuantumSLTwo k (A ^ 2)) :
    tLin A (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (tLin A x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, tLin_algebraMap, Algebra.algebraMap_eq_smul_one]
    have h1 : tLin A 1 = 1 := by simpa using tLin_algebraMap A 1
    simp [HopfAlgebra.antipode_one, h1]
  | grade1 ij =>
    obtain ⟨i, j⟩ := ij
    change tLin A (HopfAlgebra.antipode k (gen i j)) = HopfAlgebra.antipode k (tLin A (gen i j))
    rw [tLin_gen, map_smul, antipode_gen]
    fin_cases i <;> fin_cases j <;> simp [tLin_gen, smul_smul, mul_comm]
  | mul a b ha hb =>
    rw [map_mul, HopfAlgebra.antipode_mul_antidistrib, tLin_mul, hb, ha, twMul_antipode,
      ← tLin_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem coTwist_antipode : coTwist A ∘ₗ HopfAlgebra.antipode k = coTwist A := by
  apply LinearMap.ext
  intro x
  simp [coTwist, tLin_antipode]

end QSLTwoSkewPairing

open TensorProduct Coalgebra WithConv QuantumSLTwo

namespace QSLTwoSkewPairing

variable {k : Type*} [CommRing k] (A : kˣ)

theorem isCoribbon : HopfAlgebra.IsCoribbon (rForm A) (coTwist A) where
  isCoquasitriangular := rForm_isCoquasitriangular A
  isUnit := coTwist_isUnit A
  central := coTwist_central A
  mul_apply := coTwist_mul_apply A
  antipode_comp := coTwist_antipode A

def coribbonStructure : CoribbonStructure k A where
  toCoRMatrix := coRMatrix A
  coTwist := coTwist A
  isCoribbon := isCoribbon A
  coTwist_gen := coTwist_gen A

theorem isCoribbonLaurent :
    HopfAlgebra.IsCoribbon (k := LaurentPolynomial ℤ) (rForm unitT) (coTwist unitT) :=
  isCoribbon unitT

def coribbonStructureLaurent : CoribbonStructure (LaurentPolynomial ℤ) unitT :=
  coribbonStructure unitT

end QSLTwoSkewPairing

namespace QuantumSLTwoSanity

variable {k : Type*} [CommRing k]

/-- The upper triangular quantum matrix of parameter `q`: the generators go to
`a = diag(1, q)`, `b = E₁₂`, `c = 0` and `d = diag(1, q⁻¹)`. -/
def borelGen (q : kˣ) (ij : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) k :=
  ![![!![1, 0; 0, (q : k)], !![0, 1; 0, 0]], ![0, !![1, 0; 0, ((q⁻¹ : kˣ) : k)]]] ij.1 ij.2

/-- The defining relations of parameter `q` hold for the upper triangular quantum matrix of the
same parameter: there `b a = q a b`, `d b = q b d` and `a d = d a = 1`. -/
theorem rel_borelGen (q : kˣ) (x y : FreeAlgebra k (Fin 2 × Fin 2))
    (h : QuantumSLTwo.Rel k q x y) :
    FreeAlgebra.lift k (borelGen q) x = FreeAlgebra.lift k (borelGen q) y := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  have hq' : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := q.inv_mul
  rcases h with _ | _ | _ | _ | _ | _ | _ <;>
    simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply, borelGen] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hq, hq']

/-- The algebra of parameter `q` acts on `k²` through the upper triangular quantum matrix of the
same parameter: `a = diag(1, q)`, `b = E₁₂`, `c = 0`, `d = diag(1, q⁻¹)`, with `a b = E₁₂` and
`b a = q E₁₂`. -/
theorem exists_algHom_borelGen (q : kˣ) :
    ∃ f : QuantumSLTwo k q →ₐ[k] Matrix (Fin 2) (Fin 2) k, ∀ i j, f (gen i j) = borelGen q (i, j) :=
  ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (borelGen q), rel_borelGen q⟩, fun _ _ =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- The braided algebra of parameter `q` has a two-dimensional representation in which no
generator vanishes and `a` and `d` are not scalar: `a = diag(q⁻¹, q)`,
`b = (1 - q⁻²) E₁₂`, `c = (1 - q⁻²) E₂₁` and `d = diag(q, q - q⁻¹ + q⁻³)`. -/
theorem braided_exists_algHom_matrix (q : kˣ) :
    ∃ f : BraidedQuantumSLTwo k q →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      f (BraidedQuantumSLTwo.gen 0 0) = !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)] ∧
      f (BraidedQuantumSLTwo.gen 0 1) = !![0, 1 - ((q⁻¹ : kˣ) : k) ^ 2; 0, 0] ∧
      f (BraidedQuantumSLTwo.gen 1 0) = !![0, 0; 1 - ((q⁻¹ : kˣ) : k) ^ 2, 0] ∧
      f (BraidedQuantumSLTwo.gen 1 1) =
        !![(q : k), 0; 0, (q : k) - ((q⁻¹ : kˣ) : k) + ((q⁻¹ : kˣ) : k) ^ 3] := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  let g (ij : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) k :=
    ![![!![((q⁻¹ : kˣ) : k), 0; 0, (q : k)], !![0, 1 - ((q⁻¹ : kˣ) : k) ^ 2; 0, 0]],
      ![!![0, 0; 1 - ((q⁻¹ : kˣ) : k) ^ 2, 0],
        !![(q : k), 0; 0, (q : k) - ((q⁻¹ : kˣ) : k) + ((q⁻¹ : kˣ) : k) ^ 3]]] ij.1 ij.2
  have hrel : ∀ ⦃x y : FreeAlgebra k (Fin 2 × Fin 2)⦄, BraidedQuantumSLTwo.Rel k q x y →
      FreeAlgebra.lift k g x = FreeAlgebra.lift k g y := by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_add, map_sub, map_one, FreeAlgebra.lift_ι_apply, g] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals grind
  have hg (i j : Fin 2) : RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hrel⟩
      (BraidedQuantumSLTwo.gen i j) = g (i, j) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  exact ⟨_, hg 0 0, hg 0 1, hg 1 0, hg 1 1⟩

/-- The counit is a left counit for the comultiplication: `(ε ⊗ id) ∘ Δ` is the canonical
identification `x ↦ 1 ⊗ x`. -/
theorem map_counitAlgHom_comp_comulAlgHom (q : kˣ) :
    (Algebra.TensorProduct.map (QuantumSLTwo.counitAlgHom : QuantumSLTwo k q →ₐ[k] k)
      (AlgHom.id k (QuantumSLTwo k q))).comp QuantumSLTwo.comulAlgHom =
      (Algebra.TensorProduct.lid k (QuantumSLTwo k q)).symm := by
  ext ⟨i, j⟩
  fin_cases i <;> simp [comulAlgHom, counitAlgHom]

/-- The comultiplication is matrix comultiplication, `Δ(b) = a ⊗ b + b ⊗ d`, with the tensor
factors in this order. -/
theorem comulAlgHom_gen_zero_one (q : kˣ) :
    QuantumSLTwo.comulAlgHom (gen 0 1 : QuantumSLTwo k q) =
      gen 0 0 ⊗ₜ gen 0 1 + gen 0 1 ⊗ₜ gen 1 1 := by
  simp [comulAlgHom]

/-- The comultiplication is dual to matrix multiplication, in this order: for two characters
`f` and `g` of the algebra, the values of the convolution `(f ⊗ g) ∘ Δ` on the generators form
the product of the matrix of values of `f` by that of `g`.  For `q = 1` the characters are the
points of `SL₂`, and this is their group law. -/
theorem productMap_comp_comulAlgHom_gen (q : kˣ) (f g : QuantumSLTwo k q →ₐ[k] k) :
    (Matrix.of fun i j =>
        Algebra.TensorProduct.productMap f g (QuantumSLTwo.comulAlgHom (gen i j))) =
      (Matrix.of fun i j => f (gen i j)) * Matrix.of fun i j => g (gen i j) := by
  ext i j
  simp [comulAlgHom, Matrix.mul_apply, Fin.sum_univ_two]

/-- The counit on the generators: `ε(a) = ε(d) = 1` and `ε(b) = ε(c) = 0`. -/
theorem counitAlgHom_gen (q : kˣ) (i j : Fin 2) :
    QuantumSLTwo.counitAlgHom (gen i j : QuantumSLTwo k q) = if i = j then 1 else 0 := by
  simp [counitAlgHom]

/-- The `q`-difference operators on the functions `ℤ → k`: `a` is the shift
`(a f)(n) = f(n - 1)`, `b` and `c` are both the multiplication by `qⁿ`, and `d` is
`(d f)(n) = (1 + q · q²ⁿ) f(n + 1)`.  Here `b c` is the multiplication by `q²ⁿ`. -/
def qDiffGen (q : kˣ) (ij : Fin 2 × Fin 2) : Module.End k (ℤ → k) :=
  ![![LinearMap.funLeft k k fun n : ℤ => n - 1,
      LinearMap.pi fun n : ℤ => ((q ^ n : kˣ) : k) • LinearMap.proj n],
    ![LinearMap.pi fun n : ℤ => ((q ^ n : kˣ) : k) • LinearMap.proj n,
      LinearMap.pi fun n : ℤ => (1 + (q : k) * ((q ^ n : kˣ) : k) ^ 2) • LinearMap.proj (n + 1)]]
    ij.1 ij.2

/-- The defining relations of parameter `q` hold for the `q`-difference operators of the same
parameter.  There `b c ≠ 0`, and `a d` and `d a` are the multiplications by `1 + q⁻¹ · q²ⁿ` and
by `1 + q · q²ⁿ`, so the coefficients of `b c` in the last two relations are both seen. -/
theorem rel_qDiffGen (q : kˣ) (x y : FreeAlgebra k (Fin 2 × Fin 2))
    (h : QuantumSLTwo.Rel k q x y) :
    FreeAlgebra.lift k (qDiffGen q) x = FreeAlgebra.lift k (qDiffGen q) y := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  rcases h with _ | _ | _ | _ | _ | _ | _ <;>
    simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply, qDiffGen] <;>
    ext f n <;>
    simp [LinearMap.funLeft_apply, zpow_sub_one, zpow_add_one] <;>
    grind

/-- The algebra of parameter `q` acts on the functions `ℤ → k` by the `q`-difference operators
of the same parameter. -/
theorem exists_algHom_qDiffGen (q : kˣ) :
    ∃ f : QuantumSLTwo k q →ₐ[k] Module.End k (ℤ → k), ∀ i j, f (gen i j) = qDiffGen q (i, j) :=
  ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (qDiffGen q), rel_qDiffGen q⟩, fun _ _ =>
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

/-- Over a nontrivial ring the product `b c` is not zero in the algebra: it acts on the constant
function `1` as the function `n ↦ q²ⁿ`, whose value at `0` is `1`. -/
theorem gen_zero_one_mul_gen_one_zero_ne_zero [Nontrivial k] (q : kˣ) :
    (gen 0 1 * gen 1 0 : QuantumSLTwo k q) ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_algHom_qDiffGen q
  intro h
  have h1 := congrArg (fun x => f x (fun _ => 1) 0) h
  simp [hf, qDiffGen] at h1

/-- For `q = 2` over `ℚ` the generators `a` and `d` do not commute: on the constant function `1`
the product `a d` takes the value `1 + q⁻¹ = 3/2` at `0`, and `d a` the value `1 + q = 3`. -/
theorem gen_zero_zero_mul_gen_one_one_ne :
    (gen 0 0 * gen 1 1 : QuantumSLTwo ℚ (Units.mk0 2 two_ne_zero)) ≠ gen 1 1 * gen 0 0 := by
  obtain ⟨f, hf⟩ := exists_algHom_qDiffGen (k := ℚ) (Units.mk0 2 two_ne_zero)
  intro h
  have h1 := congrArg (fun x => f x (fun _ => 1) 0) h
  simp [hf, qDiffGen, LinearMap.funLeft_apply] at h1
  norm_num at h1

end QuantumSLTwoSanity
