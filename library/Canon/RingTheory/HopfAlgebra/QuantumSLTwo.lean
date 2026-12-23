import Canon.RingTheory.Coalgebra.Comodule.Braiding
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Module


noncomputable section

open TensorProduct Coalgebra

universe u

variable (k : Type u) [CommRing k]

namespace QuantumSLTwo

inductive Rel (q : kˣ) : FreeAlgebra k (Fin 2 × Fin 2) → FreeAlgebra k (Fin 2 × Fin 2) → Prop
  | ba : Rel q (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (0, 0))
      ((q : k) • (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (0, 1)))
  | ca : Rel q (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (0, 0))
      ((q : k) • (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (1, 0)))
  | db : Rel q (FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (0, 1))
      ((q : k) • (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 1)))
  | dc : Rel q (FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (1, 0))
      ((q : k) • (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (1, 1)))
  | cb : Rel q (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (0, 1))
      (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 0))
  | ad : Rel q (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (1, 1))
      (1 + ((q⁻¹ : kˣ) : k) • (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 0)))
  | da : Rel q (FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (0, 0))
      (1 + (q : k) • (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 0)))

end QuantumSLTwo

abbrev QuantumSLTwo (q : kˣ) : Type u := RingQuot (QuantumSLTwo.Rel k q)

namespace QuantumSLTwo

variable {k} {q : kˣ}

abbrev gen (i j : Fin 2) : QuantumSLTwo k q :=
  RingQuot.mkAlgHom k (Rel k q) (FreeAlgebra.ι k (i, j))

set_option hygiene false in
local macro "qsl_rels" : tactic => `(tactic| (
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  have rba : (gen 0 1 : QuantumSLTwo k q) * gen 0 0 = (q : k) • (gen 0 0 * gen 0 1) := by
    simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ba (k := k) (q := q))
  have rca : (gen 1 0 : QuantumSLTwo k q) * gen 0 0 = (q : k) • (gen 0 0 * gen 1 0) := by
    simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ca (k := k) (q := q))
  have rdb : (gen 1 1 : QuantumSLTwo k q) * gen 0 1 = (q : k) • (gen 0 1 * gen 1 1) := by
    simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.db (k := k) (q := q))
  have rdc : (gen 1 1 : QuantumSLTwo k q) * gen 1 0 = (q : k) • (gen 1 0 * gen 1 1) := by
    simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.dc (k := k) (q := q))
  have rcb : (gen 1 0 : QuantumSLTwo k q) * gen 0 1 = gen 0 1 * gen 1 0 := by
    simpa only [map_mul] using RingQuot.mkAlgHom_rel k (Rel.cb (k := k) (q := q))
  have rad : (gen 0 0 : QuantumSLTwo k q) * gen 1 1 =
      1 + ((q⁻¹ : kˣ) : k) • (gen 0 1 * gen 1 0) := by
    simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel k (Rel.ad (k := k) (q := q))
  have rda : (gen 1 1 : QuantumSLTwo k q) * gen 0 0 = 1 + (q : k) • (gen 0 1 * gen 1 0) := by
    simpa only [map_mul, map_smul, map_add, map_one] using
      RingQuot.mkAlgHom_rel k (Rel.da (k := k) (q := q))))

def comulAlgHom : QuantumSLTwo k q →ₐ[k] QuantumSLTwo k q ⊗[k] QuantumSLTwo k q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij =>
      gen ij.1 0 ⊗ₜ gen 0 ij.2 + gen ij.1 1 ⊗ₜ gen 1 ij.2, by
    qsl_rels
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, rba, rca, rdb, rdc, rcb, rad, rda, tmul_add, add_tmul,
        tmul_smul, ← smul_tmul', smul_add, Algebra.TensorProduct.one_def] <;>
      match_scalars <;> grind⟩

def counitAlgHom : QuantumSLTwo k q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => if ij.1 = ij.2 then 1 else 0, by
    rintro _ _ ⟨⟩ <;> simp⟩

def antipodeAlgHom : QuantumSLTwo k q →ₐ[k] (QuantumSLTwo k q)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => MulOpposite.op
      (![![gen 1 1, -(q : k) • gen 0 1], ![-((q⁻¹ : kˣ) : k) • gen 1 0, gen 0 0]] ij.1 ij.2), by
    qsl_rels
    rintro _ _ ⟨⟩ <;> apply MulOpposite.unop_injective <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_fin_one, map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, MulOpposite.op_smul, MulOpposite.unop_smul,
        MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_add, MulOpposite.unop_one,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_right_inj,
        rba, rca, rdb, rdc, rcb, rad, rda] <;> match_scalars <;> grind⟩

instance : Bialgebra k (QuantumSLTwo k q) :=
  Bialgebra.ofAlgHom comulAlgHom counitAlgHom
    (by
      ext ⟨i, j⟩
      simp only [comulAlgHom, Fin.isValue, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
        Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, map_add,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, add_tmul,
        Algebra.TensorProduct.assoc_tmul, tmul_add]
      abel)
    (by ext ⟨i, j⟩; fin_cases i <;> simp [comulAlgHom, counitAlgHom])
    (by ext ⟨i, j⟩; fin_cases j <;> simp [comulAlgHom, counitAlgHom])

instance : HopfAlgebra k (QuantumSLTwo k q) where
  antipode := (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ antipodeAlgHom.toLinearMap
  mul_antipode_rTensor_comul := by
    qsl_rels
    set S : QuantumSLTwo k q →ₗ[k] QuantumSLTwo k q :=
      (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ antipodeAlgHom.toLinearMap with hS
    have hSm (x y : QuantumSLTwo k q) : S (x * y) = S y * S x := by simp [hS]
    let m (z : QuantumSLTwo k q) := LinearMap.mul' k _ ∘ₗ map (LinearMap.mulRight k z ∘ₗ S) .id
    have hm (z a b : QuantumSLTwo k q) : m z (a ⊗ₜ b) = S a * z * b := by simp [m]
    have key (u v : QuantumSLTwo k q ⊗[k] QuantumSLTwo k q) : m 1 (u * v) = m (m 1 u) v := by
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => induction u using TensorProduct.induction_on with
        | zero => simp [hm]
        | tmul c d => simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, hSm, mul_one, mul_assoc]
        | add u u' hu hu' => simp only [add_mul, map_add, hu, hu', hm, mul_add]
      | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']
    have hsc (c : k) (w : QuantumSLTwo k q ⊗[k] QuantumSLTwo k q) :
        m (algebraMap k _ c) w = c • m 1 w := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
      | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
    have P (x : QuantumSLTwo k q) : m 1 (comulAlgHom x) = algebraMap k _ (counitAlgHom x) := by
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
      induction y using FreeAlgebra.induction with
      | grade0 r => simp [hm, hS, Algebra.TensorProduct.algebraMap_apply]
      | grade1 ij =>
        obtain ⟨i, j⟩ := ij
        fin_cases i <;> fin_cases j <;>
          simp only [hm, hS, comulAlgHom, counitAlgHom, antipodeAlgHom, Fin.isValue, Fin.zero_eta,
            Fin.mk_one, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, map_add,
            map_one, map_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val',
            Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.coe_comp,
            LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm, AlgHom.coe_toLinearMap,
            Function.comp_apply, MulOpposite.unop_op, MulOpposite.op_smul, MulOpposite.unop_smul,
            Algebra.smul_mul_assoc, mul_one, ↓reduceIte, zero_ne_one, one_ne_zero,
            rca, rcb, rda, rdb, rad] <;>
          match_scalars <;> grind
      | mul a b ha hb => simp only [map_mul]; rw [key, ha, hsc, hb, Algebra.smul_def]
      | add a b ha hb => simp only [map_add, ha, hb]
    have hF (w : QuantumSLTwo k q ⊗[k] QuantumSLTwo k q) :
        LinearMap.mul' k _ (S.rTensor _ w) = m 1 w := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hm]
      | add w w' hw hw' => simp only [map_add, hw, hw']
    exact LinearMap.ext fun x => (hF _).trans (P x)
  mul_antipode_lTensor_comul := by
    qsl_rels
    set S : QuantumSLTwo k q →ₗ[k] QuantumSLTwo k q :=
      (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ antipodeAlgHom.toLinearMap with hS
    have hSm (x y : QuantumSLTwo k q) : S (x * y) = S y * S x := by simp [hS]
    let m (z : QuantumSLTwo k q) := LinearMap.mul' k _ ∘ₗ map (LinearMap.mulRight k z) S
    have hm (z a b : QuantumSLTwo k q) : m z (a ⊗ₜ b) = a * z * S b := by simp [m]
    have key (u v : QuantumSLTwo k q ⊗[k] QuantumSLTwo k q) : m 1 (u * v) = m (m 1 v) u := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => induction v using TensorProduct.induction_on with
        | zero => simp [hm]
        | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, hSm, mul_one, mul_assoc]
        | add v v' hv hv' => simp only [mul_add, map_add, hv, hv', hm, add_mul]
      | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']
    have hsc (c : k) (w : QuantumSLTwo k q ⊗[k] QuantumSLTwo k q) :
        m (algebraMap k _ c) w = c • m 1 w := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
      | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
    have P (x : QuantumSLTwo k q) : m 1 (comulAlgHom x) = algebraMap k _ (counitAlgHom x) := by
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
      induction y using FreeAlgebra.induction with
      | grade0 r => simp [hm, hS, Algebra.TensorProduct.algebraMap_apply]
      | grade1 ij =>
        obtain ⟨i, j⟩ := ij
        fin_cases i <;> fin_cases j <;>
          simp only [hm, hS, comulAlgHom, counitAlgHom, antipodeAlgHom, Fin.isValue, Fin.zero_eta,
            Fin.mk_one, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, map_add,
            map_one, map_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val',
            Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.coe_comp,
            LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm, AlgHom.coe_toLinearMap,
            Function.comp_apply, MulOpposite.unop_op, MulOpposite.op_smul, MulOpposite.unop_smul,
            Algebra.mul_smul_comm, mul_one, ↓reduceIte, zero_ne_one, one_ne_zero,
            rba, rcb, rad, rdc, rda] <;>
          match_scalars <;> grind
      | mul a b ha hb =>
        simp only [map_mul]; rw [key, hb, hsc, ha, Algebra.smul_def]; exact Algebra.commutes _ _
      | add a b ha hb => simp only [map_add, ha, hb]
    have hF (w : QuantumSLTwo k q ⊗[k] QuantumSLTwo k q) :
        LinearMap.mul' k _ (S.lTensor _ w) = m 1 w := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hm]
      | add w w' hw hw' => simp only [map_add, hw, hw']
    exact LinearMap.ext fun x => (hF _).trans (P x)

def rMatrix (A : kˣ) (kl ij : Fin 2 × Fin 2) : k :=
  if kl = ij ∧ kl.1 = kl.2 then A else if kl.1 ≠ kl.2 ∧ kl = ij.swap then ↑A⁻¹
  else if kl = (1, 0) ∧ ij = (1, 0) then ↑A - ↑(A⁻¹ ^ 3) else 0

structure CoRMatrix (A : kˣ) where
  r : QuantumSLTwo k (A ^ 2) →ₗ[k] QuantumSLTwo k (A ^ 2) →ₗ[k] k
  isCoquasitriangular : HopfAlgebra.IsCoquasitriangular r
  apply_gen (i j l m : Fin 2) : r (gen i j) (gen l m) = rMatrix A (j, m) (l, i)

end QuantumSLTwo

namespace HopfAlgebra

variable {k} {H : Type*} [Ring H] [HopfAlgebra k H]

def IsCoquasitriangular.inv {r : H →ₗ[k] H →ₗ[k] k} (hr : IsCoquasitriangular r) :
    H →ₗ[k] H →ₗ[k] k :=
  TensorProduct.curry (↑hr.isUnit.unit⁻¹ : WithConv (H ⊗[k] H →ₗ[k] k)).ofConv

structure IsCoribbon (r : H →ₗ[k] H →ₗ[k] k) (θ : H →ₗ[k] k) : Prop where
  isCoquasitriangular : IsCoquasitriangular r
  isUnit : IsUnit (WithConv.toConv θ)
  central (x : H) : TensorProduct.lid k H (map θ LinearMap.id (comul x)) =
    TensorProduct.rid k H (map LinearMap.id θ (comul x))
  mul_apply : WithConv.toConv (θ ∘ₗ LinearMap.mul' k H) =
    WithConv.toConv (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap) *
    WithConv.toConv (lift r) * WithConv.toConv (LinearMap.mul' k k ∘ₗ map θ θ)
  antipode_comp : θ ∘ₗ antipode k = θ

def sandwichComul (μ : H ⊗[k] H →ₗ[k] H) : H →ₗ[k] H ⊗[k] H :=
  μ.lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
    (TensorProduct.comm k H H).toLinearMap.rTensor H ∘ₗ
    (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ comul.lTensor H ∘ₗ comul

def transmutedMul (r : H →ₗ[k] H →ₗ[k] k) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ map (LinearMap.mul' k H) (lift r) ∘ₗ
    (tensorTensorTensorComm k H H H H).toLinearMap ∘ₗ
    map (sandwichComul (LinearMap.mul' k H ∘ₗ map (antipode k) .id))
      ((antipode k).lTensor H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ comul)

def transmutedAntipode (r : H →ₗ[k] H →ₗ[k] k) : H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ map (antipode k) (lift r) ∘ₗ
    (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (sandwichComul (LinearMap.mul' k H ∘ₗ
      (TensorProduct.comm k H H).toLinearMap ∘ₗ
        map (antipode k) (antipode k ∘ₗ antipode k))).rTensor H ∘ₗ
    comul

end HopfAlgebra

namespace QuantumSLTwo

structure CoribbonStructure (A : kˣ) extends CoRMatrix A where
  coTwist : QuantumSLTwo k (A ^ 2) →ₗ[k] k
  isCoribbon : HopfAlgebra.IsCoribbon r coTwist
  coTwist_gen (i j : Fin 2) : coTwist (gen i j) = if i = j then -(A : k) ^ 3 else 0

structure Frobenius (q : kˣ) (N : ℕ) where
  toAlgHom : QuantumSLTwo k 1 →ₐ[k] QuantumSLTwo k q
  map_gen (i j : Fin 2) : toAlgHom (gen i j) = gen i j ^ N

structure CentralFrobenius (q : kˣ) (N : ℕ) extends Frobenius k q N where
  isPrimitiveRoot : IsPrimitiveRoot (q : k) N
  odd : Odd N

end QuantumSLTwo

namespace BraidedQuantumSLTwo

inductive Rel (q : kˣ) : FreeAlgebra k (Fin 2 × Fin 2) → FreeAlgebra k (Fin 2 × Fin 2) → Prop
  | ba : Rel q (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (0, 0))
      ((q : k) ^ 2 • (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (0, 1)))
  | ca : Rel q (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (0, 0))
      (((q⁻¹ : kˣ) : k) ^ 2 • (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (1, 0)))
  | da : Rel q (FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (0, 0))
      (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (1, 1))
  | bc : Rel q (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 0))
      (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (0, 1) + (1 - ((q⁻¹ : kˣ) : k) ^ 2) •
        (FreeAlgebra.ι k (0, 0) * (FreeAlgebra.ι k (1, 1) - FreeAlgebra.ι k (0, 0))))
  | db : Rel q (FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (0, 1))
      (FreeAlgebra.ι k (0, 1) * FreeAlgebra.ι k (1, 1) + (1 - ((q⁻¹ : kˣ) : k) ^ 2) •
        (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (0, 1)))
  | cd : Rel q (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (1, 1))
      (FreeAlgebra.ι k (1, 1) * FreeAlgebra.ι k (1, 0) + (1 - ((q⁻¹ : kˣ) : k) ^ 2) •
        (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (0, 0)))
  | det : Rel q (FreeAlgebra.ι k (0, 0) * FreeAlgebra.ι k (1, 1) -
      (q : k) ^ 2 • (FreeAlgebra.ι k (1, 0) * FreeAlgebra.ι k (0, 1))) 1

end BraidedQuantumSLTwo

abbrev BraidedQuantumSLTwo (q : kˣ) : Type u := RingQuot (BraidedQuantumSLTwo.Rel k q)

abbrev BraidedQuantumSLTwo.gen {k : Type u} [CommRing k] {q : kˣ} (i j : Fin 2) :
    BraidedQuantumSLTwo k q :=
  RingQuot.mkAlgHom k (BraidedQuantumSLTwo.Rel k q) (FreeAlgebra.ι k (i, j))

structure BraidedQuantumSLTwo.Transmutation {k : Type u} [CommRing k] (A : kˣ)
    (R : QuantumSLTwo.CoRMatrix A) where
  ψ : QuantumSLTwo k (A ^ 2) ≃ₗ[k] BraidedQuantumSLTwo k (A ^ 2)
  map_one : ψ 1 = 1
  map_gen (i j : Fin 2) : ψ (QuantumSLTwo.gen i j) = BraidedQuantumSLTwo.gen i j
  map_mul (x y : QuantumSLTwo k (A ^ 2)) :
    ψ (HopfAlgebra.transmutedMul R.r (x ⊗ₜ y)) = ψ x * ψ y

namespace LeftComodule

variable {k} {H : Type*} [AddCommGroup H] [Module k H] [Coalgebra k H]

variable {V W : Type*} [Ring V] [Algebra k V] [Ring W] [Algebra k W]

def cobraidedMul (r : H →ₗ[k] H →ₗ[k] k) (ρV : LeftComodule k H V) (ρW : LeftComodule k H W) :
    (V ⊗[k] W) ⊗[k] (V ⊗[k] W) →ₗ[k] V ⊗[k] W :=
  map (LinearMap.mul' k V) (LinearMap.mul' k W) ∘ₗ
    (TensorProduct.assoc k V V (W ⊗[k] W)).symm.toLinearMap ∘ₗ
    ((TensorProduct.assoc k V W W).toLinearMap ∘ₗ (braiding r ρW ρV).rTensor W ∘ₗ
      (TensorProduct.assoc k W V W).symm.toLinearMap).lTensor V ∘ₗ
    (TensorProduct.assoc k V W (V ⊗[k] W)).toLinearMap

end LeftComodule

namespace LeftComodule

variable {k} {H A : Type*} [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]

def fusionMul {r : H →ₗ[k] H →ₗ[k] k} (_hr : HopfAlgebra.IsCoquasitriangular r)
    (ρ : LeftComodule k (H ⊗[k] H) A) : A ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ
    map (lift r ∘ₗ (TensorProduct.comm k H H).toLinearMap) (LinearMap.mul' k A) ∘ₗ
    (tensorTensorTensorComm k H A H A).toLinearMap ∘ₗ
    map (((TensorProduct.lid k H).toLinearMap ∘ₗ counit.rTensor H).rTensor A ∘ₗ ρ.coact)
      (((TensorProduct.rid k H).toLinearMap ∘ₗ counit.lTensor H).rTensor A ∘ₗ ρ.coact)

def fusionCoact (ρ : LeftComodule k (H ⊗[k] H) A) : A →ₗ[k] H ⊗[k] A :=
  (LinearMap.mul' k H).rTensor A ∘ₗ ρ.coact

end LeftComodule
