import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Opposite

/-!
# The images of the generators under comultiplication, counit and antipode

The elements `E i ⊗ K i + 1 ⊗ E i`, `F i ⊗ 1 + K i⁻¹ ⊗ F i`, `K γ ⊗ K γ` of the tensor square, the
scalars `0`, `0`, `1` and the elements `-E i K i⁻¹`, `-K i F i`, `K (-γ)` of the opposite algebra
all satisfy the defining relations of the quantum group, for every value of the parameter.
-/

open TensorProduct MulOpposite

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

lemma d_mul_coroot_root (i j : I) :
    (D.d j : ℤ) * R.coroot j (R.root i) = (D.d i : ℤ) * D.a i j := by
  rw [R.coroot_root, D.symmetrizable i j]

lemma unit_pow_zpow (i : I) (n : ℤ) : (q ^ D.d i) ^ n = q ^ ((D.d i : ℤ) * n) := by
  rw [zpow_mul, zpow_natCast]

lemma K_neg_root_mul_E (i j : I) : (K (-R.root i) : QuantumGroup R q) * E j =
    (((q ^ D.d i) ^ (-D.a i j) : kˣ) : k) • (E j * K (-R.root i)) := by
  rw [K_mul_E, map_neg, mul_neg, d_mul_coroot_root, unit_pow_zpow, mul_neg]

lemma K_neg_root_mul_F (i j : I) : (K (-R.root i) : QuantumGroup R q) * F j =
    (((q ^ D.d i) ^ D.a i j : kˣ) : k) • (F j * K (-R.root i)) := by
  rw [K_mul_F, map_neg, mul_neg, neg_neg, d_mul_coroot_root, unit_pow_zpow]

lemma Ki_mul_K_neg (i : I) : (Ki i : QuantumGroup R q) * K (-R.root i) = 1 := K_mul_K_neg _

lemma K_neg_mul_Ki (i : I) : (K (-R.root i) : QuantumGroup R q) * Ki i = 1 := K_neg_mul_K _

/-- The elements prescribed for the comultiplication satisfy the defining relations. -/
theorem comul_rel ⦃a b : QuantumGroup R q ⊗[k] QuantumGroup R q⦄
    (h : R.QuantumGroupRel q (fun i => (E i : QuantumGroup R q) ⊗ₜ[k] Ki i + 1 ⊗ₜ[k] E i)
      (fun i => (F i : QuantumGroup R q) ⊗ₜ[k] 1 + K (-R.root i) ⊗ₜ[k] F i)
      (fun γ => (K γ : QuantumGroup R q) ⊗ₜ[k] K γ) a b) : a = b := by
  cases h with
  | K_zero => simp [Algebra.TensorProduct.one_def]
  | K_add γ δ => simp [K_mul_K]
  | K_mul_E γ i =>
    rw [mul_add, add_mul, smul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_E, Ki_eq, K_comm γ,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | K_mul_F γ i =>
    rw [mul_add, add_mul, smul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_F, K_comm γ,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  | E_mul_F_self i =>
    have h₁ : ((E i : QuantumGroup R q) * K (-R.root i)) ⊗ₜ[k] ((Ki i : QuantumGroup R q) * F i) =
        (K (-R.root i) * E i : QuantumGroup R q) ⊗ₜ[k] ((F i : QuantumGroup R q) * Ki i) := by
      rw [Ki_mul_F, K_neg_root_mul_E, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have he := E_mul_F_self (R := R) (q := q) i
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [h₁]
    simp only [sub_eq_iff_eq_add.1 he, add_tmul, tmul_add, smul_sub, tmul_sub, sub_tmul,
      ← TensorProduct.smul_tmul', tmul_smul, Ki_eq]
    module
  | E_mul_F_ne i j hij =>
    have h₁ : ((E i : QuantumGroup R q) * K (-R.root j)) ⊗ₜ[k] ((Ki i : QuantumGroup R q) * F j) =
        (K (-R.root j) * E i : QuantumGroup R q) ⊗ₜ[k] ((F j : QuantumGroup R q) * Ki i) := by
      rw [Ki_mul_F, K_neg_root_mul_E, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      rw [unit_pow_zpow, unit_pow_zpow, mul_neg, mul_neg, D.symmetrizable i j]
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h₁,
      E_mul_F_of_ne hij]
    abel
  | serre_E i j hij =>
    have hl : D.quantumSerre q (fun l => (1 : QuantumGroup R q) ⊗ₜ[k] (E l : QuantumGroup R q)) i j
        = 0 := by
      have := D.map_quantumSerre q
        (Algebra.TensorProduct.includeRight (R := k) (A := QuantumGroup R q))
            (E (R := R) (q := q)) i j
      simpa [quantumSerre_E hij] using this.symm
    have hc : D.quantumSerre q (fun l => (E l : QuantumGroup R q) ⊗ₜ[k] (Ki l : QuantumGroup R q))
        i j = 0 := by
      have e : (fun l => (E l : QuantumGroup R q) ⊗ₜ[k] (Ki l : QuantumGroup R q)) = fun l =>
          (E l : QuantumGroup R q) ⊗ₜ[k] (1 : QuantumGroup R q) *
            (1 : QuantumGroup R q) ⊗ₜ[k] (Ki l : QuantumGroup R q) := by simp
      obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q
        (fun l => (E l : QuantumGroup R q) ⊗ₜ[k] (1 : QuantumGroup R q))
        (fun l => (1 : QuantumGroup R q) ⊗ₜ[k] (Ki l : QuantumGroup R q)) i j (u := 1) (w := 1)
        (by simp) (by simp) (by simp) (by simp [Ki_eq, K_mul_K, add_comm])
      have := D.map_quantumSerre q
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := QuantumGroup R q)
          (B := QuantumGroup R q)) (E (R := R) (q := q)) i j
      simp only [Algebra.TensorProduct.includeLeft_apply, quantumSerre_E hij, zero_tmul] at this
      rw [e, hz, ← this, zero_mul, smul_zero]
    rw [D.quantumSerre_add q _ _ hij, hc, hl, add_zero]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, Ki_mul_E, D.a_self]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, Ki_mul_E]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, Ki_mul_E, unit_pow_zpow, D.symmetrizable i j]
  | serre_F i j hij =>
    have hl : D.quantumSerre q (fun l => (F l : QuantumGroup R q) ⊗ₜ[k] (1 : QuantumGroup R q)) i j
        = 0 := by
      have := D.map_quantumSerre q
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := QuantumGroup R q)
          (B := QuantumGroup R q)) (F (R := R) (q := q)) i j
      simpa [quantumSerre_F hij] using this.symm
    have hc : D.quantumSerre q
        (fun l => (K (-R.root l) : QuantumGroup R q) ⊗ₜ[k] (F l : QuantumGroup R q)) i j = 0 := by
      have e : (fun l => (K (-R.root l) : QuantumGroup R q) ⊗ₜ[k] (F l : QuantumGroup R q)) =
          fun l => (1 : QuantumGroup R q) ⊗ₜ[k] (F l : QuantumGroup R q) *
            (K (-R.root l) : QuantumGroup R q) ⊗ₜ[k] (1 : QuantumGroup R q) := by simp
      obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q
        (fun l => (1 : QuantumGroup R q) ⊗ₜ[k] (F l : QuantumGroup R q))
        (fun l => (K (-R.root l) : QuantumGroup R q) ⊗ₜ[k] (1 : QuantumGroup R q))
        i j (u := 1) (w := 1) (by simp) (by simp) (by simp) (by simp [K_mul_K, add_comm])
      have := D.map_quantumSerre q
        (Algebra.TensorProduct.includeRight (R := k) (A := QuantumGroup R q))
            (F (R := R) (q := q)) i j
      simp only [Algebra.TensorProduct.includeRight_apply, quantumSerre_F hij, tmul_zero] at this
      rw [e, hz, ← this, zero_mul, smul_zero]
    simp only [add_comm ((F _ : QuantumGroup R q) ⊗ₜ[k] (1 : QuantumGroup R q))]
    rw [D.quantumSerre_add q _ _ hij, hc, hl, add_zero]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, K_neg_root_mul_F, D.a_self,
        ← TensorProduct.smul_tmul']
    · simp [Algebra.TensorProduct.tmul_mul_tmul, K_neg_root_mul_F, ← TensorProduct.smul_tmul']
    · simp [Algebra.TensorProduct.tmul_mul_tmul, K_neg_root_mul_F, ← TensorProduct.smul_tmul',
        unit_pow_zpow, D.symmetrizable i j]

/-- The scalars prescribed for the counit satisfy the defining relations. -/
theorem counit_rel ⦃a b : k⦄
    (h : R.QuantumGroupRel q (fun _ => 0) (fun _ => 0) (fun _ => 1) a b) : a = b := by
  cases h <;> simp [CartanDatum.quantumSerre]

/-- Generators twisted by commuting group-like factors satisfy the Serre relation in the opposite
algebra. -/
lemma serre_op_mul {x c : I → QuantumGroup R q} {i j : I} {u w : k}
    (hx : D.quantumSerre q x i j = 0)
    (hii : c i * x i = u • (x i * c i)) (hij : c i * x j = w • (x j * c i))
    (hji : c j * x i = w • (x i * c j)) (hcc : c i * c j = c j * c i) :
    D.quantumSerre q (fun l => op (x l * c l)) i j = 0 := by
  obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q x c i j hii hij hji hcc
  rw [D.quantumSerre_op, hz, hx]
  simp

/-- The elements prescribed for the antipode satisfy the defining relations in the opposite
algebra. -/
theorem antipode_rel ⦃a b : (QuantumGroup R q)ᵐᵒᵖ⦄
    (h : R.QuantumGroupRel q (fun i => op (-((E i : QuantumGroup R q) * K (-R.root i))))
      (fun i => op (-((Ki i : QuantumGroup R q) * F i)))
      (fun γ => op (K (-γ) : QuantumGroup R q)) a b) : a = b := by
  cases h with
  | K_zero => simp
  | K_add γ δ => simp [← op_mul, K_mul_K, add_comm]
  | K_mul_E γ i =>
    simp only [← op_mul, ← op_smul, op_inj, neg_mul, mul_neg, smul_neg, neg_inj]
    rw [← mul_assoc, K_mul_E, smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
      mul_assoc (E i) (K (-R.root i)) (K (-γ)), K_comm, ← mul_assoc]
    simp
  | K_mul_F γ i =>
    simp only [← op_mul, ← op_smul, op_inj, neg_mul, mul_neg, smul_neg, neg_inj]
    simp only [Ki_eq, mul_assoc]
    rw [← mul_assoc (K (-γ)), K_comm (-γ), mul_assoc, K_mul_F (-γ), mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add]
    simp
  | E_mul_F_self i =>
    simp only [← op_mul, ← op_sub, ← op_smul, op_inj, mul_neg, neg_mul, neg_neg]
    have h₁ : (Ki i : QuantumGroup R q) * F i * (E i * K (-R.root i)) = F i * E i := by
      rw [mul_assoc, ← mul_assoc (Ki i), Ki_mul_F, smul_mul_assoc, mul_assoc,
        ← mul_assoc (Ki i) (E i), Ki_mul_E, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
        mul_assoc (E i), Ki_mul_K_neg, mul_one]
    have h₂ : (E i : QuantumGroup R q) * K (-R.root i) * (Ki i * F i) = E i * F i := by
      rw [mul_assoc, ← mul_assoc (K (-R.root i)), K_neg_mul_Ki, one_mul]
    rw [h₁, h₂, ← neg_sub, E_mul_F_self, ← smul_neg, neg_sub, Ki_eq]
  | E_mul_F_ne i j hij =>
    simp only [← op_mul, op_inj, mul_neg, neg_mul, neg_neg]
    have h₁ : (F j : QuantumGroup R q) * K (-R.root i) =
        (((q ^ D.d i) ^ (-D.a i j) : kˣ) : k) • (K (-R.root i) * F j) := by
      rw [K_neg_root_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul]
    calc (Ki j : QuantumGroup R q) * F j * (E i * K (-R.root i))
        = Ki j * E i * (F j * K (-R.root i)) := by
          simp only [mul_assoc]
          rw [← mul_assoc (F j) (E i), ← E_mul_F_of_ne hij, mul_assoc]
      _ = E i * K (-R.root i) * (Ki j * F j) := by
          rw [Ki_mul_E, h₁, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul,
            unit_pow_zpow, unit_pow_zpow, ← zpow_add, mul_neg, D.symmetrizable i j,
            add_neg_cancel, zpow_zero, Units.val_one, one_smul]
          simp only [mul_assoc, Ki_eq]
          rw [← mul_assoc (K (R.root j)), K_comm, mul_assoc]
  | serre_E i j hij =>
    simp only [← mul_neg]
    refine serre_op_mul (quantumSerre_E hij) (u := (((q ^ D.d i) ^ (-D.a i i) : kˣ) : k))
      (w := (((q ^ D.d i) ^ (-D.a i j) : kˣ) : k)) ?_ ?_ ?_ ?_
    · simp [K_neg_root_mul_E]
    · simp [K_neg_root_mul_E]
    · simp [K_neg_root_mul_E, unit_pow_zpow, D.symmetrizable i j]
    · simp [K_mul_K, add_comm]
  | serre_F i j hij =>
    have e : (fun l => op (-((Ki l : QuantumGroup R q) * F l))) = fun l =>
        op ((F l : QuantumGroup R q) *
          (-(((q ^ D.d l) ^ (-D.a l l) : kˣ) : k) • Ki l)) := by
      funext l
      rw [Ki_mul_F, mul_smul_comm, neg_smul]
    rw [e]
    refine serre_op_mul (quantumSerre_F hij) (u := (((q ^ D.d i) ^ (-D.a i i) : kˣ) : k))
      (w := (((q ^ D.d i) ^ (-D.a i j) : kˣ) : k)) ?_ ?_ ?_ ?_
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_mul_F, smul_smul]
      congr 1; ring
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_mul_F, smul_smul]
      congr 1; ring
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_mul_F, smul_smul, unit_pow_zpow, mul_neg,
        D.symmetrizable i j]
      congr 1; ring
    · simp only [smul_mul_assoc, mul_smul_comm, Ki_eq, K_comm (R.root i), smul_smul]
      congr 1; ring

end Canon.QuantumGroup
