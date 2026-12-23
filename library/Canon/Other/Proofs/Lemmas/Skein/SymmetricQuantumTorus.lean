import Mathlib.Tactic.Abel
import Canon.Other.Proofs.Skein.Torus.SymmetricQuantumTorus

/-!
# Identities in the symmetric part of the quantum torus

The normalised monomials multiply by `e(p, q) e(r, s) = A ^ (p s - q r) e(p + r, q + s)`, hence
the symmetric elements satisfy the product-to-sum identity.
-/

noncomputable section

namespace Canon.QuantumTorus

variable {R : Type*} [CommRing R]

lemma inversion_monomial (q : Rˣ) (a b : ℤ) :
    inversion q (monomial q a b) = monomial q (-a) (-b) :=
  monomialNegLinear_monomial q a b

lemma mem_symmetricSubalgebra {q : Rˣ} {x : QuantumTorus R q} :
    x ∈ symmetricSubalgebra q ↔ inversion q x = x := Iff.rfl

lemma L_zpow (q : Rˣ) (n : ℤ) : ((L q ^ n : (QuantumTorus R q)ˣ) : QuantumTorus R q) =
    monomial q 0 n := by
  induction n using Int.induction_on with
  | zero => simp [monomial_zero_zero]
  | succ k hk => rw [zpow_add_one, Units.val_mul, hk]; simp [L, monomial_mul_monomial]
  | pred k hk =>
    rw [zpow_sub_one, Units.val_mul, hk]
    simp [L, monomial_mul_monomial, sub_eq_add_neg]

lemma M_zpow (q : Rˣ) (n : ℤ) : ((M q ^ n : (QuantumTorus R q)ˣ) : QuantumTorus R q) =
    monomial q n 0 := by
  induction n using Int.induction_on with
  | zero => simp [monomial_zero_zero]
  | succ k hk => rw [zpow_add_one, Units.val_mul, hk]; simp [M, monomial_mul_monomial]
  | pred k hk =>
    rw [zpow_sub_one, Units.val_mul, hk]
    simp [M, monomial_mul_monomial, sub_eq_add_neg]

/-- In the monomial basis the normalised monomial `e(p, q)` is `A ^ (p * q) * M ^ q * L ^ p`. -/
lemma weylMonomial_eq (A : Rˣ) (p q : ℤ) :
    weylMonomial A p q = ((A ^ (p * q) : Rˣ) : R) • monomial (A ^ 2) q p := by
  rw [weylMonomial, L_zpow, M_zpow, monomial_mul_monomial, smul_smul, ← Units.val_mul]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, zero_add, add_zero]
  congr 2
  push_cast
  ring_nf

lemma weylMonomial_zero (A : Rˣ) : weylMonomial A 0 0 = 1 := by
  simp [weylMonomial_eq, monomial_zero_zero]

lemma weylMonomial_mul (A : Rˣ) (p q r s : ℤ) :
    weylMonomial A p q * weylMonomial A r s =
      ((A ^ (p * s - q * r) : Rˣ) : R) • weylMonomial A (p + r) (q + s) := by
  simp only [weylMonomial_eq, smul_mul_assoc, mul_smul_comm, monomial_mul_monomial, smul_smul]
  congr 1
  simp only [← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 2
  push_cast
  ring

lemma inversion_weylMonomial (A : Rˣ) (p q : ℤ) :
    inversion (A ^ 2) (weylMonomial A p q) = weylMonomial A (-p) (-q) := by
  simp [weylMonomial_eq, map_smul, inversion_monomial]

lemma symmetricMonomial_mem (A : Rˣ) (p q : ℤ) :
    symmetricMonomial A p q ∈ symmetricSubalgebra (A ^ 2) := by
  rw [mem_symmetricSubalgebra, symmetricMonomial, map_add, inversion_weylMonomial,
    inversion_weylMonomial, neg_neg, neg_neg, add_comm]

/-- The product-to-sum identity of the symmetric elements of the quantum torus. -/
theorem symmetricMonomial_mul (A : Rˣ) (p q r s : ℤ) :
    symmetricMonomial A p q * symmetricMonomial A r s =
      ((A ^ (p * s - q * r) : Rˣ) : R) • symmetricMonomial A (p + r) (q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • symmetricMonomial A (p - r) (q - s) := by
  simp only [symmetricMonomial, add_mul, mul_add, weylMonomial_mul, smul_add]
  have h₁ : p * -s - q * -r = -(p * s - q * r) := by ring
  have h₂ : -p * s - -q * r = -(p * s - q * r) := by ring
  have h₃ : -p * -s - -q * -r = p * s - q * r := by ring
  rw [h₁, h₂, h₃]
  simp only [← sub_eq_add_neg, neg_add, neg_sub, neg_add_eq_sub]
  abel

end Canon.QuantumTorus
