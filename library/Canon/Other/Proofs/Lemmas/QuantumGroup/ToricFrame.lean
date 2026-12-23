import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Toric frames

A toric frame in a skew field is a family of quasi-commuting independent monomials, indexed by a
lattice with a skew-symmetric form, whose fractions exhaust the skew field. This file proves the
rules for computing with them.
-/

namespace Canon

open Matrix

variable {ι : Type*} [Fintype ι] {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F]

/-- A family of quasi-commuting independent monomials with fraction field `F`. -/
structure ToricFrame (v : kˣ) (F : Type*) [DivisionRing F] [Algebra k F] (ι : Type*) [Fintype ι]
    where
  /-- The skew-symmetric matrix of quasi-commutation. -/
  Λ : Matrix ι ι ℤ
  /-- The monomial of an exponent vector. -/
  M : (ι → ℤ) → F
  Λ_skew : ∀ i j, Λ i j = -Λ j i
  M_mul : ∀ α β, M α * M β = ((v ^ (α ⬝ᵥ (Λ *ᵥ β)) : kˣ) : k) • M (α + β)
  linearIndependent_M : LinearIndependent k M
  exists_fraction : ∀ x : F, ∃ a ∈ Submodule.span k (Set.range M),
    ∃ b ∈ Submodule.span k (Set.range M), b ≠ 0 ∧ x = b⁻¹ * a

namespace ToricFrame

variable (S : ToricFrame v F ι)

/-- The form `α, β ↦ αᵀ Λ β` of a frame. -/
def pairing (α β : ι → ℤ) : ℤ :=
  α ⬝ᵥ (S.Λ *ᵥ β)

lemma M_ne_zero (α : ι → ℤ) : S.M α ≠ 0 :=
  have : Nontrivial k := RingHom.domain_nontrivial (algebraMap k F)
  S.linearIndependent_M.ne_zero α

lemma M_zero : S.M 0 = 1 := by
  have h := S.M_mul 0 0
  rw [zero_dotProduct, zpow_zero, Units.val_one, one_smul, add_zero] at h
  exact mul_left_cancel₀ (S.M_ne_zero 0) (by rw [h, mul_one])

lemma pairing_add_left (α β γ : ι → ℤ) :
    S.pairing (α + β) γ = S.pairing α γ + S.pairing β γ :=
  add_dotProduct ..

lemma pairing_add_right (α β γ : ι → ℤ) :
    S.pairing α (β + γ) = S.pairing α β + S.pairing α γ := by
  simp [pairing, mulVec_add, dotProduct_add]

lemma pairing_smul_left (n : ℤ) (α β : ι → ℤ) :
    S.pairing (n • α) β = n * S.pairing α β := by
  rw [pairing, smul_dotProduct, smul_eq_mul]; rfl

lemma pairing_smul_right (n : ℤ) (α β : ι → ℤ) :
    S.pairing α (n • β) = n * S.pairing α β := by
  rw [pairing, mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl

lemma pairing_neg_right (α β : ι → ℤ) : S.pairing α (-β) = -S.pairing α β := by
  simp [pairing, mulVec_neg, dotProduct_neg]

lemma pairing_sub_left (α β γ : ι → ℤ) :
    S.pairing (α - β) γ = S.pairing α γ - S.pairing β γ :=
  sub_dotProduct ..

lemma pairing_sub_right (α β γ : ι → ℤ) :
    S.pairing α (β - γ) = S.pairing α β - S.pairing α γ := by
  simp [pairing, mulVec_sub, dotProduct_sub]

@[simp] lemma pairing_zero_left (α : ι → ℤ) : S.pairing 0 α = 0 :=
  zero_dotProduct _

@[simp] lemma pairing_zero_right (α : ι → ℤ) : S.pairing α 0 = 0 := by
  simp [pairing]

lemma transpose_Λ : S.Λᵀ = -S.Λ :=
  Matrix.ext fun i j => S.Λ_skew j i

lemma pairing_comm (α β : ι → ℤ) : S.pairing α β = -S.pairing β α := by
  conv_lhs => rw [pairing, dotProduct_mulVec, ← mulVec_transpose, transpose_Λ, neg_mulVec,
    neg_dotProduct, dotProduct_comm]
  rfl

@[simp] lemma pairing_self (α : ι → ℤ) : S.pairing α α = 0 := by
  have := S.pairing_comm α α; omega

lemma units_zpow_smul_smul (m n : ℤ) (x : F) :
    ((v ^ m : kˣ) : k) • ((v ^ n : kˣ) : k) • x = ((v ^ (m + n) : kˣ) : k) • x := by
  rw [smul_smul, ← Units.val_mul, ← zpow_add]

lemma units_zpow_zero_smul (x : F) : ((v ^ (0 : ℤ) : kˣ) : k) • x = x := by
  rw [zpow_zero, Units.val_one, one_smul]

lemma M_mul_M (α β : ι → ℤ) :
    S.M α * S.M β = ((v ^ S.pairing α β : kˣ) : k) • S.M (α + β) :=
  S.M_mul α β

lemma M_add (α β : ι → ℤ) :
    S.M (α + β) = ((v ^ (-S.pairing α β) : kˣ) : k) • (S.M α * S.M β) := by
  rw [M_mul_M, units_zpow_smul_smul, neg_add_cancel, units_zpow_zero_smul]

lemma M_mul_comm (α β : ι → ℤ) :
    S.M α * S.M β = ((v ^ (2 * S.pairing α β) : kˣ) : k) • (S.M β * S.M α) := by
  rw [M_mul_M, M_mul_M, units_zpow_smul_smul, S.pairing_comm β α, add_comm β,
    show 2 * S.pairing α β + -S.pairing α β = S.pairing α β by ring]

lemma M_zsmul (n : ℤ) (α : ι → ℤ) : S.M (n • α) = S.M α ^ n := by
  have key : ∀ m : ℤ, S.M ((m + 1) • α) = S.M (m • α) * S.M α := fun m => by
    rw [add_smul, one_smul, M_mul_M, pairing_smul_left, pairing_self, mul_zero,
      units_zpow_zero_smul]
  induction n using Int.induction_on with
  | zero => rw [zero_smul, M_zero, zpow_zero]
  | succ m hm => rw [key, hm, zpow_add_one₀ (S.M_ne_zero α)]
  | pred m hm =>
    refine mul_right_cancel₀ (S.M_ne_zero α) ?_
    rw [← key, sub_add_cancel, hm, ← zpow_add_one₀ (S.M_ne_zero α), sub_add_cancel]

variable [DecidableEq ι]

lemma pairing_single_left (j : ι) (β : ι → ℤ) :
    S.pairing (Pi.single j 1) β = (S.Λ *ᵥ β) j := by
  simp [pairing]

lemma pairing_single_single (j l : ι) :
    S.pairing (Pi.single j 1) (Pi.single l 1) = S.Λ j l := by
  simp [pairing]

lemma M_eq_smul_mul_zpow (i : ι) (γ : ι → ℤ) :
    S.M γ = ((v ^ (-(γ i * S.pairing γ (Pi.single i 1))) : kˣ) : k) •
      (S.M (γ - γ i • Pi.single i 1) * S.M (Pi.single i 1) ^ γ i) := by
  conv_lhs => rw [← sub_add_cancel γ (γ i • Pi.single i 1), M_add, M_zsmul]
  rw [pairing_sub_left, pairing_smul_left, pairing_smul_right, pairing_smul_right, pairing_self,
    mul_zero, mul_zero, sub_zero]

end ToricFrame

end Canon
