/-
The signature of a closed word along curves of pairwise intersection zero.
-/
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureSplitting
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.WordMatrix

/-!
# Closed words of isotropic classes

When the classes of a closed word have pairwise intersection zero, the linking matrix is the
Seifert matrix less the diagonal of signs, and it is congruent over the reals to the negated
diagonal of signs.

## Main results

* `IsClosedWord.signature_eq_neg_sum`: the signature is minus the sum of the signs.
-/

open Matrix

noncomputable section

namespace StableMappingClass.BirmanCraggs

variable {m : Type*} [Fintype m] {n : ℕ} {S : Matrix m m ℤ} {C : Matrix m (Fin n) ℤ}
  {ε : Fin n → ℤˣ}

/-- The signature of a closed word with classes of pairwise intersection zero is minus the sum of
its signs. -/
theorem IsClosedWord.signature_eq_neg_sum (h : IsClosedWord S C ε)
    (h0 : Cᵀ * (S - Sᵀ) * C = 0) :
    Canon.IntegralForm.signature (wordMatrix S C ε) = -∑ i, (ε i : ℤ) := by
  set E : Matrix (Fin n) (Fin n) ℤ := diagonal fun i => (ε i : ℤ)
  set K := Cᵀ * S * C
  have hU : wordTriangle S C ε = -E := by
    ext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [E, wordTriangle_apply_of_lt S C ε hij, hij.ne]
    · subst hij
      simp [E, wordTriangle_apply_self]
    · simp [E, wordTriangle_apply_of_gt S C ε hij, h0, hij.ne']
  have hEE : E * E = 1 := by simp [E, ← Units.val_mul]
  have hA : wordMatrix S C ε = K - E := by
    rw [← wordTriangle_add S C ε, hU]
    abel
  have hCEC : C * E * Cᵀ = 0 := by
    rw [IsClosedWord, hU, Matrix.inv_eq_right_inv (B := -E) (by simpa using hEE)] at h
    simpa using h
  have hKEK : K * E * K = 0 := by
    calc K * E * K = Cᵀ * S * (C * E * Cᵀ) * S * C := by simp [K, Matrix.mul_assoc]
      _ = 0 := by rw [hCEC]; simp
  have hKt : Kᵀ = K := by
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
    simpa [K, transpose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul] using h0
  -- over the reals the diagonal is carried to the linking matrix by `1 - E K / 2`
  let φ : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix
  set G : Matrix (Fin n) (Fin n) ℝ := 1 - (2 : ℝ)⁻¹ • φ (E * K)
  set G' : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ)⁻¹ • φ (E * K)
  have hN : φ (E * K) * φ (E * K) = 0 := by
    rw [← map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K, hKEK, Matrix.mul_zero, map_zero]
  have hGG : G * G' = 1 ∧ G' * G = 1 := by
    constructor <;>
      simp [G, G', Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
        hN, -map_mul]
  have hG : Gᵀ * φ (-E) * G = φ (wordMatrix S C ε) := by
    have hEt : (φ E)ᵀ = φ E := by simp [φ, E, Matrix.diagonal_map]
    have hKt' : (φ K)ᵀ = φ K := by
      show (K.map _)ᵀ = K.map _
      rw [← Matrix.transpose_map, hKt]
    have hEE' : φ E * φ E = 1 := by rw [← map_mul, hEE, map_one]
    have h3 : φ K * φ E * φ K = 0 := by rw [← map_mul, ← map_mul, hKEK, map_zero]
    rw [hA, map_sub, map_neg]
    simp only [G, map_mul, transpose_sub, transpose_one, transpose_smul, transpose_mul, hEt, hKt',
      Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    rw [show φ K * φ E * φ E = φ K by rw [Matrix.mul_assoc, hEE', Matrix.mul_one],
      show φ E * (φ E * φ K) = φ K by rw [← Matrix.mul_assoc, hEE', Matrix.one_mul],
      show φ K * (φ E * φ K) = 0 by rw [← Matrix.mul_assoc, h3]]
    module
  have heq : (Canon.IntegralForm.realForm (wordMatrix S C ε)).Equivalent
      (Canon.IntegralForm.realForm (-E)) := ⟨⟨Matrix.toLin'OfInv hGG.2 hGG.1, fun x => by
    simp only [Canon.IntegralForm.realForm_eq_dotProduct]
    show G *ᵥ x ⬝ᵥ φ (-E) *ᵥ (G *ᵥ x) = x ⬝ᵥ φ (wordMatrix S C ε) *ᵥ x
    rw [← hG, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]⟩⟩
  rw [Canon.IntegralForm.signature, heq.sigPos_eq, heq.sigNeg_eq]
  change Canon.IntegralForm.signature (-E) = _
  rw [show -E = diagonal fun i => -(ε i : ℤ) from diagonal_neg _,
    Canon.IntegralForm.signature_diagonal_of_isUnit _ fun i => (ε i).isUnit.neg,
    Finset.sum_neg_distrib]

/-- A closed word of isotropic classes with as many positive as negative signs has residue
zero. -/
theorem IsClosedWord.wordResidue_eq_zero (h : IsClosedWord S C ε)
    (h0 : Cᵀ * (S - Sᵀ) * C = 0) (hε : ∑ i, (ε i : ℤ) = 0) : wordResidue S C ε = 0 := by
  simp [wordResidue, h.signature_eq_neg_sum h0, hε]

end StableMappingClass.BirmanCraggs
