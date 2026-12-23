import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceValue

/-!
# The boundary relations for the face functional

A small arc at a side whose higher end comes later on it is, in the biangle, a maximum at the
bottom or a minimum with a curl at the top, and the strands of a boundary triple turn back by the
corresponding maximum or minimum. The face functional then satisfies the relations of the stated
skein algebra at `q^{1/2} = ω⁻¹`.
-/

noncomputable section

namespace Canon.QuantumTrace

open Finset PlanarMatching

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A]
  (W : RowWeights ω A) {a m : ℕ}

/-- The weight of a maximum is that of a minimum times the inverse of the curl factor. -/
theorem inv_curlFactor_mul_cupWeight (ω : Rˣ) (p q : ℤˣ) :
    (((curlFactor ω)⁻¹ : Rˣ) : R) * cupWeight ω p q = capWeight ω p q := by
  rw [capWeight_eq_mul_cupWeight]
  congr 1
  simp [curlFactor, smoothingWeight]
  ring

/-- The weight of a minimum is that of a maximum times the curl factor. -/
theorem curlFactor_mul_capWeight (ω : Rˣ) (p q : ℤˣ) :
    (curlFactor ω : R) * capWeight ω p q = cupWeight ω p q := by
  rw [← inv_curlFactor_mul_cupWeight, ← mul_assoc, Units.mul_inv, one_mul]

/-- A small arc at a side of the row has the values of a maximum. -/
theorem faceValue_capExtension (i : Fin (m + 1)) (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R)
    (s : Fin a → ℤˣ) (b : Bool) (p q : ℤˣ) (E : Fin m → Bool × ℤˣ) :
    faceValue W ((((curlFactor ω)⁻¹ : Rˣ) : R) •
        (M * weightMatrix (cupWeight ω) (capWeight ω) (cupAt i))) s
        (insertColours i (b, p) (b, q) E) =
      capWeight ω p q • faceValue W M s E := by
  rw [faceValue_smul, faceValue_mul_cupAt, smul_smul, inv_curlFactor_mul_cupWeight]

/-- A small arc at the side at the bottom has the values of a maximum. -/
theorem faceValue_capExtension_bottom (i : Fin (a + 1))
    (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (p q : ℤˣ) (s : Fin a → ℤˣ)
    (E : Fin m → Bool × ℤˣ) :
    faceValue W (weightMatrix (cupWeight ω) (capWeight ω) (capAt i) * M)
        (insertColours i p q s) E = capWeight ω p q • faceValue W M s E := by
  rw [faceValue_mul]
  simp only [capAt, weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply, insertColours_skip,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one,
    mul_zero, ite_smul, zero_smul]
  rw [sum_ite_eq univ s, if_pos (mem_univ _)]

/-- The relation of a boundary triple at a side of the row. -/
theorem faceValue_boundaryTriple (i : Fin (m + 1))
    (M : Matrix (Fin a → ℤˣ) (Fin (m + 2) → ℤˣ) R) (s : Fin a → ℤˣ) (b : Bool)
    (E : Fin m → Bool × ℤˣ) :
    faceValue W M s (insertColours i (b, 1) (b, -1) E) =
      ((ω⁻¹ : Rˣ) : R) ^ 4 • faceValue W M s (insertColours i (b, -1) (b, 1) E) +
        (ω : R) • faceValue W ((curlFactor ω : R) •
          (M * weightMatrix (cupWeight ω) (capWeight ω) (capAt i))) s E := by
  have h := ω.mul_inv
  rw [faceValue_smul, faceValue_mul_capAt W i M s b E]
  simp only [smul_sum, smul_smul, curlFactor_mul_capWeight]
  simp [cupWeight]
  match_scalars <;> grind

/-- The relation of a boundary triple at the side at the bottom. -/
theorem faceValue_boundaryTriple_bottom (i : Fin (a + 1))
    (M : Matrix (Fin (a + 2) → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ) (E : Fin m → Bool × ℤˣ) :
    faceValue W M (insertColours i 1 (-1) s) E =
      ((ω⁻¹ : Rˣ) : R) ^ 4 • faceValue W M (insertColours i (-1) 1 s) E +
        (ω : R) • faceValue W
          (weightMatrix (cupWeight ω) (capWeight ω) (cupAt i) * M) s E := by
  have h := ω.mul_inv
  rw [faceValue_mul, sum_insertColours i]
  simp only [cupAt, weightMatrix_reflect, Matrix.transpose_apply, capAt, weightMatrix_insertCap,
    weightMatrix_id, Matrix.one_apply, insertColours_skip, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    sum_ite_eq', mem_univ, if_true]
  simp [cupWeight]
  match_scalars <;> grind

end Canon.QuantumTrace
