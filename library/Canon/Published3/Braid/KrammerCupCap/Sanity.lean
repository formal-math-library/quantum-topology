import Canon.Lemmas.BMW.KrammerModule
import Canon.Published3.Braid.KrammerCupCap
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the cup–cap operators on the Lawrence–Krammer module

* With `q = -κ⁻²` and `m = κ + κ⁻¹` the operators satisfy `κ σ + (κ σ)⁻¹ = m (1 + E)`, and
  `g i ↦ κ σ i`, `e i ↦ E i` is a representation of the Birman–Murakami–Wenzl algebra.
* The operator `E i` sends every basis vector to a multiple of `v_{i,i+1}`; all the multiples.
* The Artin generator `σ i` acts on the image of `E i` by the scalar `-t q²`, and the square of
  `E i` is a multiple of `E i`.
* Numbers for two and for three strands.
-/

namespace Published3

open LawrenceKrammer Braid

section

variable {R : Type*} [CommRing R]

/-- The matrix of an Artin generator in the Lawrence–Krammer representation. -/
theorem val_rep_σ (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (rep q t n (BraidGroup.σ i)).val = genMatrix (q : R) (t : R) n i := by
  rw [rep, BraidGroup.lift_σ, genUnit]

variable (q t : Rˣ) [Invertible (1 - (q : R))] {n : ℕ}

/-- Property. The relation of the source: for `q = -κ⁻²`, `m = κ + κ⁻¹` and the rescaled generators
`G = κ σ` it reads `G + G⁻¹ = m (1 + E)`. -/
theorem smul_rep_add_smul_rep_inv (κ : Rˣ) (hq : (q : R) * κ ^ 2 = -1) (i : Fin (n - 1)) :
    (κ : R) • (rep q t n (BraidGroup.σ i)).val +
        ((κ⁻¹ : Rˣ) : R) • (rep q t n (BraidGroup.σ i)⁻¹).val =
      ((κ : R) + (κ⁻¹ : Rˣ)) • (1 + krammerCupCap q t n i) := by
  have h1 : ⅟(1 - (q : R)) * (1 - (q : R)) = 1 := invOf_mul_self _
  have h2 : ((κ⁻¹ : Rˣ) : R) * κ = 1 := Units.inv_mul κ
  rw [krammerCupCap, add_sub_cancel]
  match_scalars <;> grind

/-- The operator is the matrix `capMatrix`, whose entries are polynomials in `q` and `t`, divided
by `q t (q - 1)`. -/
theorem krammerCupCap_eq (i : Fin (n - 1)) :
    krammerCupCap q t n i =
      (-(((q * t)⁻¹ : Rˣ) : R) * ⅟(1 - (q : R))) • capMatrix (q : R) (t : R) n i := by
  have hS := val_rep_σ q t i
  set S := rep q t n (BraidGroup.σ i) with hSdef
  have h1 := genMatrix_sq (q : R) (t : R) i
  have h2 := capMatrix_mul_genMatrix (q : R) (t : R) i
  have h3 : S.val * S⁻¹.val = 1 := S.mul_inv
  rw [← hS] at h1 h2
  have h4 : S.val = (1 - (q : R)) • 1 + (q : R) • S⁻¹.val +
      (q : R) • (capMatrix (q : R) (t : R) n i * S⁻¹.val) := by
    have := congrArg (· * S⁻¹.val) h1
    simpa only [mul_assoc, add_mul, Matrix.smul_mul, h3, mul_one, one_mul] using this
  have h5 : capMatrix (q : R) (t : R) n i =
      (-((t : R) * q ^ 2)) • (capMatrix (q : R) (t : R) n i * S⁻¹.val) := by
    have := congrArg (· * S⁻¹.val) h2
    simpa only [mul_assoc, Matrix.smul_mul, h3, mul_one] using this
  have h6 : ⅟(1 - (q : R)) * (1 - (q : R)) = 1 := invOf_mul_self _
  have h7 : (((q * t)⁻¹ : Rˣ) : R) * (q * t) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [krammerCupCap, map_inv, ← hSdef]
  conv_rhs => rw [h5]
  conv_lhs => rw [h4]
  match_scalars
  · linear_combination h6
  · ring
  · linear_combination (-(q : R) * ⅟(1 - (q : R))) * h7

/-- Property. The Lawrence–Krammer representation extends to the Birman–Murakami–Wenzl algebra: for
parameters with `q = -κ⁻²`, `l = -κ³ / t` and `m = κ + κ⁻¹` there is a representation of this
algebra in which the crossing generator `g i` acts by `κ σ i` and the cup–cap generator `e i` by
`E i`. -/
theorem exists_algHom_e {κ l m : Rˣ} (h : BMWAlgebraB.KrammerParams κ t q l m) :
    ∃ f : BMWAlgebraB R l m n →ₐ[R]
        Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} R,
      (∀ i, f (BMWAlgebraB.g l m i) = (κ : R) • (rep q t n (BraidGroup.σ i)).val) ∧
        ∀ i, f (BMWAlgebraB.e l m i) = krammerCupCap q t n i := by
  refine ⟨BMWAlgebraB.krammerMatrix h n, fun i => ?_, fun i => ?_⟩
  · rw [BMWAlgebraB.krammerMatrix_g, val_rep_σ]
  · have h1 : ⅟(1 - (q : R)) * (1 - (q : R)) = 1 := invOf_mul_self _
    have h2 := BMWAlgebraB.capScalar_mul κ t q m
    have h3 := h.q_mul
    have h4 := h.m_mul
    have h7 : (((q * t)⁻¹ : Rˣ) : R) * (q * t) = 1 := by
      rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [BMWAlgebraB.krammerMatrix_e, krammerCupCap_eq]
    congr 1
    have h5 : BMWAlgebraB.capScalar κ t q m * ((q : R) * t * (q - 1)) = 1 := by
      linear_combination h2 - BMWAlgebraB.capScalar κ t q m * ((q : R) ^ 2 * t * h4 + q * t * h3)
    grind

/-- Property. The image of the operator is spanned by the basis vector `v_{i,i+1}`: all rows but
that of the pair `(i, i + 1)` vanish. -/
theorem krammerCupCap_apply_of_ne (i : Fin (n - 1)) (a b : {p : Fin n × Fin n // p.1 < p.2})
    (h : ¬ ((a.1.1 : ℕ) = i ∧ (a.1.2 : ℕ) = i + 1)) : krammerCupCap q t n i a b = 0 := by
  rw [krammerCupCap_eq, Matrix.smul_apply, capMatrix, Matrix.of_apply, if_neg, smul_zero]
  exact fun e => h ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩

/-- Value. The multiples of `v_{i,i+1}` to which the operator sends the other basis vectors: the
coefficient is `(q t)⁻¹` for `v_{i,k}`, `-q` for `v_{i+1,k}`, `-q⁻¹` for `v_{j,i}`, `q t` for
`v_{j,i+1}`, and `0` for the vectors whose pair does not meet `{i, i + 1}`. -/
theorem krammerCupCap_apply (i : Fin (n - 1)) (a b : {p : Fin n × Fin n // p.1 < p.2})
    (h1 : (a.1.1 : ℕ) = i) (h2 : (a.1.2 : ℕ) = i + 1) (hb : b ≠ a) :
    krammerCupCap q t n i a b =
      if (b.1.1 : ℕ) = i then (((q * t)⁻¹ : Rˣ) : R)
      else if (b.1.1 : ℕ) = i + 1 then -(q : R)
      else if (b.1.2 : ℕ) = i then -((q⁻¹ : Rˣ) : R)
      else if (b.1.2 : ℕ) = i + 1 then (q : R) * t
      else 0 := by
  have h6 : ⅟(1 - (q : R)) * (1 - (q : R)) = 1 := invOf_mul_self _
  have h7 : ((q⁻¹ : Rˣ) : R) * q = 1 := Units.inv_mul q
  have h8 : ((t⁻¹ : Rˣ) : R) * t = 1 := Units.inv_mul t
  have hb' : ¬ ((i : ℕ) = b.1.1 ∧ (i : ℕ) + 1 = b.1.2) := fun e =>
    hb (Subtype.ext (Prod.ext (Fin.ext (e.1.symm.trans h1.symm)) (Fin.ext (e.2.symm.trans h2.symm))))
  rw [krammerCupCap_eq, Matrix.smul_apply, capMatrix, Matrix.of_apply, if_pos (by rw [h1, h2]),
    capCoeff, if_neg hb', smul_eq_mul, mul_inv, Units.val_mul]
  simp only [eq_comm (a := (i : ℕ)), eq_comm (a := (i : ℕ) + 1)]
  split_ifs <;> grind

/-- Value. The operator multiplies `v_{i,i+1}` by `(1 - q t) (1 + q² t) / (q t (1 - q))`. -/
theorem krammerCupCap_apply_self (i : Fin (n - 1)) (a : {p : Fin n × Fin n // p.1 < p.2})
    (h1 : (a.1.1 : ℕ) = i) (h2 : (a.1.2 : ℕ) = i + 1) :
    (q : R) * t * (1 - q) * krammerCupCap q t n i a a = (1 - q * t) * (1 + q ^ 2 * t) := by
  have h6 : ⅟(1 - (q : R)) * (1 - (q : R)) = 1 := invOf_mul_self _
  have h7 : (((q * t)⁻¹ : Rˣ) : R) * (q * t) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [krammerCupCap_eq, Matrix.smul_apply, capMatrix, Matrix.of_apply, if_pos (by rw [h1, h2]),
    capCoeff, if_pos ⟨h1.symm, h2.symm⟩, smul_eq_mul]
  grind

/-- Property. On the image of the operator the Artin generator acts by the scalar `-t q²`. -/
theorem rep_mul_krammerCupCap (i : Fin (n - 1)) :
    (rep q t n (BraidGroup.σ i)).val * krammerCupCap q t n i =
      (-((t : R) * q ^ 2)) • krammerCupCap q t n i := by
  rw [krammerCupCap_eq, val_rep_σ, Matrix.mul_smul, genMatrix_mul_capMatrix, smul_comm]

/-- Property. The square of the operator is a multiple of it, by the value of a closed loop. -/
theorem krammerCupCap_mul_self (i : Fin (n - 1)) (a : {p : Fin n × Fin n // p.1 < p.2})
    (h1 : (a.1.1 : ℕ) = i) (h2 : (a.1.2 : ℕ) = i + 1) :
    krammerCupCap q t n i * krammerCupCap q t n i =
      krammerCupCap q t n i a a • krammerCupCap q t n i := by
  have h : ∀ c, c ≠ a → ¬ ((c.1.1 : ℕ) = i ∧ (c.1.2 : ℕ) = i + 1) := fun c hc e =>
    hc (Subtype.ext (Prod.ext (Fin.ext (e.1.trans h1.symm)) (Fin.ext (e.2.trans h2.symm))))
  ext b c
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single a
    (fun d _ hd => by rw [krammerCupCap_apply_of_ne q t i d c (h d hd), mul_zero])
    (fun ha => absurd (Finset.mem_univ a) ha)]
  by_cases hb : b = a
  · rw [hb]
  · rw [krammerCupCap_apply_of_ne q t i b a (h b hb), krammerCupCap_apply_of_ne q t i b c (h b hb),
      zero_mul, mul_zero]

end

/-- Value. On two strands, for `q = 2` and `t = 1`, where the braid generator is `-4`, the operator
is the number `5 / 2`. -/
theorem krammerCupCap_two (q : ℚˣ) (hq : (q : ℚ) = 2) [Invertible (1 - (q : ℚ))]
    (a : {p : Fin 2 × Fin 2 // p.1 < p.2}) : krammerCupCap q 1 2 0 a a = 5 / 2 := by
  have ha : a = ⟨(0, 1), by decide⟩ := by
    revert a
    decide
  have h := krammerCupCap_apply_self q 1 0 a (by rw [ha]; rfl) (by rw [ha]; rfl)
  rw [hq, Units.val_one] at h
  linear_combination (-1 / 2 : ℚ) * h

/-- Example. On three strands the operator `E 0` sends `v_{0,2}` to `(q t)⁻¹ v_{0,1}` and is not
zero. -/
theorem krammerCupCap_three (q t : ℚˣ) [Invertible (1 - (q : ℚ))] :
    krammerCupCap q t 3 0 ⟨(0, 1), by decide⟩ ⟨(0, 2), by decide⟩ = ((q : ℚ) * t)⁻¹ := by
  rw [krammerCupCap_apply q t 0 _ _ rfl rfl (by decide)]
  simp

end Published3
