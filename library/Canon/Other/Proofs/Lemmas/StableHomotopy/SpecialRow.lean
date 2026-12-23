import Canon.Other.Proofs.StableHomotopy.SymmetryType

/-!
# Special orthogonal matrices with a prescribed row

Every unit vector is a row of a special orthogonal matrix that moves only the coordinates of a
given set holding two coordinates.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix

namespace StableSymmetryType

/-- The Householder reflection in the hyperplane orthogonal to `v`. -/
def householder {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (if i = j then 1 else 0) - 2 * v i * v j / ∑ k, v k ^ 2

theorem householder_mul_self {m : ℕ} (v : Fin m → ℝ) :
    householder v * (householder v)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, householder, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases hc : ∑ k, v k ^ 2 = 0
  · simp [hc]
  · have e : ∑ x, 2 * v i * v x / (∑ k, v k ^ 2) * (2 * v j * v x / ∑ k, v k ^ 2) =
        4 * v i * v j / ∑ k, v k ^ 2 := by
      simp only [fun x => show 2 * v i * v x / (∑ k, v k ^ 2) * (2 * v j * v x / ∑ k, v k ^ 2) =
        4 * v i * v j / (∑ k, v k ^ 2) ^ 2 * v x ^ 2 by ring, ← Finset.mul_sum]
      field_simp
    rw [e]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring

theorem supportedOn_householder {m : ℕ} {v : Fin m → ℝ} {T : Set ℕ}
    (hv : ∀ i : Fin m, (i : ℕ) ∉ T → v i = 0) : SupportedOn T (householder v) := by
  intro i j h
  rcases h with h | h <;> simp [householder, hv _ h]

/-- A special orthogonal matrix supported on `T` with a prescribed row, for two coordinates of
`T`. -/
theorem exists_special_row {m : ℕ} {T : Set ℕ} {a b : Fin m} (hab : a ≠ b) (ha : (a : ℕ) ∈ T)
    (hb : (b : ℕ) ∈ T) {u : Fin m → ℝ} (hu : ∑ i, u i ^ 2 = 1)
    (hT : ∀ i : Fin m, (i : ℕ) ∉ T → u i = 0) :
    ∃ A : orthogonal m, A.1.det = 1 ∧ SupportedOn T A.1 ∧ ∀ j, A.1 a j = u j := by
  by_cases h1 : ∀ j, u j = if a = j then 1 else 0
  · exact ⟨1, by simp, fun i j _ => by simp [Matrix.one_apply],
      fun j => by simp [Matrix.one_apply, h1 j]⟩
  let v : Fin m → ℝ := fun i => (if a = i then 1 else 0) - u i
  have hv : ∑ k, v k ^ 2 = 2 * (1 - u a) := by
    simp only [v, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hu]
    simp
    ring
  have hne : ∑ k, v k ^ 2 ≠ 0 := fun h0 => h1 fun j => by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).1 h0 j
      (Finset.mem_univ j)
    exact (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hz)).symm
  have hrow : ∀ j, householder v a j = u j := fun j => by
    simp only [householder, hv]
    have : 1 - u a ≠ 0 := fun h => hne (by rw [hv, h, mul_zero])
    by_cases hj : a = j
    · subst hj; simp only [v, if_pos]; field_simp; ring
    · simp only [v, if_neg hj, if_pos]; field_simp; ring
  have hs : SupportedOn T (householder v) := supportedOn_householder fun i hi => by
    have : a ≠ i := fun e => hi (e ▸ ha)
    simp [v, this, hT i hi]
  let H : orthogonal m :=
    ⟨householder v, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).2 (householder_mul_self v)⟩
  rcases mul_self_eq_one_iff.1 (show H.1.det * H.1.det = 1 by
    have e := congrArg Matrix.det (householder_mul_self v)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e) with hd | hd
  · exact ⟨H, hd, hs, hrow⟩
  let F : orthogonal m := ⟨Matrix.diagonal fun i => if i = b then -1 else 1,
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).2 (by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs <;> simp)⟩
  refine ⟨F * H, ?_, supportedOn_mul ?_ hs, fun j => ?_⟩
  · simp only [Submonoid.coe_mul, Matrix.det_mul, hd, F, Matrix.det_diagonal,
      Finset.prod_ite_eq', Finset.mem_univ, if_true]
    norm_num
  · intro i j hij
    by_cases h : i = j
    · subst h
      have : i ≠ b := fun e => (hij.elim id id) (e ▸ hb)
      simp [F, this]
    · simp [F, h]
  · simp only [Submonoid.coe_mul, F, Matrix.diagonal_mul, if_neg hab, one_mul]
    exact hrow j

end StableSymmetryType

end StableHomotopy

end Canon

end
