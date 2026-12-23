import Canon.Published2.PerronFrobenius.SubInvariant
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Subinvariant vectors: examples and first properties

* Eigenvectors without negative entries are subinvariant, and the factor may be enlarged.
* The subinvariance theorem: for an irreducible matrix all entries are positive. Then the factor
  bounds all eigenvalues.
* For a path with three vertices exactly the factors from `√2` on have a subinvariant vector. A
  matrix that is not irreducible has subinvariant vectors with an entry `0`.
-/

namespace Published2.PerronFrobenius.SubInvariantSanity

open Matrix

variable {n : Type*} [Fintype n] {M N : Matrix n n ℝ} {r s : ℝ} {w : n → ℝ}

/-- An eigenvector without negative entries is subinvariant. -/
theorem isSubinvariant_of_eigenvector (hw : 0 ≤ w) (hw₀ : w ≠ 0) (h : M *ᵥ w = r • w) :
    IsSubinvariant M r w :=
  ⟨hw, hw₀, h.le⟩

/-- The factor may be enlarged. -/
theorem isSubinvariant_mono (h : IsSubinvariant M r w) (hrs : r ≤ s) : IsSubinvariant M s w :=
  ⟨h.nonneg, h.ne_zero, h.mulVec_le.trans fun i ↦ mul_le_mul_of_nonneg_right hrs (h.nonneg i)⟩

/-- The zero vector does not count. -/
theorem not_isSubinvariant_zero : ¬ IsSubinvariant M r 0 := fun h ↦ h.ne_zero rfl

/-- **The subinvariance theorem**, first part: a subinvariant vector of an irreducible matrix has
positive entries. -/
theorem pos_of_isIrreducible (hM : M.IsIrreducible) (h : IsSubinvariant M r w) (i : n) :
    0 < w i := by
  let := toQuiver M
  have key {i j : n} (p : Quiver.Path i j) (hi : w i = 0) : w j = 0 := by
    induction p with
    | nil => exact hi
    | @cons j k _ e hj =>
      have h₁ : ∑ l, M j l * w l ≤ 0 := (h.mulVec_le j).trans_eq (by simp [hj])
      have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (hM.nonneg j l) (h.nonneg l)).1 (h₁.antisymm (Finset.sum_nonneg fun l _ ↦
          mul_nonneg (hM.nonneg j l) (h.nonneg l))) k (Finset.mem_univ k)
      exact (mul_eq_zero.1 h₂).resolve_left e.down.ne'
  refine (h.nonneg i).lt_of_ne fun hi ↦ h.ne_zero (funext fun j ↦ ?_)
  obtain ⟨p, -⟩ := hM.connected i j
  exact key p hi.symm

/-- **Collatz' bound.** The factor of a subinvariant vector with positive entries of a non-negative
matrix bounds the absolute values of all complex eigenvalues. -/
theorem norm_eigenvalue_le (h : IsSubinvariant M r w) (hw : ∀ i, 0 < w i) (hM : ∀ i j, 0 ≤ M i j)
    {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ} (hμ : M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) : ‖μ‖ ≤ r := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have : Nonempty n := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖v i‖ / w i
  have hvi : 0 < ‖v i‖ := by
    have h₁ : 0 < ‖v j‖ / w j := div_pos (norm_pos_iff.2 hj) (hw j)
    exact (div_pos_iff_of_pos_right (hw i)).1 (h₁.trans_le (hi j))
  have h₁ : ‖μ‖ * ‖v i‖ ≤ r * ‖v i‖ := calc
    ‖μ‖ * ‖v i‖ = ‖∑ j, (M i j : ℂ) * v j‖ := by
      rw [← norm_mul]
      exact congr_arg _ (congr_fun hμ i).symm
    _ ≤ ∑ j, M i j * ‖v j‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i j)])
    _ ≤ ∑ j, M i j * (‖v i‖ / w i * w j) := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw j)).1 (hi j)) (hM i j)
    _ = ‖v i‖ / w i * (M *ᵥ w) i := by
      rw [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ‖v i‖ / w i * (r * w i) :=
      mul_le_mul_of_nonneg_left (h.mulVec_le i) (div_pos hvi (hw i)).le
    _ = r * ‖v i‖ := by field_simp [(hw i).ne']
  exact le_of_mul_le_mul_right h₁ hvi

/-- The adjacency matrix of a path with three vertices has a subinvariant vector exactly for the
factors from `√2` on. -/
theorem exists_isSubinvariant_path :
    (∃ w, IsSubinvariant !![0, 1, 0; 1, 0, 1; 0, 1, 0] r w) ↔ √2 ≤ r := by
  constructor
  · rintro ⟨w, hw, hw₀, h⟩
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply, cons_val, zero_mul, one_mul,
      zero_add, add_zero, Pi.smul_apply, smul_eq_mul] at h₀ h₁ h₂
    have p₀ : 0 ≤ w 0 := hw 0
    have p₁ : 0 ≤ w 1 := hw 1
    have p₂ : 0 ≤ w 2 := hw 2
    have h₃ : 0 < w 1 := by
      refine p₁.lt_of_ne fun h₃ ↦ hw₀ (funext fun i ↦ ?_)
      rw [← h₃, mul_zero] at h₁
      fin_cases i
      · exact le_antisymm (by linarith : w 0 ≤ 0) p₀
      · exact h₃.symm
      · exact le_antisymm (by linarith : w 2 ≤ 0) p₂
    have hr : 0 < r := pos_of_mul_pos_left (h₃.trans_le h₀) p₀
    refine Real.sqrt_le_iff.2 ⟨hr.le, le_of_mul_le_mul_right ?_ h₃⟩
    nlinarith
  · intro hr
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 := Real.sqrt_pos.2 (zero_lt_two' ℝ)
    refine ⟨![1, √2, 1], fun i ↦ by fin_cases i <;> simp, fun h ↦ ?_, fun i ↦ ?_⟩
    · simpa using congr_fun h 0
    · fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, hr]
      nlinarith

/-- For the matrix `(1, 1; 0, 1)` the vector `(1, s)` is subinvariant exactly with the factors from
`1 + s` on. -/
theorem isSubinvariant_unipotent_iff :
    IsSubinvariant !![1, 1; 0, 1] r ![1, s] ↔ 0 ≤ s ∧ 1 + s ≤ r := by
  constructor
  · rintro ⟨hw, -, h⟩
    exact ⟨hw 1, by simpa [mulVec, dotProduct, Fin.sum_univ_two] using h 0⟩
  · rintro ⟨hs, hr⟩
    refine ⟨fun i ↦ by fin_cases i <;> simp [hs], fun h ↦ by simpa using congr_fun h 0, fun i ↦ ?_⟩
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hr]
    nlinarith

/-- So `1` is the factor of a subinvariant vector of this matrix, but not of one with positive
entries. -/
theorem exists_isSubinvariant_unipotent : (∃ w, IsSubinvariant !![1, 1; 0, 1] 1 w) ∧
    ¬ ∃ w, IsSubinvariant !![1, 1; 0, 1] 1 w ∧ ∀ i, 0 < w i := by
  refine ⟨⟨![1, 0], isSubinvariant_unipotent_iff.2 (by simp)⟩, ?_⟩
  rintro ⟨w, h, hw⟩
  have h₀ := h.mulVec_le 0
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val, one_mul, one_smul] at h₀
  linarith [hw 1]

end Published2.PerronFrobenius.SubInvariantSanity
