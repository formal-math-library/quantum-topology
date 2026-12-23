import Canon.FockGoncharov.HigherTeichmuller.Flag
import Canon.Published2.Ptolemy.CosetFlag

/-!
# The flag of a coset: examples and first properties
-/

namespace Published2.Ptolemy.CosetFlagSanity

open Matrix Submodule Module

variable {n : ℕ} (g : SpecialLinearGroup (Fin n) ℂ)

/-- The member of dimension `j` of the flag of `g N` is spanned by the first `j` columns of `g`. -/
theorem cosetFlag_mk (j : ℕ) :
    cosetFlag (QuotientGroup.mk g) j = span ℂ ((g : Matrix (Fin n) (Fin n) ℂ).col '' {i | i < j}) := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨h, i, hgh, hi, rfl⟩
    obtain ⟨⟨u, htri⟩, -, hu⟩ := QuotientGroup.eq.1 hgh.symm
    have hcol : (h : Matrix (Fin n) (Fin n) ℂ).col i =
        ∑ k, (u : Matrix (Fin n) (Fin n) ℂ) k i • (g : Matrix (Fin n) (Fin n) ℂ).col k := by
      rw [← mul_inv_cancel_left g h, ← hu]
      ext r
      simp [mul_apply, mul_comm]
    rw [hcol]
    refine sum_mem fun k _ ↦ ?_
    rcases le_or_gt k i with hki | hki
    · exact smul_mem _ _ (subset_span ⟨k, (Fin.le_def.1 hki).trans_lt hi, rfl⟩)
    · rw [show (u : Matrix (Fin n) (Fin n) ℂ) k i = 0 from htri hki, zero_smul]
      exact zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨g, i, rfl, hi, rfl⟩

/-- The members of the flag have the dimensions `0, 1, …, n`. -/
theorem finrank_cosetFlag (x : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n) {j : ℕ}
    (hj : j ≤ n) : finrank ℂ (cosetFlag x j) = j := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    have h : LinearIndependent ℂ (g : Matrix (Fin n) (Fin n) ℂ).col :=
      linearIndependent_cols_of_det_ne_zero (by rw [g.det_coe]; exact one_ne_zero)
    have h' := h.comp ((↑) : {i : Fin n | (i : ℕ) < j} → Fin n) Subtype.val_injective
    rw [cosetFlag_mk, Set.image_eq_range]
    refine (finrank_span_eq_card h').trans ?_
    simp [Fintype.card_subtype, Fin.card_filter_val_lt, hj]

/-- The members of the flag increase. -/
theorem cosetFlag_mono (x : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n) :
    Monotone (cosetFlag x) := fun _ _ hij ↦
  span_mono fun _ ⟨g, i, hg, hi, hv⟩ ↦ ⟨g, i, hg, hi.trans_le hij, hv⟩

/-- The group `SL(n, ℂ)` moves the flag of a coset along with the coset. -/
theorem cosetFlag_smul (x : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n) (j : ℕ) :
    cosetFlag (g • x) j = (cosetFlag x j).map (toLin' (g : Matrix (Fin n) (Fin n) ℂ)) := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    rw [MulAction.Quotient.smul_coe, cosetFlag_mk, cosetFlag_mk, map_span, Set.image_image]
    rfl

/-- The flag of the group `N` itself is the standard flag: its member of dimension `j` consists of
the vectors with zeros from position `j` on. -/
theorem mem_cosetFlag_one {j : ℕ} {v : Fin n → ℂ} :
    v ∈ cosetFlag (QuotientGroup.mk 1) j ↔ ∀ i : Fin n, j ≤ i → v i = 0 := by
  have h : ((1 : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).col =
      Pi.basisFun ℂ (Fin n) := by
    ext i k
    simp [one_apply, Pi.single_apply]
  rw [cosetFlag_mk, h, Basis.mem_span_image]
  simp [Set.subset_def, not_imp_comm]

/-- Multiplication by an upper triangular matrix from the right does not enlarge the members of the
flag. -/
theorem cosetFlag_le {h : SpecialLinearGroup (Fin n) ℂ}
    (hgh : (g : GL (Fin n) ℂ)⁻¹ * h ∈ HigherTeichmuller.borelUpper n ℂ) (j : ℕ) :
    cosetFlag (QuotientGroup.mk h) j ≤ cosetFlag (QuotientGroup.mk g) j := by
  rw [cosetFlag_mk, span_le]
  rintro _ ⟨i, hi, rfl⟩
  have hcol : QuotientGroup.mk g = g • (QuotientGroup.mk 1 :
      SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  rw [hcol, cosetFlag_smul]
  rw [← map_inv, ← map_mul] at hgh
  refine ⟨(↑(g⁻¹ * h) : Matrix (Fin n) (Fin n) ℂ).col i,
    mem_cosetFlag_one.2 fun k hk ↦ hgh (Fin.lt_def.2 (lt_of_lt_of_le hi hk)), ?_⟩
  rw [toLin'_apply]
  change ((g * (g⁻¹ * h) : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).col i = _
  rw [mul_inv_cancel_left]

/-- Two matrices have the same flag exactly if they represent the same complete flag in the flag
variety of the library. -/
theorem cosetFlag_eq_iff {h : SpecialLinearGroup (Fin n) ℂ} :
    cosetFlag (QuotientGroup.mk g) = cosetFlag (QuotientGroup.mk h) ↔
      ((g : GL (Fin n) ℂ) : FockGoncharov.Flag ℂ n) = (h : GL (Fin n) ℂ) := by
  rw [QuotientGroup.eq]
  constructor
  · intro hgh k i hik
    have hi : (h : Matrix (Fin n) (Fin n) ℂ).col i ∈ cosetFlag (QuotientGroup.mk g) (i + 1) := by
      rw [hgh, cosetFlag_mk]
      exact subset_span ⟨i, Nat.lt_succ_self i, rfl⟩
    rw [← mul_one g, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, cosetFlag_smul] at hi
    obtain ⟨v, hv, hvi⟩ := hi
    rw [toLin'_apply] at hvi
    have hgv : ((g⁻¹ * h : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).col i = v := by
      change (g⁻¹ : SpecialLinearGroup (Fin n) ℂ).1 *ᵥ (h : Matrix (Fin n) (Fin n) ℂ).col i = v
      rw [← hvi, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, one_mulVec]
    rw [← map_inv, ← map_mul]
    exact (congr_fun hgv k).trans (mem_cosetFlag_one.1 hv k (Fin.lt_def.1 hik))
  · intro hgh
    refine funext fun j ↦ le_antisymm (cosetFlag_le h ?_ j) (cosetFlag_le g hgh j)
    simpa using inv_mem hgh

/-- The matrix `(1, 0; 1, 1)`. -/
def shear : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 0; 1, 1], by simp⟩

/-- In the plane, the line of the coset of `(1, 0; 1, 1)` is the diagonal, spanned by the first
column and not by the first row. -/
theorem mem_cosetFlag_shear {v : Fin 2 → ℂ} : v ∈ cosetFlag (QuotientGroup.mk shear) 1 ↔ v 0 = v 1 := by
  have h : {i : Fin 2 | (i : ℕ) < 1} = {0} := by
    ext i
    fin_cases i <;> simp
  rw [cosetFlag_mk, h, Set.image_singleton, mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [shear]
  · intro h
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [shear, h]

/-- The line of this coset contains the first column of the matrix, and not the first row. -/
theorem cosetFlag_shear :
    ![1, 1] ∈ cosetFlag (QuotientGroup.mk shear) 1 ∧ ![1, 0] ∉ cosetFlag (QuotientGroup.mk shear) 1 := by
  simp [mem_cosetFlag_shear]

end Published2.Ptolemy.CosetFlagSanity
