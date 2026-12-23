import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity.Sanity

open Matrix Matrix.SpecialLinearGroup
namespace TotalPositivitySanity

/-- For a square real matrix (index type linearly ordered; rows and columns of a minor in order),
`Matrix.IsTotallyPositiveUpperTriangular` holds exactly when the matrix is upper triangular and
every minor on rows `r` and columns `c` such that `r i ≤ c i` for all `i` is positive.
The statement has no hypothesis beyond the types: it holds over every linearly ordered
index type, the finite ones among them; over an infinite one the definition still speaks
of finite minors alone, and the same characterisation holds.
See more: fock-goncharov-moduli-local-systems, p. 13, unnumbered.
Catalogue: qt-def-totally-positive-unipotent-upper-triangular-matrix. -/
theorem isTotallyPositiveUpperTriangular_iff_minors_le {n : Type*} [LinearOrder n]
    (A : Matrix n n ℝ) :
    A.IsTotallyPositiveUpperTriangular ↔ A.IsUpperTriangular ∧
      ∀ (k : ℕ) (r c : Fin k → n), StrictMono r → StrictMono c → (∀ i, r i ≤ c i) →
        0 < (A.submatrix r c).det := by
  have key : ∀ (k : ℕ) (r c : Fin k → n), StrictMono r → StrictMono c →
      ((∃ B : Matrix n n ℝ, B.IsUpperTriangular ∧ (B.submatrix r c).det ≠ 0) ↔
        ∀ i, r i ≤ c i) := by
    intro k r c hr hc
    constructor
    · rintro ⟨B, hBt, hBd⟩
      by_contra hle
      push Not at hle
      obtain ⟨i, hi⟩ := hle
      apply hBd
      rw [det_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      obtain ⟨b, hb, hσb⟩ : ∃ b, b ≤ i ∧ i ≤ σ b := by
        by_contra h
        push Not at h
        have hcard := Finset.card_le_card_of_injOn σ (s := Finset.Iic i) (t := Finset.Iio i)
          (fun b hb => by
            simp only [Finset.coe_Iic, Set.mem_Iic, Finset.coe_Iio, Set.mem_Iio] at hb ⊢
            exact h b hb)
          σ.injective.injOn
        rw [Fin.card_Iic, Fin.card_Iio] at hcard
        omega
      rw [Finset.prod_eq_zero (Finset.mem_univ b), smul_zero]
      rw [submatrix_apply]
      exact hBt (show id (c b) < id (r (σ b)) from
        lt_of_le_of_lt (hc.monotone hb) (lt_of_lt_of_le hi (hr.monotone hσb)))
    · intro hle
      classical
      refine ⟨Matrix.of fun x y => if ∃ i, r i = x ∧ c i = y then (1 : ℝ) else 0, ?_, ?_⟩
      · intro x y hxy
        rw [of_apply, if_neg]
        rintro ⟨i, rfl, rfl⟩
        exact absurd (hle i) (not_le.mpr hxy)
      · have hsub : (Matrix.of fun x y => if ∃ i, r i = x ∧ c i = y then (1 : ℝ) else 0).submatrix
            r c = 1 := by
          ext a b
          rw [submatrix_apply, of_apply, one_apply]
          by_cases hab : a = b
          · subst hab
            rw [if_pos ⟨a, rfl, rfl⟩, if_pos rfl]
          · rw [if_neg hab, if_neg]
            rintro ⟨i, h1, h2⟩
            exact hab ((hr.injective h1).symm.trans (hc.injective h2))
        rw [hsub, det_one]
        exact one_ne_zero
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun k r c hr hc hle => h k r c hr hc ((key k r c hr hc).mpr hle)⟩
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun k r c hr hc hB => h k r c hr hc ((key k r c hr hc).mp hB)⟩

end TotalPositivitySanity
