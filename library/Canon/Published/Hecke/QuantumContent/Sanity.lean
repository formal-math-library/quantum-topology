import Canon.Lemmas.Links.Hecke.SeminormalRelations
import Canon.Published.Hecke.QuantumContent

/-!
# Tests for the quantum content of a cell

* The values at the cells near the corner, the rules for the next cell to the right and below, and
  the value at `q = 1`, which is the content.
* The power `q ^ (j - i)` is `1 + (q - 1) [j - i]_q`; with `q = s ^ 2` this gives the eigenvalue
  `(s ^ (2 (j - i)) - 1) / (s - s⁻¹)` of the Murphy operators of the algebra with the relation
  `σ ^ 2 = (s - s⁻¹) σ + 1`, up to the factor `s` between the two normalisations.
* At a generic parameter two cells have the same quantum content exactly if they lie on a common
  diagonal.
-/

namespace Published.Hecke.QuantumContentSanity

open Published.Young

variable {K : Type*} [Field K] {q : K}

/-- The cells on the main diagonal have quantum content `0`. -/
theorem quantumContent_diagonal (q : K) (i : ℕ) : quantumContent q (i, i) = 0 := by
  simp [quantumContent, content, quantumInteger_zero]

/-- In the first row the quantum contents are `0, 1, 1 + q`. -/
theorem quantumContent_row (h0 : q ≠ 0) :
    quantumContent q (0, 0) = 0 ∧ quantumContent q (0, 1) = 1 ∧
      quantumContent q (0, 2) = 1 + q := by
  refine ⟨quantumContent_diagonal q 0, ?_, ?_⟩
  · simp [quantumContent, content, quantumInteger_one]
  · have := quantumInteger_add h0 1 1
    simpa [quantumContent, content, quantumInteger_one] using this

/-- In the first column the quantum contents are `0, -q⁻¹, -q⁻¹ - q⁻²`. -/
theorem quantumContent_column (h0 : q ≠ 0) :
    quantumContent q (1, 0) = -q⁻¹ ∧ quantumContent q (2, 0) = -q⁻¹ - (q ^ 2)⁻¹ := by
  have h1 : quantumInteger q (-1) = -q⁻¹ := by
    rw [quantumInteger_neg h0, quantumInteger_one, zpow_neg_one, mul_one]
  refine ⟨by simpa [quantumContent, content] using h1, ?_⟩
  have := quantumInteger_add h0 (-1) (-1)
  rw [h1, zpow_neg_one] at this
  rw [quantumContent, content, show ((0 : ℕ) : ℤ) - (2 : ℕ) = -1 + -1 by norm_num, this]
  ring

/-- At `q = 1` the quantum content is the content. -/
theorem quantumContent_one (c : ℕ × ℕ) : quantumContent (1 : K) c = content c :=
  if_pos rfl

/-- The quantum content of the next cell to the right. -/
theorem quantumContent_right (h0 : q ≠ 0) (i j : ℕ) :
    quantumContent q (i, j + 1) = 1 + q * quantumContent q (i, j) := by
  have := quantumInteger_add h0 1 ((j : ℤ) - i)
  rw [quantumInteger_one, zpow_one] at this
  rw [quantumContent, quantumContent, content, content, ← this]
  congr 1
  push_cast
  ring

/-- The quantum content of a cell in terms of the next cell below. -/
theorem quantumContent_below (h0 : q ≠ 0) (i j : ℕ) :
    quantumContent q (i, j) = 1 + q * quantumContent q (i + 1, j) := by
  have := quantumInteger_add h0 1 ((j : ℤ) - (i + 1))
  rw [quantumInteger_one, zpow_one] at this
  rw [quantumContent, quantumContent, content, content, Nat.cast_succ, ← this]
  congr 1
  ring

/-- The power `q ^ (j - i)` in terms of the quantum content of the cell `(i, j)`. -/
theorem one_add_mul_quantumContent (q : K) (c : ℕ × ℕ) :
    1 + (q - 1) * quantumContent q c = q ^ content c := by
  rw [quantumContent, sub_one_mul_quantumInteger, add_sub_cancel]

/-- The eigenvalue of the Murphy operators in the normalisation `σ ^ 2 = (s - s⁻¹) σ + 1`. -/
theorem mul_quantumContent_sq {s : K} (h0 : s ≠ 0) (h1 : s ^ 2 ≠ 1) (c : ℕ × ℕ) :
    s * quantumContent (s ^ 2) c = (s ^ (2 * content c) - 1) / (s - s⁻¹) := by
  have h2 : s - s⁻¹ ≠ 0 := fun h => h1 (by
    rw [sub_eq_zero] at h
    rw [pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ h0)
  rw [eq_div_iff h2, zpow_mul, zpow_ofNat, ← one_add_mul_quantumContent]
  field_simp
  ring

/-- At a generic parameter the quantum content determines the content. -/
theorem quantumContent_eq_iff (hq : IsGeneric q) (c d : ℕ × ℕ) :
    quantumContent q c = quantumContent q d ↔ content c = content d := by
  refine ⟨fun h => ?_, fun h => by rw [quantumContent, quantumContent, h]⟩
  by_contra hne
  have := quantumInteger_add hq.1 (content c) (content d - content c)
  rw [add_sub_cancel, show quantumInteger q (content d) = quantumInteger q (content c) from h.symm,
    left_eq_add, mul_eq_zero] at this
  rcases this with h' | h'
  · exact zpow_ne_zero _ hq.1 h'
  · exact hq.2 _ (sub_ne_zero.2 (Ne.symm hne)) h'

end Published.Hecke.QuantumContentSanity
