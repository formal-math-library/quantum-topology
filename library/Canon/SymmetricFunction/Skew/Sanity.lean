/-
Tests for skew Schur functions.
-/
import Canon.Lemmas.TopologicalVertex.SkewExpansion
import Canon.SymmetricFunction.LittlewoodRichardson
import Canon.SymmetricFunction.Schur.Sanity
import Canon.SymmetricFunction.Skew

/-!
# Tests for skew Schur functions

* `s_(μ/η)` is the combination of the Schur functions `s_α` with the Littlewood–Richardson
  coefficients `c^μ_(ηα)`, as in the source;
* `s_(μ/∅) = s_μ`, `s_(μ/μ) = 1`, and `0` when the second diagram is not contained in the first;
* values on small skew shapes, connected and disconnected.
-/

namespace SymmetricFunction.SkewSanity

open MvPolynomial YoungDiagram SymmetricFunction.Sanity

variable {R : Type*} [CommRing R]

/-- **The definition of the source**: `s_(μ/η) = ∑ c^μ_(ηα) s_α`, where `c^μ_(ηα)` is the coefficient
of `s_μ` in the product `s_η s_α`. -/
theorem skewSchur_eq_finsum_lrCoeff (μ η : YoungDiagram) :
    skewSchur R μ η = ∑ᶠ α, lrCoeff η α μ • schur R α :=
  TopologicalVertex.skewSchur_eq_finsum_lrCoeff μ η

/-- The empty diagram has no rows. -/
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  rowLen_eq fun j => by simp

/-- With nothing removed a skew Schur function is the Schur function. -/
theorem skewSchur_bot (μ : YoungDiagram) : skewSchur R μ ⊥ = schur R μ := by
  simp [skewSchur, schur, rowLen_bot]

/-- The function of a diagram modulo itself is `1`. -/
theorem skewSchur_self (μ : YoungDiagram) : skewSchur R μ μ = 1 := by
  rw [skewSchur, if_pos le_rfl, Matrix.det_of_isUpperTriangular]
  · simp [complete]
  · intro i j hij
    have hle := μ.rowLen_anti (j : ℕ) i (le_of_lt hij)
    have : (j : ℕ) < i := hij
    simp only [Matrix.of_apply, complete]
    rw [if_pos (by omega)]

/-- The function vanishes for a diagram that is not contained. -/
theorem skewSchur_of_not_le {μ η : YoungDiagram} (h : ¬ η ≤ μ) : skewSchur R μ η = 0 := by
  simp [skewSchur, h]

/-- Two boxes in a row do not fit in two boxes in a column. -/
theorem skewSchur_row_column :
    skewSchur R (ofRowLens [1, 1] (by decide)) (ofRowLens [2] (by decide)) = 0 :=
  skewSchur_of_not_le fun h => by
    have := h (show ((0, 1) : ℕ × ℕ) ∈ ofRowLens [2] (by decide) by simp [mem_ofRowLens])
    simp [mem_ofRowLens] at this

/-- A diagram of one box has one row of length one. -/
theorem rowLen_box (i : ℕ) :
    (ofRowLens [1] (by decide)).rowLen i = if i = 0 then 1 else 0 :=
  rowLen_eq fun j => by rcases i with _ | i <;> simp [mem_ofRowLens]

/-- The shape `(2, 1)/(1)` is two separate boxes and gives `h₁²`. -/
theorem skewSchur_two_boxes :
    skewSchur R (ofRowLens [2, 1] (by decide)) (ofRowLens [1] (by decide)) = X 0 * X 0 := by
  have hc : (ofRowLens [2, 1] (by decide)).colLen 0 = 2 := colLen_eq fun i => by
    rcases i with _ | _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [2, 1] (by decide)).rowLen 0 = 2 := rowLen_eq fun j => by
    rcases j with _ | _ | j <;> simp [mem_ofRowLens]
  have h1 : (ofRowLens [2, 1] (by decide)).rowLen 1 = 1 := rowLen_eq fun j => by
    rcases j with _ | j <;> simp [mem_ofRowLens]
  have hle : ofRowLens [1] (by decide) ≤ ofRowLens [2, 1] (by decide) := fun c hc' => by
    rcases c with ⟨_ | i, _ | j⟩ <;> simp_all [mem_ofRowLens]
  rw [skewSchur, if_pos hle, ← Matrix.det_submatrix_equiv_self (finCongr hc.symm),
    Matrix.det_fin_two]
  simp [h0, h1, rowLen_box, complete]

/-- The shape `(2, 2)/(1)` gives `h₁ h₂ - h₃`, the function of the hook `(2, 1)`. -/
theorem skewSchur_rotated_hook :
    skewSchur R (ofRowLens [2, 2] (by decide)) (ofRowLens [1] (by decide)) =
      schur R (ofRowLens [2, 1] (by decide)) := by
  have hc : (ofRowLens [2, 2] (by decide)).colLen 0 = 2 := colLen_eq fun i => by
    rcases i with _ | _ | i <;> simp [mem_ofRowLens]
  have h0 : (ofRowLens [2, 2] (by decide)).rowLen 0 = 2 := rowLen_eq fun j => by
    rcases j with _ | _ | j <;> simp [mem_ofRowLens]
  have h1 : (ofRowLens [2, 2] (by decide)).rowLen 1 = 2 := rowLen_eq fun j => by
    rcases j with _ | _ | j <;> simp [mem_ofRowLens]
  have hle : ofRowLens [1] (by decide) ≤ ofRowLens [2, 2] (by decide) := fun c hc' => by
    rcases c with ⟨_ | i, _ | j⟩ <;> simp_all [mem_ofRowLens]
  rw [schur_hook, skewSchur, if_pos hle, ← Matrix.det_submatrix_equiv_self (finCongr hc.symm),
    Matrix.det_fin_two]
  simp [h0, h1, rowLen_box, complete]
  ring

end SymmetricFunction.SkewSanity
