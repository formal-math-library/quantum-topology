import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.FormPath

/-!
# Jets of straightened saddles in a meet

A straightened saddle at the origin in a meet is given by the starting frame `D` of its turn
scaled by the weights, the factors `a` which undo the scales and the form of its height over the
plane of `diag a · D`.  The form is matched, with one set of rows, with the last rows of `D` after
every matrix of the meet, and the two conditions of an end make the saddle thin in standard
intervals.

## Main definitions

* `TangleGeneral.Higher.JetData k n`: the data of jets.
* `TangleGeneral.Higher.IsMeetJet hj g q`: **the jets of a meet.**

## Main results

* `TangleGeneral.Higher.IsMeetJet.isMatchedForm_rows`: the form is matched with the rows of the
  frame itself.
* `TangleGeneral.Higher.IsMeetJet.exists_apply_row`: the rows of the frame take all values.
* `TangleGeneral.Higher.IsMeetJet.form_pos`, `IsMeetJet.form_neg`: the signs of the form.
-/

open Matrix Set Function

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {ι : Type*}

variable (k n) in
/-- **The data of jets**: a frame, factors and a form. -/
abbrev JetData : Type :=
  ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × (Fin (k + n) → ℝ) ×
    ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ)

/-- The symmetric matrix of a form. -/
def formMatrixOf (B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦ 2⁻¹ * (B (Pi.single a 1) (Pi.single b 1) + B (Pi.single b 1) (Pi.single a 1))

/-- It is symmetric. -/
theorem transpose_formMatrixOf (B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    (formMatrixOf B)ᵀ = formMatrixOf B :=
  Matrix.ext fun a b ↦ by simp [formMatrixOf, add_comm]

/-- It is linear in the form. -/
theorem formMatrixOf_smul (c : ℝ) (B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    formMatrixOf (c • B) = c • formMatrixOf B :=
  Matrix.ext fun a b ↦ by simp [formMatrixOf]; ring

/-- The last rows of a frame after a matrix. -/
def jetRows (hj : j ≤ n) (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) : Matrix (Fin j) (Fin (n + 1)) ℝ :=
  lastRows (g * D.toLinearMap.toMatrix') hj

/-- The rows of the frame itself. -/
theorem jetRows_one_mulVec (hj : j ≤ n) (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (v : Fin (n + 1) → ℝ) (i : Fin j) :
    (jetRows hj 1 D *ᵥ v) i = D v ⟨k + n - j + i, by omega⟩ := by
  rw [jetRows, Matrix.one_mul, lastRows_mulVec hj, LinearMap.toMatrix'_mulVec]
  rfl

/-- **The jets of a meet.** -/
structure IsMeetJet (hj : j ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (q : JetData k n) : Prop where
  /-- The factors are positive. -/
  pos : ∀ r, 0 < q.2.1 r
  /-- The form is matched with the rows after every matrix. -/
  exists_matched : ∃ β, ∀ i, IsMatchedForm (jetRows hj (g i) q.1) β (formMatrixOf q.2.2)
  /-- The folds fall with the squares of the rows. -/
  fold : ∀ v, v ≠ 0 →
    (∀ z, (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → q.1 z r = 0) →
      v ⬝ᵥ formMatrixOf q.2.2 *ᵥ z = 0) →
    ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j →
      v ⬝ᵥ formMatrixOf q.2.2 *ᵥ v + 6 * (q.2.1 r * q.1 v r) ^ 2 < 0
  /-- Low vectors over narrow rows are narrow off them. -/
  other : ∀ (v : Fin (n + 1) → ℝ) (Y : ℝ), (v, Y) ≠ 0 → 0 ≤ Y →
    (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |q.2.1 r * q.1 v r| ≤ 3 * Y) →
      v ⬝ᵥ formMatrixOf q.2.2 *ᵥ v ≤ 6 * Y ^ 2 →
        ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j → |q.2.1 r * q.1 v r| < Y

variable {hj : j ≤ n} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {q : JetData k n}
  (h : IsMeetJet hj g q) (hone : ∃ i, g i = 1)

include h hone

/-- **The form is matched with the rows of the frame**, paired with themselves. -/
theorem IsMeetJet.isMatchedForm_rows :
    IsMatchedForm (jetRows hj 1 q.1) (jetRows hj 1 q.1) (formMatrixOf q.2.2) := by
  obtain ⟨β, hβ⟩ := h.exists_matched
  obtain ⟨i, hi⟩ := hone
  have hb := hi ▸ hβ i
  obtain ⟨V, hV⟩ := hb.exists_neg
  exact isMatchedForm_of_signs hb.symm
    (fun u hu hne ↦ lt_of_not_ge fun hle ↦ by simpa [hu] using hb.slope u hne hle) hV

/-- The form is positive where the rows vanish. -/
theorem IsMeetJet.form_pos {v : Fin (n + 1) → ℝ} (hv : v ≠ 0)
    (hrows : ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → q.1 v r = 0) :
    0 < v ⬝ᵥ formMatrixOf q.2.2 *ᵥ v :=
  (h.isMatchedForm_rows hone).pos_of_mulVec_eq_zero (funext fun i ↦ by
    rw [jetRows_one_mulVec]
    exact hrows _ (by simp; omega)) hv

/-- It is negative on their orthogonal. -/
theorem IsMeetJet.form_neg {v : Fin (n + 1) → ℝ} (hv : v ≠ 0)
    (horth : ∀ z, (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → q.1 z r = 0) →
      v ⬝ᵥ formMatrixOf q.2.2 *ᵥ z = 0) :
    v ⬝ᵥ formMatrixOf q.2.2 *ᵥ v < 0 :=
  (h.isMatchedForm_rows hone).neg_of_orth hv fun z hz ↦ by
    rw [(h.isMatchedForm_rows hone).dotProduct_comm_mulVec]
    refine horth z fun r hr ↦ ?_
    have := congrFun hz ⟨(r : ℕ) + j - (k + n), by omega⟩
    rw [jetRows_one_mulVec] at this
    convert this using 2
    · exact Fin.ext (by simp; omega)
    · rfl

/-- **The rows of the frame take all values.** -/
theorem IsMeetJet.exists_apply_row (w : Fin (k + n) → ℝ) :
    ∃ v, ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → q.1 v r = w r := by
  have hm := h.isMatchedForm_rows hone
  obtain ⟨V, hV⟩ := hm.exists_neg
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (hm.isUnit_det_mul hV))
    fun i : Fin j ↦ w ⟨k + n - j + i, by omega⟩
  refine ⟨V *ᵥ c, fun r hr ↦ ?_⟩
  have := congrFun hc ⟨(r : ℕ) + j - (k + n), by omega⟩
  rw [← mulVec_mulVec, jetRows_one_mulVec] at this
  have e : (⟨k + n - j + ((r : ℕ) + j - (k + n)), by omega⟩ : Fin (k + n)) = r :=
    Fin.ext (by simp; omega)
  rwa [e] at this

end TangleGeneral.Higher

end
