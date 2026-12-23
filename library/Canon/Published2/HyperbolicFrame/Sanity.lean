/-
Tests for `Canon.Published2.HyperbolicFrame`: orthonormal frames of hyperbolic space.
-/
import Canon.Geometry.Hyperbolic.ThickThin.Sanity
import Canon.Published2.HyperbolicFrame

/-!
# Tests for the orthonormal frames of hyperbolic space

* The coordinate vectors `e₁, …, eₙ` are a frame at the point `e₀`.
* The isometries of hyperbolic space act simply transitively on the frames: a point and `n` vectors
  form a frame exactly if some isometry, which is then unique, sends `e₀, e₁, …, eₙ` to them
  (`isFrame_iff_existsUnique`).
* There is a frame at every point, and with the point it is a basis of Minkowski space (`eq_sum`).
-/

namespace Published2.HyperbolicFrame.Sanity

open Hyperboloid Hyperboloid.ThickThinSanity Matrix

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {u : Fin n → Fin (n + 1) → ℝ}

/-- The coordinate vectors are a frame at the base point. -/
theorem isFrame_single : IsFrame (Pi.single 0 1 : Fin (n + 1) → ℝ) fun i => Pi.single i.succ 1 where
  mem_upperSheet := single_zero_mem_upperSheet
  tangent i := by rw [minkowskiForm_single, if_neg (Fin.succ_ne_zero i).symm]
  orthonormal i j := by simp [minkowskiForm_single, Fin.succ_ne_zero]

/-- An isometry maps frames to frames. -/
theorem isFrame_mulVec (h : IsFrame x u) {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ lorentzGroup n) :
    IsFrame ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
      fun i => (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u i where
  mem_upperSheet := (hg.2 x).2 h.mem_upperSheet
  tangent i := by rw [hg.1, h.tangent]
  orthonormal i j := by rw [hg.1, h.orthonormal]

/-- The parallel transport of a frame along a geodesic is a frame, so there is a frame at every
point. -/
theorem isFrame_parallelTransport (h : IsFrame x u) {y : Fin (n + 1) → ℝ} (hy : y ∈ upperSheet n) :
    IsFrame y fun i => parallelTransport y x (u i) where
  mem_upperSheet := hy
  tangent i := minkowskiForm_parallelTransport hy.1
    (by linarith [minkowskiForm_le_neg_one hy h.mem_upperSheet]) _
  orthonormal i j := by
    rw [minkowskiForm_parallelTransport_parallelTransport hy h.mem_upperSheet (h.tangent i)
      (h.tangent j), h.orthonormal]

/-- The form is additive in its first argument for finite sums. -/
theorem minkowskiForm_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℝ) : minkowskiForm (∑ i ∈ s, f i) w = ∑ i ∈ s, minkowskiForm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkowskiForm]
  | insert i s hi ih => rw [Finset.sum_insert hi, minkowskiForm_add_left, ih, Finset.sum_insert hi]

/-- The products of a linear combination of a frame and its point with the vectors of the frame are
the coefficients. -/
theorem minkowskiForm_combination (h : IsFrame x u) (a : ℝ) (b : Fin n → ℝ) :
    minkowskiForm (a • x + ∑ i, b i • u i) x = -a ∧
      ∀ j, minkowskiForm (a • x + ∑ i, b i • u i) (u j) = b j := by
  refine ⟨?_, fun j => ?_⟩
  · simp [minkowskiForm_add_left, minkowskiForm_sum_left, minkowskiForm_smul_left,
      h.mem_upperSheet.1, minkowskiForm_comm (u _) x, h.tangent]
  · simp [minkowskiForm_add_left, minkowskiForm_sum_left, minkowskiForm_smul_left, h.tangent,
      h.orthonormal]

/-- The matrix with the columns `x, u₀, …, uₙ₋₁`. -/
def columns (x : Fin (n + 1) → ℝ) (u : Fin n → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Matrix.of (Fin.cons x u))ᵀ

/-- Its product with a vector. -/
theorem columns_mulVec (x : Fin (n + 1) → ℝ) (u : Fin n → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    columns x u *ᵥ v = v 0 • x + ∑ i, v i.succ • u i := by
  rw [Matrix.mulVec_eq_sum, Fin.sum_univ_succ]
  simp [columns, op_smul_eq_smul]
  rfl

/-- For a frame this matrix keeps the form. -/
theorem minkowskiForm_columns (h : IsFrame x u) (v w : Fin (n + 1) → ℝ) :
    minkowskiForm (columns x u *ᵥ v) (columns x u *ᵥ w) = minkowskiForm v w := by
  obtain ⟨h0, h1⟩ := minkowskiForm_combination h (v 0) fun i => v i.succ
  rw [columns_mulVec, columns_mulVec, minkowskiForm_comm, minkowskiForm_add_left,
    minkowskiForm_sum_left, minkowskiForm_smul_left, minkowskiForm_comm x, h0]
  simp only [minkowskiForm_smul_left, minkowskiForm_comm (u _), h1]
  rw [minkowskiForm]
  simp only [mul_comm]
  ring

/-- For a frame this matrix is invertible. -/
theorem isUnit_columns (h : IsFrame x u) : IsUnit (columns x u) := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro v hv
  refine eq_zero_of_minkowskiForm_eq_zero v fun w => ?_
  rw [← minkowskiForm_columns h, ← Matrix.mulVecLin_apply, hv]
  simp [minkowskiForm]

/-- **The isometries act simply transitively on the frames**: a point and `n` vectors are a frame
exactly if an isometry sends the coordinate vectors to them, and this isometry is unique. -/
theorem isFrame_iff_existsUnique :
    IsFrame x u ↔ ∃! g : GL (Fin (n + 1)) ℝ, g ∈ lorentzGroup n ∧
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1 = x ∧
        ∀ i, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single i.succ 1 = u i := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : columns x u *ᵥ Pi.single 0 1 = x := Matrix.mulVec_single_one _ _
    have h1 (i : Fin n) : columns x u *ᵥ Pi.single i.succ 1 = u i := Matrix.mulVec_single_one _ _
    refine ⟨(isUnit_columns h).unit, ⟨mem_lorentzGroup_of_pos (minkowskiForm_columns h) ?_, h0,
      h1⟩, ?_⟩
    · rw [IsUnit.unit_spec, h0]
      exact h.mem_upperSheet.2
    · rintro g ⟨-, hg0, hg1⟩
      refine Units.ext (Matrix.ext_of_mulVec_single fun i => ?_)
      induction i using Fin.cases with
      | zero => exact hg0.trans h0.symm
      | succ i => exact (hg1 i).trans (h1 i).symm
  · rintro ⟨g, ⟨hg, rfl, hg'⟩, -⟩
    obtain rfl : _ = u := funext hg'
    exact isFrame_mulVec isFrame_single hg

/-- Every vector of Minkowski space is a linear combination of a point and the vectors of a frame at
it, with the products as coefficients. -/
theorem eq_sum (h : IsFrame x u) (v : Fin (n + 1) → ℝ) :
    v = -minkowskiForm v x • x + ∑ i, minkowskiForm v (u i) • u i := by
  obtain ⟨w, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (isUnit_columns h) v
  obtain ⟨h0, h1⟩ := minkowskiForm_combination h (w 0) fun i => w i.succ
  rw [columns_mulVec, h0, neg_neg]
  simp only [h1]

/-- In the hyperbolic line a frame at `(cosh t, sinh t)` is the unit tangent vector
`(sinh t, cosh t)`. -/
theorem isFrame_line (t : ℝ) :
    IsFrame ![Real.cosh t, Real.sinh t] fun _ : Fin 1 => ![Real.sinh t, Real.cosh t] where
  mem_upperSheet := by
    refine ⟨?_, Real.cosh_pos t⟩
    rw [minkowskiForm_two]
    linarith [Real.cosh_sq t]
  tangent _ := by rw [minkowskiForm_two]; ring
  orthonormal i j := by
    rw [minkowskiForm_two, if_pos (Subsingleton.elim i j)]
    linarith [Real.cosh_sq t]

end Published2.HyperbolicFrame.Sanity
