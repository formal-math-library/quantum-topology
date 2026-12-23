import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Links3.Hyperbolic.FutureCone
import Canon.LinearAlgebra.BilinearForm.TimeOrientation
import Canon.Published3.Hyperbolic.FutureCone

/-!
# Tests for the future cone of Minkowski space

A time-like vector lies in the future cone; light-like, space-like and past vectors do not. The cone
is open and closed under sums and positive multiples. Of a time-like vector and its opposite exactly
one lies in it, so that the cone is a time orientation of Minkowski space. Two future vectors have a
negative product. Each ray of the cone meets the hyperboloid model of hyperbolic space in one point.
-/

namespace Published3.Hyperbolic

open Hyperboloid

variable {n : ℕ}

/-- The vector `(3, 1, 2, 0)` lies in the future cone of `ℝ⁴`. -/
theorem mem_futureCone_example : (![3, 1, 2, 0] : Fin 4 → ℝ) ∈ futureCone 3 := by
  refine ⟨?_, by simp⟩
  rw [lorentzForm_eq]
  simp [Fin.sum_univ_succ]
  norm_num

/-- The light-like vector `(1, 1, 0, 0)`, the space-like vector `(1, 2, 0, 0)` and the past vector
`(-3, 1, 2, 0)` do not lie in the future cone. -/
theorem notMem_futureCone_example : (![1, 1, 0, 0] : Fin 4 → ℝ) ∉ futureCone 3 ∧
    (![1, 2, 0, 0] : Fin 4 → ℝ) ∉ futureCone 3 ∧ (![-3, 1, 2, 0] : Fin 4 → ℝ) ∉ futureCone 3 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.1
    rw [lorentzForm_eq] at this
    simp [Fin.sum_univ_succ] at this
  · have := h.1
    rw [lorentzForm_eq] at this
    simp [Fin.sum_univ_succ] at this
  · have := h.2
    simp at this
    linarith

/-- The form is the square for the product `minkowskiForm` of the hyperboloid model. -/
theorem lorentzForm_eq_minkowskiForm (X : Fin (n + 1) → ℝ) :
    lorentzForm n X = minkowskiForm X X := by
  simp only [lorentzForm_eq, minkowskiForm, pow_two]
  ring

/-- A positive multiple of a future vector is a future vector. -/
theorem smul_mem_futureCone {X : Fin (n + 1) → ℝ} (hX : X ∈ futureCone n) {c : ℝ} (hc : 0 < c) :
    c • X ∈ futureCone n := by
  refine ⟨?_, mul_pos hc hX.2⟩
  rw [QuadraticMap.map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (mul_pos hc hc) hX.1

/-- The sum of two future vectors is a future vector. -/
theorem add_mem_futureCone {X Y : Fin (n + 1) → ℝ} (hX : X ∈ futureCone n)
    (hY : Y ∈ futureCone n) : X + Y ∈ futureCone n := by
  have h := smul_mem_futureCone (convex_futureCone hX hY (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) two_pos
  rwa [smul_add, smul_smul, smul_smul, mul_one_div_cancel two_ne_zero, one_smul, one_smul] at h

/-- The future cone is open. -/
theorem isOpen_futureCone : IsOpen (futureCone n) :=
  (isOpen_lt continuous_lorentzForm continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply 0))

/-- A vector is time-like if and only if it or its opposite is a future vector. -/
theorem lorentzForm_neg_iff (X : Fin (n + 1) → ℝ) :
    lorentzForm n X < 0 ↔ X ∈ futureCone n ∨ -X ∈ futureCone n := by
  have hneg : lorentzForm n (-X) = lorentzForm n X := QuadraticMap.map_neg _ X
  refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1) fun h => hneg ▸ h.1⟩
  rcases lt_trichotomy (X 0) 0 with h0 | h0 | h0
  · exact Or.inr ⟨hneg.symm ▸ h, by simpa using h0⟩
  · rw [lorentzForm_eq, h0] at h
    have : 0 ≤ ∑ i : Fin n, X i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  · exact Or.inl ⟨h, h0⟩

/-- No vector and its opposite are both future vectors. -/
theorem neg_notMem_futureCone {X : Fin (n + 1) → ℝ} (hX : X ∈ futureCone n) :
    -X ∉ futureCone n := fun h => by
  have h1 := h.2
  rw [Pi.neg_apply] at h1
  linarith [hX.2]

/-- The product of two future vectors is negative. -/
theorem minkowskiForm_neg_of_mem_futureCone {X Y : Fin (n + 1) → ℝ} (hX : X ∈ futureCone n)
    (hY : Y ∈ futureCone n) : minkowskiForm X Y < 0 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => X i.succ)
    fun i => Y i.succ
  have h1 := hX.1
  have h2 := hY.1
  rw [lorentzForm_eq] at h1 h2
  have h3 : (∑ i : Fin n, X i.succ * Y i.succ) ^ 2 < (X 0 * Y 0) ^ 2 := by
    refine hcs.trans_lt ?_
    rw [mul_pow]
    exact mul_lt_mul'' (by linarith) (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h4 := lt_of_pow_lt_pow_left₀ 2 (mul_pos hX.2 hY.2).le h3
  rw [minkowskiForm]
  linarith

/-- In the plane, the future cone is the set of the `(t, x)` with `|x| < t`. -/
theorem mem_futureCone_one_iff (t x : ℝ) : ![t, x] ∈ futureCone 1 ↔ |x| < t := by
  simp [mem_futureCone_iff_norm_lt, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- **The future cone is a time orientation** of Minkowski space: it is one of the two connected
components of the set of time-like vectors. -/
theorem exists_timeOrientation (n : ℕ) :
    ∃ o : MinkowskiSpace.TimeOrientation (n + 1), o.cone = futureCone n := by
  have h : futureCone n = MinkowskiSpace.futureCone n := by
    ext X
    exact and_comm.trans (and_congr_right' (by rw [lorentzForm_eq_neg_form, neg_lt_zero]))
  refine ⟨⟨futureCone n, Pi.single 0 1, MinkowskiSpace.single_zero_mem_futureCone.2, ?_⟩, rfl⟩
  rw [h]
  exact (MinkowskiSpace.connectedComponentIn_of_mem_futureCone
    MinkowskiSpace.single_zero_mem_futureCone).symm

/-- A vector is in the future cone exactly when its ray meets the hyperboloid model of hyperbolic
space in one point. -/
theorem mem_futureCone_iff_existsUnique (X : Fin (n + 1) → ℝ) :
    X ∈ futureCone n ↔ ∃! c : ℝ, 0 < c ∧ c • X ∈ sheet n := by
  have h (c : ℝ) : c • X ∈ sheet n ↔ c ^ 2 * lorentzForm n X = -1 ∧ 0 < c * X 0 := by
    rw [pow_two, ← smul_eq_mul (c * c), ← QuadraticMap.map_smul]
    rfl
  simp only [h]
  constructor
  · intro hX
    have h1 := (h _).1 (inv_sqrt_smul_mem_sheet hX)
    have h2 : 0 < (√(-lorentzForm n X))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 hX.1))
    refine ⟨_, ⟨h2, h1⟩, fun c hc => ?_⟩
    have h3 := hc.2.1.trans h1.1.symm
    rw [mul_left_inj' hX.1.ne] at h3
    exact (pow_left_inj₀ hc.1.le h2.le two_ne_zero).1 h3
  · rintro ⟨c, ⟨hc, h1, h2⟩, -⟩
    exact ⟨neg_of_mul_neg_right (h1 ▸ neg_one_lt_zero) (sq_nonneg c), pos_of_mul_pos_right h2 hc.le⟩

end Published3.Hyperbolic
