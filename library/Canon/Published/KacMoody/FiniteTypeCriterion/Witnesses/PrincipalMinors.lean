/-
Vinberg's criterion and principal minors.
-/
import Canon.Published.KacMoody.FiniteTypeCriterion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vinberg's criterion and principal minors

For a real square matrix with non-positive entries off the diagonal, some positive vector has a
positive image exactly when all principal minors are positive.

## Main results

* `Published.KacMoody.FiniteTypeCriterion.nonneg_of_mulVec_nonneg`: if `A v` has no negative
  coordinate, neither has `v`.
* `Published.KacMoody.finiteTypeCriterion_iff_minors_pos`: the equivalence with the positivity of
  the principal minors.
-/

namespace Published.KacMoody

open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J] {A : Matrix I I ℝ}

/-- If `A` has non-positive entries off the diagonal and satisfies Vinberg's criterion, a vector
whose image has no negative coordinate has no negative coordinate. -/
theorem FiniteTypeCriterion.nonneg_of_mulVec_nonneg (h : FiniteTypeCriterion A)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) {v : I → ℝ} (hv : ∀ i, 0 ≤ (A *ᵥ v) i) (i : I) : 0 ≤ v i := by
  obtain ⟨u, hu, hAu⟩ := h
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun j => v j / u j) ⟨i, Finset.mem_univ i⟩
  have hmin : ∀ j, v k / u k * u j ≤ v j := fun j =>
    (le_div_iff₀ (hu j)).1 (hk j (Finset.mem_univ j))
  by_contra hneg
  have hm : v k / u k < 0 :=
    lt_of_le_of_lt (hk i (Finset.mem_univ i)) (div_neg_of_neg_of_pos (not_le.1 hneg) (hu i))
  refine absurd (hv k) (not_le.2 ?_)
  calc (A *ᵥ v) k ≤ v k / u k * (A *ᵥ u) k := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_ne k j with rfl | hkj
        · rw [mul_left_comm, div_mul_cancel₀ _ (hu k).ne']
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonpos_left (hmin j) (hA k j hkj)
    _ < 0 := mul_neg_of_neg_of_pos hm (hAu k)

/-- The determinant of such a matrix is positive. -/
theorem FiniteTypeCriterion.det_pos [DecidableEq I] (h : FiniteTypeCriterion A)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) : 0 < A.det := by
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t • (1 : Matrix I I ℝ) + (1 - t) • A).det ≠ 0 := by
    rintro t ⟨h0, h1⟩ hdet
    obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hcrit : FiniteTypeCriterion (t • (1 : Matrix I I ℝ) + (1 - t) • A) := by
      obtain ⟨u, hu, hAu⟩ := h
      refine ⟨u, hu, fun i => ?_⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases h0.eq_or_lt with rfl | hpos
      · simpa using hAu i
      · exact add_pos_of_pos_of_nonneg (mul_pos hpos (hu i))
          (mul_nonneg (sub_nonneg.2 h1) (hAu i).le)
    have hoff : ∀ i j, i ≠ j → (t • (1 : Matrix I I ℝ) + (1 - t) • A) i j ≤ 0 := by
      intro i j hij
      simpa [Matrix.one_apply_ne hij] using
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (hA i j hij)
    refine hv (funext fun i => le_antisymm ?_ ?_)
    · simpa using hcrit.nonneg_of_mulVec_nonneg hoff (v := -v)
        (by simp [Matrix.mulVec_neg, hzero]) i
    · exact hcrit.nonneg_of_mulVec_nonneg hoff (v := v) (by simp [hzero]) i
  have hcont : Continuous fun t : ℝ => (t • (1 : Matrix I I ℝ) + (1 - t) • A).det := by
    fun_prop
  by_contra hle
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa using not_lt.1 hle, by simp⟩)
  exact key t ht h0

/-- The criterion passes to principal submatrices. -/
theorem FiniteTypeCriterion.submatrix (h : FiniteTypeCriterion A) (hA : ∀ i j, i ≠ j → A i j ≤ 0)
    {f : J → I} (hf : Function.Injective f) : FiniteTypeCriterion (A.submatrix f f) := by
  classical
  obtain ⟨u, hu, hAu⟩ := h
  refine ⟨u ∘ f, fun j => hu (f j), fun j => lt_of_lt_of_le (hAu (f j)) ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [← Finset.sum_image (s := Finset.univ) (g := f) (f := fun i => A (f j) i * u i)
    fun a _ b _ hab => hf hab]
  refine neg_le_neg_iff.1 ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ hi => ?_
  have hne : f j ≠ i := fun hji => hi (hji ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
  exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hA _ _ hne) (hu i).le)

/-- Reindexing an index type does not change the criterion. -/
theorem FiniteTypeCriterion.of_reindex (e : I ≃ J) {A : Matrix I I ℝ}
    (h : FiniteTypeCriterion (A.submatrix e.symm e.symm)) : FiniteTypeCriterion A := by
  obtain ⟨u, hu, hAu⟩ := h
  refine ⟨u ∘ e, fun i => hu (e i), fun i => ?_⟩
  have := hAu (e i)
  rw [Matrix.submatrix_mulVec_equiv] at this
  simpa using this

/-- A matrix indexed by `0, …, n - 1` with non-positive entries off the diagonal whose principal
minors are positive satisfies the criterion. -/
theorem FiniteTypeCriterion.of_minors_pos_fin : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, i ≠ j → A i j ≤ 0) →
    (∀ (k : ℕ) (f : Fin k → Fin n), Function.Injective f → 0 < (A.submatrix f f).det) →
    FiniteTypeCriterion A
  | 0, _, _, _ => ⟨1, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, A, hA, hminor => by
    set B : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ with hB
    have hBoff : ∀ i j, i ≠ j → B i j ≤ 0 := fun i j hij =>
      hA _ _ fun h => hij (Fin.succ_injective _ h)
    have hBcrit : FiniteTypeCriterion B := of_minors_pos_fin n B hBoff fun k f hf =>
      hminor k (Fin.succ ∘ f) ((Fin.succ_injective n).comp hf)
    have hBdet : 0 < B.det := hBcrit.det_pos hBoff
    have hAdet : 0 < A.det := hminor (n + 1) id Function.injective_id
    -- the vector `w = (1, x)` whose image is concentrated in the first coordinate
    set x : Fin n → ℝ := B⁻¹ *ᵥ fun i => -A i.succ 0 with hx
    have hBx : B *ᵥ x = fun i => -A i.succ 0 := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hBdet.ne'),
        Matrix.one_mulVec]
    have hx0 : ∀ i, 0 ≤ x i := hBcrit.nonneg_of_mulVec_nonneg hBoff fun i => by
      rw [hBx]; exact neg_nonneg.2 (hA _ _ (Fin.succ_ne_zero i))
    set w : Fin (n + 1) → ℝ := Fin.cons 1 x with hw
    have hcons : ∀ (a : ℝ) (y : Fin n → ℝ) (i : Fin (n + 1)),
        (A *ᵥ (Fin.cons a y : Fin (n + 1) → ℝ)) i = A i 0 * a + ∑ j, A i (Fin.succ j) * y j := by
      intro a y i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hAw : ∀ i : Fin n, (A *ᵥ w) i.succ = 0 := by
      intro i
      have : ∑ j, A i.succ (Fin.succ j) * x j = (B *ᵥ x) i := rfl
      rw [hw, hcons, this, hBx, mul_one, add_neg_cancel]
    have hd : 0 < (A *ᵥ w) 0 := by
      have h1 : (A.updateCol 0 (A *ᵥ w)).det = A.det := by
        rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
          Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [hw]
      have h2 : (A.updateCol 0 (A *ᵥ w)).det = (A *ᵥ w) 0 * B.det := by
        rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
        · simp [hB, Matrix.submatrix]
        · intro i _ hi
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
          simp [hAw]
        · simp
      exact (mul_pos_iff_of_pos_right hBdet).1 (h2 ▸ h1 ▸ hAdet)
    -- add a small multiple of a positive vector for `B`
    obtain ⟨u, hu, hBu⟩ := hBcrit
    set c : ℝ := -∑ j, A 0 (Fin.succ j) * u j with hc
    have hc0 : 0 ≤ c := neg_nonneg.2 (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (hA _ _ (Fin.succ_ne_zero j).symm) (hu j).le)
    set ε : ℝ := (A *ᵥ w) 0 / (c + 1) with hε
    have hε0 : 0 < ε := div_pos hd (by positivity)
    have hεc : ε * c < (A *ᵥ w) 0 := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    refine ⟨w + ε • (Fin.cons 0 u : Fin (n + 1) → ℝ), fun i => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [hw]
      · simpa [hw] using add_pos_of_nonneg_of_pos (hx0 j) (mul_pos hε0 (hu j))
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hcons 0 u,
        smul_eq_mul]
      refine Fin.cases ?_ (fun j => ?_) i
      · have : ∑ j, A 0 (Fin.succ j) * u j = -c := by rw [hc, neg_neg]
        rw [this]
        linarith
      · have : ∑ k, A j.succ (Fin.succ k) * u k = (B *ᵥ u) j := rfl
        rw [this, hAw, mul_zero, zero_add, zero_add]
        exact mul_pos hε0 (hBu j)

/-- **Vinberg's criterion and principal minors.**  For a real square matrix with non-positive
entries off the diagonal, some positive vector has a positive image exactly when all principal
minors are positive. -/
theorem finiteTypeCriterion_iff_minors_pos [DecidableEq I] (hA : ∀ i j, i ≠ j → A i j ≤ 0) :
    FiniteTypeCriterion A ↔
      ∀ s : Finset I, 0 < (A.submatrix (fun i : s => (i : I)) (fun i : s => (i : I))).det := by
  constructor
  · intro h s
    exact (h.submatrix hA Subtype.val_injective).det_pos fun i j hij =>
      hA _ _ fun h => hij (Subtype.ext h)
  · intro h
    refine FiniteTypeCriterion.of_reindex (Fintype.equivFin I) (.of_minors_pos_fin _ _
      (fun i j hij => hA _ _ fun h => hij ((Fintype.equivFin I).symm.injective h))
      fun k f hf => ?_)
    set g : Fin k → I := (Fintype.equivFin I).symm ∘ f with hg
    have hginj : Function.Injective g := (Fintype.equivFin I).symm.injective.comp hf
    let e : Fin k ≃ (Finset.univ.image g : Finset I) :=
      (Equiv.ofInjective g hginj).trans (Equiv.subtypeEquivRight fun i => by simp)
    have := h (Finset.univ.image g)
    rw [← Matrix.det_submatrix_equiv_self e] at this
    exact this

end Published.KacMoody
