import Canon.Published3.Hyperbolic.ShimizuSequence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Tests for `Canon.Published3.Hyperbolic.ShimizuSequence`

Let `T` be the matrix of the translation `z ↦ z + w` and let `c` be the lower left entry of `M`.

* The second term of the sequence, by its entries; every term but the first has the trace `2` of a
  parabolic transformation.
* The lower left entries, multiplied by `w`, are squared in each step, up to sign.
* If `|w c| < 1` the sequence converges to `T`. If moreover `w c` is not zero its terms are all
  different, so `M` and `T` generate a group that is not discrete: this is Shimizu's lemma.
* If `c = 0` the sequence reaches `T` at the third term.
* For `w = 1` and the inversion `z ↦ -1 / z` the sequence does not converge to `T`.
-/

namespace Published3.Hyperbolic.ShimizuSequenceSanity

open Matrix Filter Topology

/-- The matrix of the translation `z ↦ z + w`. -/
def translationMatrix (w : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, w; 0, 1], by simp⟩

/-- The second term of the sequence, the conjugate of the translation by `M`, by its entries. -/
theorem shimizuSequence_one (w : ℂ) (M : SpecialLinearGroup (Fin 2) ℂ) :
    (shimizuSequence (translationMatrix w) M 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1 - w * M 0 0 * M 1 0, w * M 0 0 ^ 2; -(w * M 1 0 ^ 2), 1 + w * M 0 0 * M 1 0] := by
  have h := M.det_coe
  rw [det_fin_two] at h
  rw [shimizuSequence, shimizuSequence, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [translationMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

/-- The sequence can be started at any later term. -/
theorem shimizuSequence_add (T M : SpecialLinearGroup (Fin 2) ℂ) (m n : ℕ) :
    shimizuSequence T M (m + n) = shimizuSequence T (shimizuSequence T M m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, shimizuSequence, shimizuSequence, ih]

/-- The entries of a term, in terms of those of the term before. -/
theorem shimizuSequence_succ (w : ℂ) (M : SpecialLinearGroup (Fin 2) ℂ) (n : ℕ) :
    (shimizuSequence (translationMatrix w) M (n + 1) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1 - w * shimizuSequence (translationMatrix w) M n 0 0 *
            shimizuSequence (translationMatrix w) M n 1 0,
          w * shimizuSequence (translationMatrix w) M n 0 0 ^ 2;
        -(w * shimizuSequence (translationMatrix w) M n 1 0 ^ 2),
          1 + w * shimizuSequence (translationMatrix w) M n 0 0 *
            shimizuSequence (translationMatrix w) M n 1 0] := by
  rw [shimizuSequence_add, shimizuSequence_one]

/-- Every term but the first is parabolic: it has trace `2`. -/
theorem trace_shimizuSequence_succ (w : ℂ) (M : SpecialLinearGroup (Fin 2) ℂ) (n : ℕ) :
    Matrix.trace (shimizuSequence (translationMatrix w) M (n + 1) : Matrix (Fin 2) (Fin 2) ℂ) =
      2 := by
  rw [shimizuSequence_succ, trace_fin_two_of]
  ring

/-- The lower left entry of the `n`-th term, times `w`, has the absolute value `|w c| ^ 2 ^ n`. -/
theorem norm_mul_shimizuSequence (w : ℂ) (M : SpecialLinearGroup (Fin 2) ℂ) (n : ℕ) :
    ‖w * shimizuSequence (translationMatrix w) M n 1 0‖ = ‖w * M 1 0‖ ^ 2 ^ n := by
  induction n with
  | zero => simp [shimizuSequence]
  | succ n ih =>
    have h : w * shimizuSequence (translationMatrix w) M (n + 1) 1 0 =
        -(w * shimizuSequence (translationMatrix w) M n 1 0) ^ 2 := by
      rw [shimizuSequence_succ]
      simp
      ring
    rw [h, norm_neg, norm_pow, ih, ← pow_mul, ← pow_succ]

/-- The heart of Shimizu's lemma: if `|w c| < 1` the sequence converges to the translation. -/
theorem tendsto_shimizuSequence {w : ℂ} {M : SpecialLinearGroup (Fin 2) ℂ}
    (hc : ‖w * M 1 0‖ < 1) :
    Tendsto (fun n => (shimizuSequence (translationMatrix w) M n : Matrix (Fin 2) (Fin 2) ℂ)) atTop
      (𝓝 !![1, w; 0, 1]) := by
  set a := fun n => shimizuSequence (translationMatrix w) M n 0 0 with ha
  set c := fun n => w * shimizuSequence (translationMatrix w) M n 1 0 with hcn
  set r := ‖w * M 1 0‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hcr : ∀ n, ‖c n‖ = r ^ 2 ^ n := norm_mul_shimizuSequence w M
  have hc0 : Tendsto c atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [hcr]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hc).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ha1 : ∀ n, a (n + 1) = 1 - a n * c n := fun n => by
    simp only [ha, hcn, shimizuSequence_succ]
    simp
    ring
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, ‖a n‖ ≤ B := by
    refine ⟨max ‖a 0‖ (1 / (1 - r)), fun n => ?_⟩
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      set B := max ‖a 0‖ (1 / (1 - r))
      have h1 : 1 ≤ B * (1 - r) := (div_le_iff₀ (sub_pos.2 hc)).1 (le_max_right _ _)
      have h2 : ‖c n‖ ≤ r := (hcr n).trans_le (pow_le_of_le_one hr0 hc.le (by positivity))
      calc ‖a (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖a n * c n‖ := by
            rw [ha1]
            exact norm_sub_le _ _
        _ ≤ 1 + B * r := by
            rw [norm_one, norm_mul]
            gcongr
        _ ≤ B := by linarith
  have hac : Tendsto (fun n => a n * c n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hc0.norm.const_mul B)
    rw [norm_mul]
    gcongr
    exact hB n
  have ha0 : Tendsto a atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [ha1]
    simpa using hac.const_sub 1
  have hcc : Tendsto (fun n => w * shimizuSequence (translationMatrix w) M n 1 0 ^ 2) atTop
      (𝓝 0) := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have h1 : ∀ n, w * shimizuSequence (translationMatrix w) M n 1 0 ^ 2 = c n ^ 2 / w := by
        intro n
        simp only [hcn]
        field_simp
      simp only [h1]
      simpa using (hc0.pow 2).div_const w
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [shimizuSequence_succ]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 : ∀ n, w * shimizuSequence (translationMatrix w) M n 0 0 *
      shimizuSequence (translationMatrix w) M n 1 0 = a n * c n := fun n => by
    simp only [ha, hcn]
    ring
  fin_cases i <;> fin_cases j <;> simp [h1]
  · simpa using hac.const_sub 1
  · simpa using (ha0.pow 2).const_mul w
  · simpa using hcc.neg
  · simpa using hac.const_add 1

/-- Shimizu's lemma: if `0 < |w c| < 1` the terms of the sequence, which lie in the group generated
by `M` and the translation and converge to the translation, are all different. -/
theorem injective_shimizuSequence {w : ℂ} {M : SpecialLinearGroup (Fin 2) ℂ}
    (h0 : w * M 1 0 ≠ 0) (hc : ‖w * M 1 0‖ < 1) :
    Function.Injective (shimizuSequence (translationMatrix w) M) ∧
      ∀ n, shimizuSequence (translationMatrix w) M n ∈
        Subgroup.closure {M, translationMatrix w} := by
  constructor
  · intro m n h
    have h1 := norm_mul_shimizuSequence w M m
    rw [h, norm_mul_shimizuSequence] at h1
    exact Nat.pow_right_injective le_rfl
      (pow_right_injective₀ (norm_pos_iff.2 h0) hc.ne h1).symm
  · intro n
    induction n with
    | zero => exact Subgroup.subset_closure (Set.mem_insert _ _)
    | succ n ih =>
      exact mul_mem (mul_mem ih (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))
        (inv_mem ih)

/-- If `M` fixes the point `∞`, the sequence is constantly `T` from the third term on. -/
theorem shimizuSequence_of_lower_left_eq_zero (w : ℂ) {M : SpecialLinearGroup (Fin 2) ℂ}
    (hc : M 1 0 = 0) (n : ℕ) :
    shimizuSequence (translationMatrix w) M (n + 2) = translationMatrix w := by
  induction n with
  | zero =>
    have h : (shimizuSequence (translationMatrix w) M 2 : Matrix (Fin 2) (Fin 2) ℂ) =
        translationMatrix w := by
      rw [shimizuSequence_succ w M 1, shimizuSequence_one, hc]
      simp [translationMatrix]
    exact Subtype.ext h
  | succ n ih => rw [add_right_comm, shimizuSequence, ih, mul_inv_cancel_right]

/-- For the translation by `1` and the inversion `z ↦ -1 / z`, which generate the modular group, the
sequence does not converge to the translation. -/
theorem not_tendsto_shimizuSequence_inversion :
    ¬ Tendsto (fun n => (shimizuSequence (translationMatrix 1) ⟨!![0, -1; 1, 0], by simp⟩ n :
      Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 !![1, 1; 0, 1]) := by
  intro h
  have h1 := ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h 1) 0).const_mul 1).norm
  have h2 : ∀ n, ‖(1 : ℂ) * shimizuSequence (translationMatrix 1)
      ⟨!![0, -1; 1, 0], by simp⟩ n 1 0‖ = 1 :=
    fun n => (norm_mul_shimizuSequence 1 _ n).trans (by simp)
  have h3 := tendsto_nhds_unique (h1.congr h2) tendsto_const_nhds
  simp at h3

end Published3.Hyperbolic.ShimizuSequenceSanity
