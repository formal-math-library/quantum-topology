import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Slope
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Smooth

/-!
# Slopes at the top axis

At the top axis one row of the framing has no time, and the pairing with the slopes of the others
is only asked to be positive where this row vanishes.  When the row without time reads itself at a
large factor instead, the pairing is positive wherever the form is not.  So the allowed forms at
the top axis are those of slopes with this row, for all large factors.  On a framing of the plane
one such factor is a formula in the pairing, smooth where the block of the rows with time is
positive.

## Main definitions

* `TangleGeneral.Higher.timelessFactor T`: a factor for the row without time.

## Main results

* `TangleGeneral.Higher.updateRow_smul_mulVec_dotProduct`: the pairing with this row.
* `TangleGeneral.Higher.IsSlopeForm.pairing_pos_of_eq_zero`: the pairing where it vanishes.
* `TangleGeneral.Higher.exists_forall_isSlopeForm_updateRow`: **large factors allow the forms.**
* `TangleGeneral.Higher.pairing_timelessFactor`: the factor makes the pairing positive.
-/

open Matrix Set Metric
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ} {R B : Matrix (Fin j) (Fin d) ℝ} {H : Matrix (Fin d) (Fin d) ℝ} {a₀ : Fin j}

/-- **The pairing with a row which reads itself**: its square at the factor and the rest. -/
theorem updateRow_smul_mulVec_dotProduct (R B : Matrix (Fin j) (Fin d) ℝ) (a₀ : Fin j) (c : ℝ)
    (u : Fin d → ℝ) :
    R.updateRow a₀ (c • B a₀) *ᵥ u ⬝ᵥ B *ᵥ u =
      c * (B *ᵥ u) a₀ ^ 2 + ∑ a ∈ Finset.univ.erase a₀, (R *ᵥ u) a * (B *ᵥ u) a := by
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  congr 1
  · simp only [mulVec, updateRow_self, smul_dotProduct, smul_eq_mul, sq, mul_assoc]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [mulVec, updateRow_ne (Finset.ne_of_mem_erase ha)]

/-- Where the row vanishes the pairing is that of the others. -/
theorem IsSlopeForm.pairing_pos_of_eq_zero {c : ℝ}
    (h : IsSlopeForm (R.updateRow a₀ (c • B a₀)) B H) {u : Fin d → ℝ} (hu : u ≠ 0)
    (hle : u ⬝ᵥ H *ᵥ u ≤ 0) (h₀ : (B *ᵥ u) a₀ = 0) : 0 < R *ᵥ u ⬝ᵥ B *ᵥ u := by
  refine (h u hu hle).trans_eq ?_
  rw [updateRow_smul_mulVec_dotProduct, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), h₀]
  ring

/-- **Large factors allow a form** whose pairing is positive where it is not and the row
vanishes. -/
theorem exists_forall_isSlopeForm_updateRow
    (h : ∀ u, u ≠ 0 → u ⬝ᵥ H *ᵥ u ≤ 0 → (B *ᵥ u) a₀ = 0 → 0 < R *ᵥ u ⬝ᵥ B *ᵥ u) :
    ∃ c₀ : ℝ, ∀ c, c₀ ≤ c → IsSlopeForm (R.updateRow a₀ (c • B a₀)) B H := by
  set f : (Fin d → ℝ) → ℝ := fun u ↦ ∑ a ∈ Finset.univ.erase a₀, (R *ᵥ u) a * (B *ᵥ u) a with hf
  set g : (Fin d → ℝ) → ℝ := fun u ↦ (B *ᵥ u) a₀ ^ 2 with hg
  have hfc : Continuous f := by fun_prop
  have hgc : Continuous g := by fun_prop
  set S : Set (Fin d → ℝ) := sphere 0 1 ∩ {u | u ⬝ᵥ H *ᵥ u ≤ 0} ∩ {u | f u ≤ 0} with hS
  have hScpt : IsCompact S := ((isCompact_sphere _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)).inter_right (isClosed_le hfc continuous_const)
  have hpos : ∀ u ∈ S, 0 < g u := fun u hu ↦ by
    refine (sq_nonneg _).lt_of_ne' fun e ↦ ?_
    have e' : (B *ᵥ u) a₀ = 0 := pow_eq_zero_iff two_ne_zero |>.1 e
    have h' := h u (ne_of_mem_sphere hu.1.1 one_ne_zero) hu.1.2 e'
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), e', mul_zero, zero_add] at h'
    exact h'.not_ge hu.2
  obtain ⟨δ, hδ, hδS⟩ := hScpt.exists_forall_le' hgc.continuousOn hpos
  obtain ⟨M, hM⟩ := hScpt.bddBelow_image hfc.continuousOn
  refine ⟨max 1 ((|M| + 1) / δ), fun c hc u hu hle ↦ ?_⟩
  set t := ‖u‖⁻¹
  have ht : 0 < t := inv_pos.2 (norm_pos_iff.2 hu)
  have key : 0 < c * g (t • u) + f (t • u) := by
    by_cases hm : t • u ∈ S
    · have h₁ : |M| + 1 ≤ c * δ := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hc)
      have h₂ : c * δ ≤ c * g (t • u) :=
        mul_le_mul_of_nonneg_left (hδS _ hm) (zero_le_one.trans ((le_max_left _ _).trans hc))
      have h₃ : M ≤ f (t • u) := hM ⟨_, hm, rfl⟩
      linarith [neg_abs_le M]
    · have hf' : 0 < f (t • u) := by
        by_contra hf'
        refine hm ⟨⟨?_, ?_⟩, not_lt.1 hf'⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg ht.le,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
        · simp only [mem_ofPred_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos ht.le (mul_nonpos_of_nonneg_of_nonpos ht.le hle)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (zero_le_one.trans ((le_max_left _ _).trans hc)) (sq_nonneg _)) hf'
  rw [updateRow_smul_mulVec_dotProduct]
  have e₁ : g (t • u) = t ^ 2 * g u := by simp [hg, mulVec_smul, mul_pow]
  have e₂ : f (t • u) = t ^ 2 * f u := by
    simp only [hf, mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [e₁, e₂, show c * (t ^ 2 * g u) + t ^ 2 * f u = t ^ 2 * (c * g u + f u) by ring] at key
  exact pos_of_mul_pos_right key (sq_nonneg t)

section Factor

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The symmetrised block of the rows with time. -/
def timedBlock (T : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  T.submatrix Fin.succ Fin.succ + (T.submatrix Fin.succ Fin.succ)ᵀ

/-- **A factor of the row without time**: one and the bounds of its entries in the others by their
symmetrised blocks. -/
def timelessFactor (T : ι → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : ℝ :=
  1 + ∑ a, (timedBlock (T a))⁻¹.trace * ∑ b : Fin (m + 1), T a b.succ 0 ^ 2

/-- Where the row without time vanishes the pairing is that of the block, otherwise it has the
products with its entries. -/
theorem mulVec_dotProduct_eq_timed (T : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (z : Fin (m + 2) → ℝ) :
    T *ᵥ z ⬝ᵥ z = (T *ᵥ z) 0 * z 0 + (z 0 * ((fun b : Fin (m + 1) ↦ T b.succ 0) ⬝ᵥ z ∘ Fin.succ) +
      (z ∘ Fin.succ) ⬝ᵥ T.submatrix Fin.succ Fin.succ *ᵥ (z ∘ Fin.succ)) := by
  rw [dotProduct, Fin.sum_univ_succ]
  congr 1
  simp only [mulVec, dotProduct, Fin.sum_univ_succ (n := m + 1), submatrix_apply,
    Function.comp_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
    (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring)

/-- The values of the symmetrised block. -/
theorem dotProduct_timedBlock (T : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (w : Fin (m + 1) → ℝ) :
    w ⬝ᵥ timedBlock T *ᵥ w = 2 * (w ⬝ᵥ T.submatrix Fin.succ Fin.succ *ᵥ w) := by
  rw [timedBlock, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm w (w ᵥ* _),
    ← dotProduct_mulVec, two_mul]

variable {T : ι → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
  (h : ∀ a z, z ≠ 0 → z 0 = 0 → 0 < T a *ᵥ z ⬝ᵥ z)
include h

omit [Fintype ι] in
/-- The symmetrised block is positive. -/
theorem timedBlock_pos (a : ι) (w : Fin (m + 1) → ℝ) (hw : w ≠ 0) :
    0 < w ⬝ᵥ timedBlock (T a) *ᵥ w := by
  have hz := h a (Fin.cons 0 w) (fun e ↦ hw (funext fun b ↦ by simpa using congrFun e b.succ))
    (Fin.cons_zero ..)
  rw [mulVec_dotProduct_eq_timed, Fin.cons_zero, mul_zero, zero_mul, zero_add, zero_add,
    show Fin.cons (α := fun _ ↦ ℝ) 0 w ∘ Fin.succ = w from funext fun b ↦ Fin.cons_succ ..] at hz
  rw [dotProduct_timedBlock]
  exact mul_pos two_pos hz

omit [Fintype ι] in
/-- It is invertible. -/
theorem isUnit_det_timedBlock (a : ι) : IsUnit (timedBlock (T a)).det :=
  isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun x y e ↦ by_contra fun hne ↦
    (timedBlock_pos h a _ (sub_ne_zero.2 hne)).ne' (by
      rw [mulVec_sub, e, sub_self, dotProduct_zero]))

omit [Fintype ι] in
/-- The squares are bounded by the trace of its inverse and the block. -/
theorem dotProduct_self_le_timedBlock (a : ι) (w : Fin (m + 1) → ℝ) :
    w ⬝ᵥ w ≤ (timedBlock (T a))⁻¹.trace * (w ⬝ᵥ timedBlock (T a) *ᵥ w) :=
  dotProduct_self_le_trace_inv (by simp [timedBlock, add_comm])
    (timedBlock_pos h a) w

omit [Fintype ι] in
/-- This trace is positive. -/
theorem trace_timedBlock_inv_pos (a : ι) : 0 < (timedBlock (T a))⁻¹.trace := by
  have he : (Pi.single 0 1 : Fin (m + 1) → ℝ) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  exact pos_of_mul_pos_left
    ((dotProduct_self_pos he).trans_le (dotProduct_self_le_timedBlock h a _))
    (timedBlock_pos h a _ he).le

/-- **At the factor the pairing is positive.** -/
theorem pairing_timelessFactor (a : ι) (z : Fin (m + 2) → ℝ) (hz : z ≠ 0) :
    0 < (T a).updateRow 0 (timelessFactor T • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) 0) *ᵥ z ⬝ᵥ
      z := by
  have e := updateRow_smul_mulVec_dotProduct (T a) 1 0 (timelessFactor T) z
  rw [one_mulVec] at e
  rw [e, Finset.sum_erase_eq_sub (Finset.mem_univ _), ← dotProduct,
    mulVec_dotProduct_eq_timed, add_sub_cancel_left]
  set τ := (timedBlock (T a))⁻¹.trace
  set w := z ∘ Fin.succ
  set r : Fin (m + 1) → ℝ := fun b ↦ T a b.succ 0
  have hτ := trace_timedBlock_inv_pos h a
  have hww := dotProduct_self_le_timedBlock h a w
  rw [dotProduct_timedBlock] at hww
  rcases eq_or_ne (z 0) 0 with h0 | h0
  · have hw : w ≠ 0 := fun e ↦ hz (funext (Fin.cases h0 fun b ↦ congrFun e b))
    have := timedBlock_pos h a w hw
    rw [dotProduct_timedBlock] at this
    rw [h0]
    linarith
  have hsq : 0 ≤ (w + (τ * z 0) • r) ⬝ᵥ (w + (τ * z 0) • r) :=
    Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w r] at hsq
  have hc : 1 + τ * (r ⬝ᵥ r) ≤ timelessFactor T := by
    have := Finset.single_le_sum 
      (f := fun b ↦ (timedBlock (T b))⁻¹.trace * ∑ c : Fin (m + 1), T b c.succ 0 ^ 2)
      (fun b _ ↦ mul_nonneg (trace_timedBlock_inv_pos h b).le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ a)
    simp only [timelessFactor, r, dotProduct, sq, τ] at this ⊢
    exact add_le_add le_rfl this
  have hX : 0 ≤ τ * (2 * (z 0 * (r ⬝ᵥ w) + w ⬝ᵥ (T a).submatrix Fin.succ Fin.succ *ᵥ w) +
      τ * z 0 ^ 2 * (r ⬝ᵥ r)) := by linarith
  have hX' := nonneg_of_mul_nonneg_right hX hτ
  have h2 : 0 < z 0 ^ 2 := by positivity
  have hr : 0 ≤ r ⬝ᵥ r := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (r b)
  nlinarith [mul_le_mul_of_nonneg_right hc h2.le, mul_nonneg (mul_nonneg hτ.le h2.le) hr]

omit h

/-- **The factor is smooth** where the blocks are positive. -/
theorem contDiffAt_timelessFactor {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
    {T : P → ι → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hT : ∀ a b c, ContDiffAt ℝ ∞ (fun y ↦ T y a b c) x)
    (h : ∀ a z, z ≠ 0 → z 0 = 0 → 0 < T x a *ᵥ z ⬝ᵥ z) :
    ContDiffAt ℝ ∞ (fun y ↦ timelessFactor (T y)) x := by
  have hS : ∀ a b c, ContDiffAt ℝ ∞ (fun y ↦ timedBlock (T y a) b c) x := fun a b c ↦ by
    simp only [timedBlock, Matrix.add_apply, submatrix_apply, transpose_apply]
    exact (hT a _ _).add (hT a _ _)
  simp only [timelessFactor, Matrix.trace, Matrix.diag_apply]
  exact contDiffAt_const.add (ContDiffAt.sum fun a _ ↦ (ContDiffAt.sum fun b _ ↦
    contDiffAt_inv_apply (hS a) (isUnit_det_timedBlock h a) b b).mul
      (ContDiffAt.sum fun b _ ↦ (hT a _ _).pow 2))

end Factor

end TangleGeneral.Higher
