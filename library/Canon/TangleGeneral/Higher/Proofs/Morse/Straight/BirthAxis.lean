import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthDataForms

/-!
# The axes of aligned births

The axes of aligned births with given rows, oriented by the cubic term, which rise for slopes fill
a cone of the span: the vectors positive on the dual vector of the last row and on the last rows of
the slopes.  It contains this vector where the pairings are positive, so each axis is joined
straight to it, with the models on the way in the classes.  There the model is the square of the
distance from the span less the scaled squares of the rows before the last.

## Main results

* `TangleGeneral.Higher.axis_segment`: the straight segment of axes.
* `TangleGeneral.Higher.dotProduct_birthModelForm_dualRow`: the model over the dual vector.
* `TangleGeneral.Higher.contDiffAt_dualRow`: it varies smoothly.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d i : ℕ} {B : Matrix (Fin (i + 1)) (Fin d) ℝ}

/-- The dual vector is on its own side. -/
theorem dualRow_self_pos (hB : IsUnit (B * Bᵀ).det) (b : Fin (i + 1)) :
    0 < dualRow B b ⬝ᵥ dualRow B b :=
  dotProduct_self_pos fun h ↦ by
    simpa [h] using congrFun (mulVec_dualRow hB b) b

/-- The dual vector rises for a slope with positive pairing. -/
theorem mulVec_dualRow_last_pos {R : Matrix (Fin (i + 1)) (Fin d) ℝ} (h : PairsPositively R B) :
    0 < (R *ᵥ dualRow B (Fin.last i)) (Fin.last i) := by
  have hB := isUnit_det_mul_transpose h.isUnit_det
  have hc : (B * Bᵀ)⁻¹ *ᵥ Pi.single (Fin.last i) 1 ≠ 0 := fun e ↦ by
    simpa [dualRow, e] using congrFun (mulVec_dualRow hB (Fin.last i)) (Fin.last i)
  have := h _ hc
  rwa [mulVec_mulVec (Pi.single (Fin.last i) 1) (B * Bᵀ), mul_nonsing_inv _ hB, one_mulVec,
    dotProduct_single, mul_one, ← mulVec_mulVec] at this

/-- **The straight segment of axes to the dual vector** stays in the span and in the cone, and the
models along it are in the classes. -/
theorem axis_segment {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin (i + 1)) (Fin d) ℝ} {ε : ℝ}
    (h : ∀ l, PairsPositively (R l) B) (hB : IsUnit (B * Bᵀ).det) (hε : 0 < ε)
    (hε' : ε ≤ slopeScale R B) {v : Fin d → ℝ} (hv : rowProjection B *ᵥ v = v)
    (hpos : 0 < dualRow B (Fin.last i) ⬝ᵥ v) (hrise : ∀ l, 0 < (R l *ᵥ v) (Fin.last i)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := (1 - t) • v + t • dualRow B (Fin.last i)
    rowProjection B *ᵥ z = z ∧ 0 < dualRow B (Fin.last i) ⬝ᵥ z ∧
      (∀ l, 0 < (R l *ᵥ z) (Fin.last i)) ∧ IsAlignedBirthForm B z (birthModelForm ε B z) ∧
        ∀ l, IsSlopeForm (R l) B (birthModelForm ε B z) := by
  intro z
  have hfix : rowProjection B *ᵥ z = z := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, hv, rowProjection_mulVec_dualRow hB]
  have hz : 0 < dualRow B (Fin.last i) ⬝ᵥ z := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    exact (convex_Ioi (0 : ℝ)) hpos (dualRow_self_pos hB _) (sub_nonneg.2 ht.2) ht.1 (by ring)
  refine ⟨hfix, hz, fun l ↦ ?_, isAlignedBirthForm_birthModelForm hε hB hfix fun e ↦ by
    simp [e] at hz, fun l ↦ isSlopeForm_birthModelForm h l hε hε' z⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  exact (convex_Ioi (0 : ℝ)) (hrise l) (mulVec_dualRow_last_pos (h l)) (sub_nonneg.2 ht.2) ht.1
    (by ring)

/-- **The model over the dual vector**: the square of the distance from the span less the weighted
squares of the rows before the last. -/
theorem dotProduct_birthModelForm_dualRow (hB : IsUnit (B * Bᵀ).det) (ε : ℝ)
    (u w : Fin d → ℝ) :
    u ⬝ᵥ birthModelForm ε B (dualRow B (Fin.last i)) *ᵥ w = u ⬝ᵥ (w - rowProjection B *ᵥ w) -
      ε * ∑ a : Fin i, (B *ᵥ u) a.castSucc * (B *ᵥ w) a.castSucc := by
  have hb : ∀ x, Bᵀ *ᵥ (B *ᵥ dualRow B (Fin.last i)) ⬝ᵥ x = (B *ᵥ x) (Fin.last i) := fun x ↦ by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_dualRow hB, single_dotProduct, one_mul]
  have hsum : u ⬝ᵥ (Bᵀ * B) *ᵥ w = ∑ a, (B *ᵥ u) a * (B *ᵥ w) a := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    rfl
  have hq : B *ᵥ dualRow B (Fin.last i) ⬝ᵥ B *ᵥ dualRow B (Fin.last i) = 1 := by
    rw [mulVec_dualRow hB, single_dotProduct, one_mul, Pi.single_eq_same]
  rw [birthModelForm, slopeModel, add_mulVec, sub_mulVec, sub_mulVec, one_mulVec, smul_mulVec,
    smul_mulVec, vecMulVec_mulVec, hb, op_smul_eq_smul, hq, div_one, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul, hsum, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm u (Bᵀ *ᵥ _), hb, Fin.sum_univ_castSucc]
  ring

/-- **The dual vector is smooth** in the rows. -/
theorem contDiffAt_dualRow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : WithTop ℕ∞} {x : P} {B : P → Matrix (Fin (i + 1)) (Fin d) ℝ}
    (hB : ∀ a b, ContDiffAt ℝ r (fun y ↦ B y a b) x) (h : IsUnit (B x * (B x)ᵀ).det)
    (a : Fin (i + 1)) (b : Fin d) : ContDiffAt ℝ r (fun y ↦ dualRow (B y) a b) x := by
  simp only [dualRow, dotProduct, mulVec, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact ContDiffAt.sum fun c _ ↦
    (hB c b).mul (contDiffAt_inv_apply (contDiffAt_mul_apply hB fun a b ↦ hB b a) h c a)

end TangleGeneral.Higher
