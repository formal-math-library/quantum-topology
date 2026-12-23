import Canon.TangleGeneral.Higher.Proofs.Classes.Slope
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthDataForms

/-!
# The cone of the axes of births over a slope

A slope pairs rows `R` with the rows `B` of a framing.  The axes of births which rise for it lie in
the span of `B`, on the side of the vector dual to the last row of `B`, and there the last row of
`R` is positive.  Where the pairing is positive on the span, the dual vector itself is such an
axis.

At a birth the directions that are negative or killed are the span of the rows of its framing.  So
a condition of slope asked where the Hessian is not positive holds on this span, and a unit vector
of the kernel rises exactly when the axis is in the cone.

## Main definitions

* `TangleGeneral.Higher.slopeCone R B`: the cone.

## Main results

* `TangleGeneral.Higher.PairsPositively.dualRow_mem_slopeCone`: it contains the dual vector.
* `TangleGeneral.Higher.isFoldSlope_iff`: the slope condition at a birth over its rows and axis.
* `TangleGeneral.Higher.isBirth_and_isFoldSlope_of_isAlignedBirthForm`: births over points of the
  cone.
-/

open Matrix Set CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {d i : ℕ}

/-- The axes of births over rows `R` and `B`: the vectors of the span of `B` on the side of the
vector dual to its last row on which the last row of `R` is positive. -/
def slopeCone (R B : Matrix (Fin (i + 1)) (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {v | rowProjection B *ᵥ v = v ∧ 0 < (R *ᵥ v) (Fin.last i) ∧
    0 < dualRow B (Fin.last i) ⬝ᵥ v}

variable {R B : Matrix (Fin (i + 1)) (Fin d) ℝ} {v : Fin d → ℝ}

/-- An axis is not zero. -/
theorem ne_zero_of_mem_slopeCone (hv : v ∈ slopeCone R B) : v ≠ 0 := fun e ↦ by
  simpa [e] using hv.2.2

/-- The pairing at the dual vector of the last row is the last row of `R`. -/
theorem dotProduct_mulVec_dualRow (hB : IsUnit (B * Bᵀ).det) :
    R *ᵥ dualRow B (Fin.last i) ⬝ᵥ B *ᵥ dualRow B (Fin.last i) =
      (R *ᵥ dualRow B (Fin.last i)) (Fin.last i) := by
  rw [mulVec_dualRow hB, dotProduct_single, mul_one]

/-- **The dual vector is an axis** where the pairing at it is positive. -/
theorem dualRow_mem_slopeCone (hB : IsUnit (B * Bᵀ).det)
    (h : 0 < R *ᵥ dualRow B (Fin.last i) ⬝ᵥ B *ᵥ dualRow B (Fin.last i)) :
    dualRow B (Fin.last i) ∈ slopeCone R B := by
  refine ⟨rowProjection_mulVec_dualRow hB _, dotProduct_mulVec_dualRow hB ▸ h,
    dotProduct_self_pos fun e ↦ ?_⟩
  simpa [e] using congrFun (mulVec_dualRow hB (Fin.last i)) (Fin.last i)

/-- A positive pairing on the span is positive at every vector of it. -/
theorem PairsPositively.pos (h : PairsPositively R B) {u : Fin d → ℝ}
    (hu : rowProjection B *ᵥ u = u) (hu0 : u ≠ 0) : 0 < R *ᵥ u ⬝ᵥ B *ᵥ u := by
  have e : Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ u)) = u := by
    rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, hu]
  have hp := h ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ u)) fun h0 ↦ hu0 (by rw [← e, h0, mulVec_zero])
  simpa only [← mulVec_mulVec, e] using hp

/-- **A positive pairing on the span puts the dual vector in the cone.** -/
theorem PairsPositively.dualRow_mem_slopeCone (h : PairsPositively R B) :
    dualRow B (Fin.last i) ∈ slopeCone R B := by
  have hB := isUnit_det_mul_transpose h.isUnit_det
  refine TangleGeneral.Higher.dualRow_mem_slopeCone hB
    (h.pos (rowProjection_mulVec_dualRow hB _) fun e ↦ ?_)
  simpa [e] using congrFun (mulVec_dualRow hB (Fin.last i)) (Fin.last i)

variable {H : Matrix (Fin d) (Fin d) ℝ}

/-- **The span of an aligned birth form** is that of its negative directions and its kernel. -/
theorem isNegativeProjection_of_isAlignedBirthForm (h : IsAlignedBirthForm B v H)
    (hB : IsUnit (B * Bᵀ).det) (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) :
    IsNegativeProjection H (i + 1) (rowProjection B) ∧ IsPositiveOff H (rowProjection B) := by
  set Q := rowProjection B with hQ
  have hQQ : Q * Q = Q := rowProjection_mul_self hB
  have hBsub : ∀ w, B *ᵥ (w - Q *ᵥ w) = 0 := fun w ↦ by
    rw [mulVec_sub, mulVec_mulVec, mul_rowProjection hB, sub_self]
  have horth : ∀ w, Q *ᵥ (H *ᵥ (w - Q *ᵥ w)) = 0 := fun w ↦ by
    set y := H *ᵥ (w - Q *ᵥ w)
    refine dotProduct_self_eq_zero.1 ?_
    rw [rowProjection_dotProduct, mulVec_mulVec, hQQ, dotProduct_comm, hQ, rowProjection,
      ← mulVec_mulVec, ← mulVec_mulVec]
    exact h.orth _ _ (hBsub w)
  have hQHQ : Q * H = Q * H * Q := Matrix.ext_iff_mulVec.2 fun w ↦ by
    have := horth w
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using this
  have hHQ : H * Q = Q * H * Q := by
    simpa [transpose_mul, hQ, transpose_rowProjection, h.symm, Matrix.mul_assoc] using
      congrArg transpose hQHQ
  refine ⟨⟨transpose_rowProjection, hQQ, hHQ.trans hQHQ.symm, ?_, fun u ↦ ?_, fun u ↦ ?_⟩,
    fun u hu hu0 ↦ h.pos u ?_ hu0⟩
  · have e : Bᵀ * ((B * Bᵀ)⁻¹ * B) = Q := (Matrix.mul_assoc _ _ _).symm
    rw [← e, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hB, trace_one, Fintype.card_fin]
  · exact h.nonpos hv hv0 (by rw [← hQ, mulVec_mulVec, hQQ])
  · rcases eq_or_ne (u - Q *ᵥ u) 0 with e | e
    · simp [e]
    · exact (h.pos _ (hBsub u) e).le
  · rw [← mul_rowProjection hB, ← mulVec_mulVec, ← hQ, hu, mulVec_zero]

/-- The kernel of an aligned birth form in the span is the line of the axis. -/
theorem exists_smul_of_mulVec_eq_zero (h : IsAlignedBirthForm B v H)
    (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) {w : Fin d → ℝ}
    (hw : rowProjection B *ᵥ w = w) (hker : H *ᵥ w = 0) : ∃ a : ℝ, w = a • v := by
  refine ⟨(v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ w), sub_eq_zero.1 (by_contra fun hm ↦ ?_)⟩
  set m := w - ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ w)) • v with hmdef
  have hfix : Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) = m := by
    rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, hmdef, mulVec_sub, mulVec_smul, hw, hv]
  have hlt := h.neg ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) (by rwa [hfix]) (by
    rw [hfix, hmdef, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ (dotProduct_self_pos hv0).ne', one_mul, dotProduct_comm, sub_self])
  rw [hfix, hmdef, mulVec_sub, mulVec_smul, hker, h.kernel] at hlt
  simp at hlt

variable {n : ℕ} {J : CriticalData (n + 1)} {R B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ}
  {v : Fin (n + 1) → ℝ}

/-- **The framing of an aligned birth** is by its rows. -/
theorem framingRows_of_isAlignedBirthForm (h : IsAlignedBirthForm B v J.hessianMatrix)
    (hB : IsUnit (B * Bᵀ).det) (hi : i ≤ n) (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ J.label (a.castLE (Nat.succ_le_succ hi)) = B a) :
    Matrix.of (J.framingRows (i + 1)) = B := by
  obtain ⟨hP, hoff⟩ := isNegativeProjection_of_isAlignedBirthForm h hB hv hv0
  funext a
  show J.framingRows (i + 1) a = B a
  rw [CriticalData.framingRows_eq (Nat.succ_le_succ hi),
    CriticalData.framingProjection_eq hP (Or.inr hoff), hlabel]

/-- **The slope condition of a birth** over its rows and axis: the pairing is positive where the
Hessian is not and the untimed row vanishes, and the last row rises along the axis. -/
theorem isFoldSlope_iff (hJ : J.IsRegular) (h : IsAlignedBirthForm B v J.hessianMatrix)
    (hB : IsUnit (B * Bᵀ).det) (hi : i ≤ n) (hn : 0 < n) (hv : rowProjection B *ᵥ v = v)
    (hc : 0 < J.cubic v)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ J.label (a.castLE (Nat.succ_le_succ hi)) = B a)
    (hR : ∀ u a, (R *ᵥ u) a = J.slope u (rowDir a)) :
    J.IsFoldSlope i ↔
      (∀ u, u ≠ 0 → u ⬝ᵥ J.hessianMatrix *ᵥ u ≤ 0 →
          (∀ a : Fin (i + 1), n + a < i + 1 → (B *ᵥ u) a = 0) → 0 < R *ᵥ u ⬝ᵥ B *ᵥ u) ∧
        0 < (R *ᵥ v) (Fin.last i) := by
  have hv0 : v ≠ 0 := fun e ↦ by
    have h0 := hJ.cubic_smul 0 0
    rw [smul_zero] at h0
    rw [e, h0] at hc
    simp at hc
  obtain ⟨hP, hoff⟩ := isNegativeProjection_of_isAlignedBirthForm h hB hv hv0
  have hrow : ∀ (a : Fin (i + 1)) u,
      rowProjection B *ᵥ J.label (a.castLE (Nat.succ_le_succ hi)) ⬝ᵥ u = (B *ᵥ u) a := fun a u ↦ by
    rw [hlabel]; rfl
  have hpair : ∀ u, J.morsePairing (Nat.succ_le_succ hi) (rowProjection B) u =
      R *ᵥ u ⬝ᵥ B *ᵥ u := fun u ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hR, hrow]
  have hker : ∀ w, J.hessianMatrix *ᵥ w = 0 ↔ ∀ x, J.hessian w x = 0 := fun w ↦ by
    refine ⟨fun e x ↦ by rw [hJ.symm, hJ.hessian_eq, e, dotProduct_zero], fun e ↦ funext fun l ↦ ?_⟩
    simpa [hJ.hessian_eq, single_dotProduct] using (hJ.symm (Pi.single l 1) w).trans (e _)
  refine ⟨fun hs ↦ ?_, fun ⟨hp, hr⟩ _ _ P hPw ↦ ?_⟩
  · obtain ⟨s, hs0, hs1⟩ := Generation.exists_smul_mem_unitVectors hv0
    obtain ⟨hs₁, hs'⟩ := hs hi hn _ hP
    have hs₂ := hs' (s • v) (by rw [mulVec_smul, hv]) hs1
      ((hker _).1 (by rw [mulVec_smul, h.kernel, smul_zero]))
    refine ⟨fun u hu hle ht ↦ hpair u ▸
      hs₁ u hu ((hJ.hessian_eq u u).trans_le hle) fun a ha ↦ (hrow a u).trans (ht a ha), ?_⟩
    rw [← hR, mulVec_smul, hJ.cubic_smul, Pi.smul_apply, smul_eq_mul,
      show s * (R *ᵥ v) (Fin.last i) * (s ^ 3 * J.cubic v) =
        s ^ 4 * ((R *ᵥ v) (Fin.last i) * J.cubic v) by ring] at hs₂
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hs₂ (by positivity)) hc.le
  · obtain rfl : P = rowProjection B := hP.eq_of_isPositiveOff hPw hoff
    refine ⟨fun u hu hle ht ↦ hpair u ▸ hp u hu (hJ.hessian_eq u u ▸ hle)
      fun a ha ↦ (hrow a u).symm.trans (ht a ha), fun w hw hw1 hwker ↦ ?_⟩
    obtain ⟨a, rfl⟩ := exists_smul_of_mulVec_eq_zero h hv hv0 hw ((hker w).2 hwker)
    have ha : a ≠ 0 := fun e ↦ by simp [e] at hw1
    rw [← hR, mulVec_smul, hJ.cubic_smul, Pi.smul_apply, smul_eq_mul,
      show a * (R *ᵥ v) (Fin.last i) * (a ^ 3 * J.cubic v) =
        (a ^ 2) ^ 2 * ((R *ᵥ v) (Fin.last i) * J.cubic v) by ring]
    exact mul_pos (pow_pos (pow_two_pos_of_ne_zero ha) 2) (mul_pos hr hc)

/-- **A point of the cone is a birth with the slope**, for an aligned form with its labels whose
pairing is positive where it is not. -/
theorem isBirth_and_isFoldSlope_of_isAlignedBirthForm (hJ : J.IsRegular)
    (h : IsAlignedBirthForm B v J.hessianMatrix) (hB : IsUnit (B * Bᵀ).det) (hi : i ≤ n)
    (hn : 0 < n) (hv : v ∈ slopeCone R B) (hc : 0 < J.cubic v)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ J.label (a.castLE (Nat.succ_le_succ hi)) = B a)
    (hR : ∀ u a, (R *ᵥ u) a = J.slope u (rowDir a))
    (hp : ∀ u, u ≠ 0 → u ⬝ᵥ J.hessianMatrix *ᵥ u ≤ 0 →
      (∀ a : Fin (i + 1), n + a < i + 1 → (B *ᵥ u) a = 0) → 0 < R *ᵥ u ⬝ᵥ B *ᵥ u) :
    J.IsBirth i ∧ J.IsFoldSlope i :=
  ⟨isBirth_of_isAlignedBirthForm hJ h hB (Nat.succ_le_succ hi) hlabel hv.1
      (mul_pos hv.2.2 hc), (isFoldSlope_iff hJ h hB hi hn hv.1 hc hlabel hR).2 ⟨hp, hv.2.1⟩⟩

end TangleGeneral.Higher
