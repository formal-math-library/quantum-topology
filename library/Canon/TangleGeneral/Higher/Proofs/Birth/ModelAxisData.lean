import Canon.TangleGeneral.Higher.Proofs.Birth.Class
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightClass
import Canon.TangleGeneral.Higher.Proofs.Charts.Data
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthSlope
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Data

/-!
# The data along the axis of a straight birth

Along the axis of a straight birth the Hessian is an aligned birth form plus a multiple `c` of the
square of a row in the span of the rows of the framing.  For `c = 0` these are births, for `c < 0`
Morse points of the upper index with the rows for framing.  For `c > 0`, where the axis is the
vector dual to the last row, they are Morse points of the lower index, which have every slope.  So
all these data are in the class of finitely many slopes which allow the form, rise along the axis
and allow the Hessian at the most negative `c`.

## Main results

* `TangleGeneral.Higher.IsAlignedBirthForm.isAlignedForm_add_square`: the upper forms.
* `TangleGeneral.Higher.isAllowed_and_hasSlope_of_axisForm_of_nonpos`: the data for `c ≤ 0`.
* `TangleGeneral.Higher.isMorse_of_axisForm_of_pos`: the data for `c > 0`.
* `TangleGeneral.Higher.isPairClass_of_axisForm`: the class between zero and a value of `c`.
-/

open Matrix Set CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ} {B : Matrix (Fin j) (Fin d) ℝ} {v r : Fin d → ℝ}
  {H : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}

/-- A form with a multiple of the square of a row. -/
theorem dotProduct_add_square_mulVec (H : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (r u w : Fin d → ℝ) :
    u ⬝ᵥ (H + c • vecMulVec r r) *ᵥ w = u ⬝ᵥ H *ᵥ w + c * ((r ⬝ᵥ u) * (r ⬝ᵥ w)) := by
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u r]
  ring

/-- A row in the span vanishes where the rows do. -/
theorem dotProduct_eq_zero_of_mulVec_eq_zero (hr : rowProjection B *ᵥ r = r) {w : Fin d → ℝ}
    (hw : B *ᵥ w = 0) : r ⬝ᵥ w = 0 := by
  rw [← hr, rowProjection_dotProduct, rowProjection, ← mulVec_mulVec, hw, mulVec_zero,
    dotProduct_zero]

/-- An aligned birth form is negative on the span off its axis. -/
theorem IsAlignedBirthForm.neg_of_row (hH : IsAlignedBirthForm B v H)
    (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) (hrv : r ⬝ᵥ v ≠ 0) {u : Fin d → ℝ}
    (hu : rowProjection B *ᵥ u = u) (hu0 : u ≠ 0) (hru : r ⬝ᵥ u = 0) : u ⬝ᵥ H *ᵥ u < 0 := by
  set a := (u ⬝ᵥ v) / (v ⬝ᵥ v)
  set m := u - a • v with hm
  have hfix : Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) = m := by
    rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, hm, mulVec_sub, mulVec_smul, hu, hv]
  have hmv : m ⬝ᵥ v = 0 := by
    rw [hm, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (dotProduct_self_pos hv0).ne', sub_self]
  have hm0 : m ≠ 0 := fun e ↦ by
    rw [hm, sub_eq_zero] at e
    rw [e, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_left hrv] at hru
    exact hu0 (by rw [e, hru, zero_smul])
  have hlt := hH.neg ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) (by rwa [hfix]) (by rwa [hfix])
  have hkv : ∀ x, v ⬝ᵥ H *ᵥ x = 0 := fun x ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.symm, hH.kernel, zero_dotProduct]
  rw [hfix] at hlt
  rwa [show u = m + a • v by rw [hm, sub_add_cancel], mulVec_add, mulVec_smul, hH.kernel,
    smul_zero, add_zero, add_dotProduct, smul_dotProduct, hkv, smul_zero, add_zero]

/-- **A negative square along a row makes an aligned birth form an aligned Morse form.** -/
theorem IsAlignedBirthForm.isAlignedForm_add_square (hH : IsAlignedBirthForm B v H)
    (hB : IsUnit (B * Bᵀ).det) (hv : rowProjection B *ᵥ v = v) (hr : rowProjection B *ᵥ r = r)
    (hrv : r ⬝ᵥ v ≠ 0) (hc : c < 0) : IsAlignedForm B B (H + c • vecMulVec r r) := by
  have hv0 : v ≠ 0 := fun e ↦ hrv (by rw [e, dotProduct_zero])
  have hpos : ∀ w, B *ᵥ w = 0 → w ≠ 0 → 0 < w ⬝ᵥ (H + c • vecMulVec r r) *ᵥ w := fun w hw hw0 ↦ by
    rw [dotProduct_add_square_mulVec, dotProduct_eq_zero_of_mulVec_eq_zero hr hw]
    simpa using hH.pos w hw hw0
  refine ⟨by simp [hH.symm, transpose_vecMulVec], fun a w hw ↦ ?_, fun a ha ↦ ?_, hpos, hpos⟩
  · rw [dotProduct_add_square_mulVec, hH.orth a w hw, dotProduct_eq_zero_of_mulVec_eq_zero hr hw]
    simp
  · rw [dotProduct_add_square_mulVec]
    have hfix := rowProjection_mulVec_transpose hB a
    rcases eq_or_ne (r ⬝ᵥ (Bᵀ *ᵥ a)) 0 with h0 | h0
    · simpa [h0] using hH.neg_of_row hv hv0 hrv hfix ha h0
    · exact add_neg_of_nonpos_of_neg (hH.nonpos hv hv0 hfix)
        (mul_neg_of_neg_of_pos hc (mul_self_pos.2 h0))

variable {n i : ℕ} {J : CriticalData (n + 1)}

/-- **The data along the axis for `c ≤ 0`**: allowed at the end of the step, with the slope of the
rows. -/
theorem isAllowed_and_hasSlope_of_axisForm_of_nonpos (hJ : J.IsRegular) (hi : i ≤ n)
    {R B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ} {v r : Fin (n + 1) → ℝ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : ℝ} (hH : IsAlignedBirthForm B v H)
    (hB : IsUnit (B * Bᵀ).det) (hv : v ∈ slopeCone R B) (hr : rowProjection B *ᵥ r = r)
    (hrv : r ⬝ᵥ v ≠ 0) (hJH : J.hessianMatrix = H + c • vecMulVec r r) (hc : c ≤ 0)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ J.label (a.castLE (Nat.succ_le_succ hi)) = B a)
    (hcub : 0 < J.cubic v) (hR : ∀ u a, (R *ᵥ u) a = J.slope u (rowDir a))
    (hp : ∀ u, u ≠ 0 → u ⬝ᵥ H *ᵥ u ≤ 0 →
      (∀ a : Fin (i + 1), n + a < i + 1 → (B *ᵥ u) a = 0) → 0 < R *ᵥ u ⬝ᵥ B *ᵥ u)
    (hupper : c < 0 → i + 1 ≤ n → IsSlopeForm R B (H + c • vecMulVec r r)) :
    J.IsAllowed (i + 1) ∧ HasSlope (i + 1) J := by
  rcases hc.lt_or_eq with hc | rfl
  · have hal : IsAlignedForm B B J.hessianMatrix :=
      hJH ▸ hH.isAlignedForm_add_square hB hv.1 hr hrv hc
    obtain ⟨hspl, hpos⟩ := isSplitting_of_isAlignedForm hJ hal hB
    obtain ⟨hM, hneg⟩ := hspl.isNegativeProjection hJ fun u hu ↦ by
      rcases eq_or_ne u 0 with rfl | hne
      · rw [hJ.hessian_eq]; simp
      · exact (hpos u hu hne).le
    rw [LinearMap.toMatrix'_toLin'] at hM hneg
    have hoff : IsPositiveOff J.hessianMatrix (rowProjection B) := fun u hu hne ↦ by
      rw [← hJ.hessian_eq]
      exact hpos u (by simpa using hu) hne
    have hm : J.IsMorse (i + 1) := (CriticalData.isMorse_iff hJ).2
      ⟨Nat.succ_le_succ hi, _, hM, hneg, hoff, by
        simp only [hlabel]
        refine Fintype.linearIndependent_iff.2 fun a ha b ↦ ?_
        have hz : Bᵀ *ᵥ a = 0 := by
          rw [← ha]
          ext e
          simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
        exact congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB)
          (show (B * Bᵀ) *ᵥ a = (B * Bᵀ) *ᵥ 0 by rw [← mulVec_mulVec, hz]; simp)) b⟩
    have hrows : Matrix.of (J.framingRows (i + 1)) = B := funext fun a ↦ by
      show J.framingRows (i + 1) a = B a
      rw [CriticalData.framingRows_eq (Nat.succ_le_succ hi),
        CriticalData.framingProjection_eq hM (Or.inr hoff), hlabel]
    refine ⟨Or.inl ⟨_, le_rfl, hm⟩, fun hin ↦ (isMorseSlope_iff hJ hm hin hR).2
      (by rw [hrows, hJH]; exact hupper hc hin) hin, fun i' hi' hle hn P hP ↦
        ⟨fun u hu hu' ht ↦ ?_, fun w _ hw hker ↦ ?_⟩⟩
    · obtain rfl : i' = i := Nat.succ_injective hi'
      obtain rfl : P = rowProjection B := hM.eq_of_isPositiveOff hP hoff
      have hrow : ∀ (a : Fin (i' + 1)) x,
          rowProjection B *ᵥ J.label (a.castLE (Nat.succ_le_succ hi)) ⬝ᵥ x = (B *ᵥ x) a :=
        fun a x ↦ by rw [hlabel]; rfl
      rw [hJ.hessian_eq, hJH] at hu'
      refine (show 0 < R *ᵥ u ⬝ᵥ B *ᵥ u from ?_).trans_eq
        (Finset.sum_congr rfl fun a _ ↦ congrArg₂ (· * ·) (hR u a) (hrow a u).symm)
      rcases hle.lt_or_eq with hin | rfl
      · exact hupper hc hin u hu hu'
      have hBu : IsUnit B := (isUnit_iff_isUnit_det _).2
        (isUnit_of_mul_isUnit_left (det_mul B Bᵀ ▸ hB))
      refine hp u hu (hH.nonpos hv.1 (ne_zero_of_mem_slopeCone hv)
        ((mulVec_injective_iff_isUnit.2 hBu) ?_)) fun a ha ↦ (hrow a u).symm.trans (ht a ha)
      show B *ᵥ (rowProjection B *ᵥ u) = B *ᵥ u
      rw [rowProjection, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hB, Matrix.one_mul]
    obtain ⟨x, hx⟩ := hm.exists_hessian_ne_zero hJ (u := w) fun e ↦ by simp [e] at hw
    exact absurd (hker x) hx
  · have hHJ : J.hessianMatrix = H := by simpa using hJH
    rw [← hHJ] at hH hp
    have hb : J.IsBirth i := isBirth_of_isAlignedBirthForm hJ hH hB (Nat.succ_le_succ hi)
      hlabel hv.1 (mul_pos hv.2.2 hcub)
    refine ⟨Or.inr ⟨i, i.lt_succ_self, hb⟩, fun hin ↦ ?_, fun i' hi' ↦ ?_⟩
    · refine (isMorseSlope_iff_of_isBirth hJ hb hin hR).2 ?_ hin
      rw [framingRows_of_isAlignedBirthForm hH hB hi hv.1 (ne_zero_of_mem_slopeCone hv) hlabel]
      exact fun u hu hle ↦ hp u hu hle fun a ha ↦ absurd ha (by omega)
    · obtain rfl : i' = i := Nat.succ_injective hi'
      exact fun h hn ↦
        (isBirth_and_isFoldSlope_of_isAlignedBirthForm hJ hH hB hi hn hv hcub hlabel hR hp).2 h hn

/-- **The data along the axis for `c > 0`**: a Morse point of the lower index, for the axis dual to
the last row. -/
theorem isMorse_of_axisForm_of_pos (hJ : J.IsRegular) (hi : i ≤ n)
    {B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ} {r : Fin (n + 1) → ℝ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : ℝ}
    (hH : IsAlignedBirthForm B (dualRow B (Fin.last i)) H) (hB : IsUnit (B * Bᵀ).det)
    (hr : rowProjection B *ᵥ r = r) (hrv : r ⬝ᵥ dualRow B (Fin.last i) ≠ 0)
    (hJH : J.hessianMatrix = H + c • vecMulVec r r) (hc : 0 < c)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ J.label (a.castLE (Nat.succ_le_succ hi)) = B a) :
    J.IsMorse i := by
  set z := dualRow B (Fin.last i) with hzdef
  set Q := rowProjection B with hQ
  set A := J.hessianMatrix
  have hz : Q *ᵥ z = z := rowProjection_mulVec_dualRow hB _
  have hz0 : z ≠ 0 := fun e ↦ hrv (by rw [e, dotProduct_zero])
  have hA : ∀ u w, u ⬝ᵥ A *ᵥ w = u ⬝ᵥ H *ᵥ w + c * ((r ⬝ᵥ u) * (r ⬝ᵥ w)) := fun u w ↦ by
    rw [hJH, dotProduct_add_square_mulVec]
  have hQQ : Q * Q = Q := rowProjection_mul_self hB
  obtain ⟨hHQ, -⟩ := isNegativeProjection_of_isAlignedBirthForm hH hB hz hz0
  have hAQ : A * Q = Q * A := by
    rw [hJH, Matrix.add_mul, Matrix.mul_add, hHQ.commute, Matrix.smul_mul, Matrix.mul_smul]
    congr 2
    rw [Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, ← mulVec_transpose, transpose_rowProjection,
      hr]
  -- no kernel
  have hker : ∀ u, A *ᵥ u = 0 → u = 0 := fun u hu ↦ by
    have hzu : r ⬝ᵥ u = 0 := by
      have := hA z u
      rw [hu, dotProduct_zero, dotProduct_mulVec z, ← mulVec_transpose, hH.symm, hH.kernel,
        zero_dotProduct, zero_add] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hc.ne')).resolve_left hrv
    have hHu : H *ᵥ u = 0 := dotProduct_self_eq_zero.1 (by
      have := hA (H *ᵥ u) u
      rwa [hu, dotProduct_zero, hzu, mul_zero, mul_zero, add_zero, eq_comm] at this)
    have e := hH.eq_smul_axis hB hz hz0 hHu
    rw [e, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_left hrv] at hzu
    rw [e, hzu, zero_smul]
  obtain ⟨m, M, hM, hoff⟩ := exists_isPositiveOff hJ.isHermitian
  have hMM : ∀ u, M *ᵥ (M *ᵥ u) = M *ᵥ u := fun u ↦ by rw [mulVec_mulVec, hM.mul_self]
  have hneg : IsNegativeOn A M := fun u hu hu0 ↦ by
    refine (hM.nonpos_of_eq hu).lt_of_ne fun e ↦ hu0 (hker u ?_)
    set y := A *ᵥ u with hy
    have hyM : M *ᵥ y = y := by rw [hy, mulVec_mulVec, ← hM.commute, ← mulVec_mulVec, hu]
    have hsymm : u ⬝ᵥ A *ᵥ y = y ⬝ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hJ.transpose_eq]
    by_contra hy0
    have hy' := dotProduct_self_pos hy0
    set t := (y ⬝ᵥ y) / (1 + |y ⬝ᵥ A *ᵥ y|) with ht
    have hd : 0 < 1 + |y ⬝ᵥ A *ᵥ y| := by positivity
    have htd : t * (1 + |y ⬝ᵥ A *ᵥ y|) = y ⬝ᵥ y := div_mul_cancel₀ _ hd.ne'
    have hle := hM.nonpos_of_eq (v := u + t • y) (by rw [mulVec_add, mulVec_smul, hu, hyM])
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at hle
    rw [← hy, e, zero_add] at hle
    have ht0 : 0 < t := div_pos hy' hd
    nlinarith [hsymm, mul_le_mul_of_nonneg_left (neg_abs_le (y ⬝ᵥ A *ᵥ y))
        (mul_nonneg ht0.le ht0.le),
      mul_pos ht0 hy', mul_pos ht0 ht0]
  -- the negative directions lie in the span
  have hMQ : M * Q = Q * M := by
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Q + Q - 1
    have hSS : S * S = 1 := by
      simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hQQ,
        Matrix.one_mul, Matrix.mul_one]
      abel
    have hSA : A * S = S * A := by
      simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hAQ,
        Matrix.one_mul, Matrix.mul_one]
    have hSt : Sᵀ = S := by simp [S, hQ, transpose_rowProjection]
    have hMA : A * M = M * A := hM.commute
    have hcomm : ∀ w, S *ᵥ (A *ᵥ w) = A *ᵥ (S *ᵥ w) := fun w ↦ by
      rw [mulVec_mulVec, mulVec_mulVec, hSA]
    have hSv : ∀ w, S *ᵥ (S *ᵥ w) = w := fun w ↦ by rw [mulVec_mulVec, hSS, one_mulVec]
    have hform : ∀ x, (S *ᵥ x) ⬝ᵥ A *ᵥ (S *ᵥ x) = x ⬝ᵥ A *ᵥ x := fun x ↦ by
      rw [← hcomm, dotProduct_mulVec (S *ᵥ x) S, ← mulVec_transpose, hSt, hSv]
    have hN : IsNegativeProjection A m (S * M * S) := by
      refine ⟨by simp [hSt, hM.transpose_eq, Matrix.mul_assoc], ?_, ?_, ?_, fun w ↦ ?_, fun w ↦ ?_⟩
      · rw [show S * M * S * (S * M * S) = S * M * (S * S) * M * S by
          simp only [Matrix.mul_assoc], hSS, Matrix.mul_one, Matrix.mul_assoc S M M, hM.mul_self]
      · calc A * (S * M * S) = (A * S) * M * S := by simp only [Matrix.mul_assoc]
          _ = S * (A * M) * S := by rw [hSA]; simp only [Matrix.mul_assoc]
          _ = S * M * (A * S) := by rw [hMA]; simp only [Matrix.mul_assoc]
          _ = S * M * S * A := by rw [hSA]; simp only [Matrix.mul_assoc]
      · rw [trace_mul_comm, ← Matrix.mul_assoc, hSS, Matrix.one_mul, hM.trace_eq]
      · rw [← mulVec_mulVec, ← mulVec_mulVec, hform]
        exact hM.nonpos _
      · rw [show w - (S * M * S) *ᵥ w = S *ᵥ (S *ᵥ w - M *ᵥ (S *ᵥ w)) by
          rw [mulVec_sub, hSv]; simp only [mulVec_mulVec, Matrix.mul_assoc], hform]
        exact hM.nonneg _
    have e := congrArg (S * ·) (hM.eq_of_isPositiveOff hN hoff)
    simp only [← Matrix.mul_assoc, hSS, Matrix.one_mul] at e
    simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, sub_left_inj] at e
    rw [← two_smul ℝ, ← two_smul ℝ] at e
    exact smul_right_injective _ (two_ne_zero' ℝ) e
  have hM1 : ∀ u, M *ᵥ (Q *ᵥ u) = M *ᵥ u := fun u ↦ by
    refine (sub_eq_zero.1 (by_contra fun h0 ↦ ?_)).symm
    rw [← mulVec_sub] at h0
    set x := M *ᵥ (u - Q *ᵥ u)
    have hQx : Q *ᵥ x = 0 := by
      rw [mulVec_mulVec, ← hMQ, ← mulVec_mulVec, mulVec_sub, mulVec_mulVec u Q Q, hQQ, sub_self,
        mulVec_zero]
    have hBx : B *ᵥ x = 0 := by rw [← mul_rowProjection hB, ← mulVec_mulVec, hQx, mulVec_zero]
    have := hneg x (hMM _) h0
    rw [hA, dotProduct_eq_zero_of_mulVec_eq_zero hr hBx] at this
    simp only [mul_zero, add_zero] at this
    exact (hH.pos x hBx h0).not_gt this
  -- across them the span is a line through no vector orthogonal to the axis but zero
  have hline : ∀ x, Q *ᵥ x = x → M *ᵥ x = 0 → x ⬝ᵥ z = 0 → x = 0 := fun x hQx hMx hxz ↦ by
    by_contra hx0
    have hrow : ∀ u, Q *ᵥ u = u → M *ᵥ u = 0 → r ⬝ᵥ u = 0 → u = 0 := fun u hu hMu hru ↦
      by_contra fun h0 ↦ by
        have h1 := hoff u hMu h0
        rw [hA, hru, mul_zero, mul_zero, add_zero] at h1
        exact h1.not_gt (hH.neg_of_row hz hz0 hrv hu h0 hru)
    have hrx : r ⬝ᵥ x ≠ 0 := fun e ↦ hx0 (hrow x hQx hMx e)
    set y := z - M *ᵥ z with hy
    have hQy : Q *ᵥ y = y := by
      rw [hy, mulVec_sub, mulVec_mulVec z Q M, ← hMQ, ← mulVec_mulVec, hz]
    have hMy : M *ᵥ y = 0 := by rw [hy, mulVec_sub, hMM, sub_self]
    have hye : y = ((r ⬝ᵥ y) / (r ⬝ᵥ x)) • x := sub_eq_zero.1 <| hrow _
      (by rw [mulVec_sub, mulVec_smul, hQy, hQx]) (by rw [mulVec_sub, mulVec_smul, hMy, hMx,
        smul_zero, sub_zero]) (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
          div_mul_cancel₀ _ hrx, sub_self])
    have hxy : x ⬝ᵥ y = 0 := by
      rw [hy, dotProduct_sub, hxz, ← hM.dotProduct_comm_mulVec, hMx, zero_dotProduct, sub_zero]
    rw [hye, dotProduct_smul, smul_eq_mul, mul_eq_zero,
      or_iff_left (dotProduct_self_pos hx0).ne'] at hxy
    have hMz : M *ᵥ z = z := by
      rw [hxy, zero_smul] at hye
      exact (sub_eq_zero.1 hye).symm
    have := hneg z hMz hz0
    rw [hA, hH.kernel, dotProduct_zero, zero_add] at this
    exact this.not_gt (mul_pos hc (mul_self_pos.2 hrv))
  have hlin : LinearIndependent ℝ fun a : Fin i ↦
      M *ᵥ J.label (a.castLE (hi.trans n.le_succ)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg a ↦ ?_
    set e : Fin (i + 1) → ℝ := Fin.snoc g 0 with he
    have hx : M *ᵥ (Bᵀ *ᵥ e) = 0 := by
      rw [← hg, show Bᵀ *ᵥ e = ∑ a : Fin i, g a • B a.castSucc from funext fun b ↦ by
        simp [mulVec, dotProduct, Fin.sum_univ_castSucc, he, Finset.sum_apply, mul_comm],
        mulVec_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mulVec_smul, ← hlabel a.castSucc, hM1]
      rfl
    have hxz : (Bᵀ *ᵥ e) ⬝ᵥ z = 0 := by
      rw [mulVec_transpose, ← dotProduct_mulVec, hzdef, mulVec_dualRow hB, dotProduct_single,
        he, Fin.snoc_last, zero_mul]
    have h0 := hline _ (rowProjection_mulVec_transpose hB e) hx hxz
    have h1 : e = 0 := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB)
      (by rw [← mulVec_mulVec, h0]; simp)
    simpa [he] using congrFun h1 a.castSucc
  have hmi : m = i := by
    have hr' := (CriticalData.isSplitting_toLin' hJ hM hneg).finrank_range
    have hQ' : Module.finrank ℝ (LinearMap.range (Matrix.toLin' Q)) = i + 1 := by
      have h := CriticalData.trace_eq_finrank_range (P := Matrix.toLin' Q) fun u ↦ by simp [hQQ]
      rw [LinearMap.toMatrix'_toLin', hHQ.trace_eq] at h
      exact_mod_cast h.symm
    refine le_antisymm (Nat.lt_succ_iff.1 (show m < i + 1 from ?_)) ?_
    · rw [← hr', ← hQ']
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun e ↦ ?_)
      · rintro _ ⟨u, rfl⟩
        refine ⟨M *ᵥ u, ?_⟩
        simp only [Matrix.toLin'_apply, mulVec_mulVec, ← hMQ]
        rw [← mulVec_mulVec, hM1]
      · obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.toLin' M) :=
          e.symm ▸ ⟨z, (Matrix.toLin'_apply _ _).trans hz⟩
        rw [Matrix.toLin'_apply] at hu
        have hlt := hneg z (by rw [← hu, hMM]) hz0
        rw [hA, hH.kernel, dotProduct_zero, zero_add] at hlt
        exact hlt.not_gt (mul_pos hc (mul_self_pos.2 hrv))
    · rw [← hr']
      let w : Fin i → LinearMap.range (Matrix.toLin' M) := fun a ↦
        ⟨_, LinearMap.mem_range_self (Matrix.toLin' M) (J.label (a.castLE (hi.trans n.le_succ)))⟩
      simpa using (LinearIndependent.of_comp (Submodule.subtype _) (v := w) (by
        simpa [w, Function.comp_def, Matrix.toLin'_apply] using hlin)).fintype_card_le_finrank
  subst hmi
  exact (CriticalData.isMorse_iff hJ).2 ⟨hi.trans n.le_succ, M, hM, hneg, hoff, hlin⟩

/-- **The data along the axis of a straight birth are in the class of the pairs**: all between
zero and a value which the slopes allow where it is negative. -/
theorem isPairClass_of_axisForm {k : ℕ} {ι : Type*}
    {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {D : CriticalData (n + 1) (FramedLabel (k + n) n)} (hD : (slopeData 1 D).IsRegular)
    (hi : i ≤ n) {R : ι → Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ}
    {B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ} {r : Fin (n + 1) → ℝ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c m : ℝ}
    (hH : IsAlignedBirthForm B (dualRow B (Fin.last i)) H) (hB : IsUnit (B * Bᵀ).det)
    (hv : ∀ a, dualRow B (Fin.last i) ∈ slopeCone (R a) B)
    (hr : rowProjection B *ᵥ r = r) (hrv : r ⬝ᵥ dualRow B (Fin.last i) ≠ 0)
    (hDH : (slopeData 1 D).hessianMatrix = H + c • vecMulVec r r) (hc : c ∈ uIcc 0 m)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ D.label.1 (a.castLE (Nat.succ_le_succ hi)) = B a)
    (hcub : 0 < D.cubic (dualRow B (Fin.last i)))
    (hR : ∀ a u b, (R a *ᵥ u) b = (slopeData (g a) D).slope u (rowDir b))
    (hp : ∀ a u, u ≠ 0 → u ⬝ᵥ H *ᵥ u ≤ 0 →
      (∀ b : Fin (i + 1), n + b < i + 1 → (B *ᵥ u) b = 0) → 0 < R a *ᵥ u ⬝ᵥ B *ᵥ u)
    (hm : m < 0 → i + 1 ≤ n → ∀ a, IsSlopeForm (R a) B (H + m • vecMulVec r r))
    [Nonempty ι] :
    IsPairClass g i D := by
  have hh : ∀ g, (slopeData g D).hessian = D.hessian := fun _ ↦ rfl
  have hM : ∀ g, (slopeData g D).hessianMatrix = (slopeData 1 D).hessianMatrix := fun _ ↦ by
    simp only [CriticalData.hessianMatrix, slopeData]
  have hl : ∀ g, (slopeData g D).label = D.label.1 := fun _ ↦ rfl
  have hC : ∀ g, (slopeData g D).cubic = D.cubic := fun _ ↦ rfl
  have hreg : ∀ a, (slopeData (g a) D).IsRegular := fun a ↦
    ⟨fun u w ↦ by rw [hh, ← hh 1, hM]; exact hD.hessian_eq u w,
      by rw [hM]; exact hD.transpose_eq, fun t u ↦ by rw [hC, ← hC 1]; exact hD.cubic_smul t u⟩
  have key : ∀ a, (slopeData (g a) D).IsAllowed (i + 1) ∧
      HasSlope (i + 1) (slopeData (g a) D) := fun a ↦ by
    rcases lt_or_ge 0 c with hpos | hle
    · have hmo := isMorse_of_axisForm_of_pos (hreg a) hi hH hB hr hrv ((hM _).trans hDH) hpos
        (by rw [hl]; exact hlabel)
      exact ⟨Or.inl ⟨i, i.le_succ, hmo⟩, hasSlope_of_isMorse_of_lt (hreg a) hmo i.lt_succ_self⟩
    refine isAllowed_and_hasSlope_of_axisForm_of_nonpos (hreg a) hi hH hB (hv a) hr hrv
      ((hM _).trans hDH) hle (by rw [hl]; exact hlabel) (by rw [hC]; exact hcub) (hR a) (hp a)
      fun hneg hin ↦ ?_
    have hm0 : m < 0 := not_le.1 fun h0 ↦ hneg.not_ge (by
      rw [uIcc_of_le h0] at hc
      exact hc.1)
    rw [uIcc_of_ge hm0.le] at hc
    have hH' : IsSlopeForm (R a) B H := fun u hu hu' ↦
      hp a u hu hu' fun b hb ↦ absurd hb (by omega)
    have ht : c / m ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg_of_nonpos hneg.le hm0.le, (div_le_one_of_neg hm0).2 hc.1⟩
    have := convex_setOf_isSlopeForm (R a) B hH' (hm hm0 hin a) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 (c / m))
    rwa [smul_add, smul_smul, div_mul_cancel₀ _ hm0.ne, ← add_assoc, ← add_smul, sub_add_cancel,
      one_smul] at this
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact ⟨CriticalData.IsAllowed.congr (J := slopeData (g a) D) ((hh _).trans (hh _).symm)
    ((hl _).trans (hl _).symm) (fun b _ ↦ congrFun ((hC _).trans (hC _).symm) b) (key a).1,
    fun b ↦ (key b).2⟩

end TangleGeneral.Higher
