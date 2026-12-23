import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting
import Canon.Lemmas.CobordismGeneral.Sites.NegativeProjection

/-!
# Folds over the top axis with any second derivative

Where a form is negative off an axis in the whole space, adding a multiple `c` of the square of a
covector positive on the axis gives a nondegenerate form: negative when `c < 0`, with one positive
direction when `0 < c`.  Labels independent in the space frame the negative directions in the
first case.  In the second the vector `z` which all but the last kill must not be orthogonal to
the positive direction.  This holds for every such form when the part of `z` with no value of the
covector, along the axis, is short against the vectors with such values.

## Main results

* `CobordismGeneral.CriticalData.isMorse_top_of_neg`: **the Morse points of the top index.**
* `CobordismGeneral.CriticalData.isMorse_top_of_pos`: **those of the index below.**
-/

open Matrix Set

noncomputable section

namespace CobordismGeneral.CriticalData

open Generation (Coord)

variable {m : ℕ}

/-- A form negative off a vector in its kernel is nonpositive, and zero only on its line. -/
theorem nonpos_of_negative_off {H : Matrix (Fin m) (Fin m) ℝ} {x : Coord m} (hsymm : Hᵀ = H)
    (hker : H *ᵥ x = 0) (hx : x ≠ 0) (hneg : ∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → u ⬝ᵥ H *ᵥ u < 0)
    (u : Coord m) : u ⬝ᵥ H *ᵥ u ≤ 0 ∧ (u ⬝ᵥ H *ᵥ u = 0 → ∃ t : ℝ, u = t • x) := by
  set t := u ⬝ᵥ x / (x ⬝ᵥ x)
  have hxx := (dotProduct_self_pos hx).ne'
  have hu : (u - t • x) ⬝ᵥ x = 0 := by
    simp [t, sub_dotProduct, smul_dotProduct, div_mul_cancel₀ _ hxx]
  have he : u ⬝ᵥ H *ᵥ u = (u - t • x) ⬝ᵥ H *ᵥ (u - t • x) := by
    have hk : ∀ w, x ⬝ᵥ H *ᵥ w = 0 := fun w ↦ by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, hker, zero_dotProduct]
    simp [mulVec_sub, mulVec_smul, hker, sub_dotProduct, smul_dotProduct, hk]
  rw [he]
  rcases eq_or_ne (u - t • x) 0 with h0 | h0
  · exact ⟨by simp [h0], fun _ ↦ ⟨t, sub_eq_zero.1 h0⟩⟩
  · exact ⟨(hneg _ hu h0).le, fun e ↦ absurd e (hneg _ hu h0).ne⟩

variable {J : CriticalData (m + 1)} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {r x : Coord (m + 1)} {c : ℝ} (hJ : J.IsRegular)
  (hJH : J.hessianMatrix = H + c • vecMulVec r r) (hsymm : Hᵀ = H) (hker : H *ᵥ x = 0)
  (hneg : ∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → u ⬝ᵥ H *ᵥ u < 0) (hrx : 0 < r ⬝ᵥ x)

include hJ hJH in
/-- The values of the Hessian with the square. -/
theorem hessian_eq_add_square (u w : Coord (m + 1)) :
    J.hessian u w = u ⬝ᵥ H *ᵥ w + c * ((r ⬝ᵥ w) * (r ⬝ᵥ u)) := by
  rw [hJ.hessian_eq, hJH, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm u r]

include hJ hJH hker hrx

/-- With a positive multiple the form has a positive value. -/
theorem exists_eigenvector_pos (hc : 0 < c) : ∃ (w : Coord (m + 1)) (t : ℝ),
    w ≠ 0 ∧ 0 < t ∧ J.hessianMatrix *ᵥ w = t • w := by
  have hH := hJ.isHermitian
  by_cases h : ∃ l, 0 < hH.eigenvalues l
  · obtain ⟨l, hl⟩ := h
    refine ⟨⇑(hH.eigenvectorBasis l), _, ?_, hl, hH.mulVec_eigenvectorBasis l⟩
    exact fun e ↦ hH.eigenvectorBasis.orthonormal.ne_zero l (WithLp.ofLp_injective 2 e)
  obtain ⟨M, hM, -, -⟩ := exists_isNegativeProjection hH Finset.univ
    (fun l _ ↦ not_lt.1 (not_exists.1 h l)) (by simp)
  have e : M = 1 := by
    refine (sub_eq_zero.1 (eq_zero_of_trace_eq_zero ?_ ?_ ?_)).symm
    · simp [hM.transpose_eq]
    · simp [Matrix.sub_mul, Matrix.mul_sub, hM.mul_self]
    · simp [trace_sub, hM.trace_eq]
  have := hM.nonpos x
  rw [e, one_mulVec, ← hJ.hessian_eq, hessian_eq_add_square hJ hJH, hker, dotProduct_zero,
    zero_add] at this
  exact absurd (mul_pos hc (mul_pos hrx hrx)) this.not_gt

include hsymm hneg

/-- **With a negative multiple of the square the point is a Morse point of the top index.** -/
theorem isMorse_top_of_neg (hc : c < 0) (hlab : LinearIndependent ℝ J.label) :
    J.IsMorse (m + 1) := by
  have hx : x ≠ 0 := fun e ↦ by simp [e] at hrx
  refine ⟨le_rfl, LinearMap.id, ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, ?_, fun u w ↦ ?_,
    fun u hu ↦ ?_⟩, fun u hu hu0 ↦ absurd hu hu0, ?_⟩
  · rw [LinearMap.range_id, finrank_top]
    exact Module.finrank_fin_fun ℝ
  · simp only [LinearMap.id_apply, sub_self]
    exact ⟨by simp [hJ.hessian_eq], by simp [hJ.hessian_eq]⟩
  · show J.hessian u u < 0
    rw [hessian_eq_add_square hJ hJH]
    obtain ⟨hle, heq⟩ := nonpos_of_negative_off hsymm hker hx hneg u
    rcases hle.lt_or_eq with h | h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc.le (mul_self_nonneg (r ⬝ᵥ u))]
    · obtain ⟨t, rfl⟩ := heq h
      have ht : t ≠ 0 := fun e ↦ hu (by simp [e])
      have hr0 : r ⬝ᵥ t • x ≠ 0 := by
        rw [dotProduct_smul]
        exact mul_ne_zero ht hrx.ne'
      rw [h, zero_add]
      exact mul_neg_of_neg_of_pos hc (mul_self_pos.2 hr0)
  · simpa using hlab.comp _ (Fin.castLE_injective le_rfl)

/-- **With a positive multiple the point is a Morse point of the index below**, where all labels
but the last kill a vector not orthogonal to the positive direction. -/
theorem isMorse_top_of_pos (hc : 0 < c) (hlab : LinearIndependent ℝ J.label) {z : Coord (m + 1)}
    (hzlab : ∀ a : Fin m, J.label a.castSucc ⬝ᵥ z = 0)
    (hclose : ∀ y, r ⬝ᵥ y ≠ 0 →
      let d := (r ⬝ᵥ x) • z - (r ⬝ᵥ z) • x
      (d ⬝ᵥ d) * (r ⬝ᵥ y) ^ 2 < ((r ⬝ᵥ x) * (r ⬝ᵥ z)) ^ 2 * (y ⬝ᵥ y)) :
    J.IsMorse m := by
  have hx : x ≠ 0 := fun e ↦ by simp [e] at hrx
  obtain ⟨w, t, hw, ht, hHw⟩ := exists_eigenvector_pos hJ hJH hker hrx hc
  have hww := dotProduct_self_pos hw
  have hJw : ∀ u, J.hessian u w = t * (u ⬝ᵥ w) := fun u ↦ by
    rw [hJ.hessian_eq, hHw, dotProduct_smul, smul_eq_mul]
  have hnp := fun u ↦ nonpos_of_negative_off hsymm hker hx hneg u
  have hrw : r ⬝ᵥ w ≠ 0 := fun e ↦ by
    have h := hJw w
    rw [hessian_eq_add_square hJ hJH, e, mul_zero, mul_zero, add_zero] at h
    exact (mul_pos ht hww).not_ge (h ▸ (hnp w).1)
  -- the multiples of the vectors orthogonal to the positive direction
  have hbelow : ∀ u, u ⬝ᵥ w = 0 → u ≠ 0 → J.hessian u u < 0 := fun u huw hu ↦ by
    by_contra! hge
    set s := r ⬝ᵥ u / (r ⬝ᵥ w) with hs
    set y := u - s • w with hy
    have hry : r ⬝ᵥ y = 0 := by
      rw [hy, dotProduct_sub, dotProduct_smul, smul_eq_mul, hs, div_mul_cancel₀ _ hrw, sub_self]
    have hJy : J.hessian y y = J.hessian u u + s ^ 2 * (t * (w ⬝ᵥ w)) := by
      have h₁ := hJw u
      have h₂ : J.hessian w u = 0 := by rw [hJ.symm, h₁, huw, mul_zero]
      rw [huw, mul_zero] at h₁
      have h₃ := hJw w
      simp only [hJ.hessian_eq, hy, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, h₃]
      ring
    have hyH : y ⬝ᵥ H *ᵥ y = 0 := by
      have := hessian_eq_add_square hJ hJH y y
      rw [hry, mul_zero, mul_zero, add_zero] at this
      exact le_antisymm (hnp y).1 (this ▸ hJy ▸
        add_nonneg hge (mul_nonneg (sq_nonneg s) (mul_pos ht hww).le))
    obtain ⟨q, hq⟩ := (hnp y).2 hyH
    rw [hq, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_left hrx.ne'] at hry
    rw [hry, zero_smul] at hq
    have hus : u = s • w := sub_eq_zero.1 hq
    rw [hus, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_left hww.ne'] at huw
    exact hu (by rw [hus, huw, zero_smul])
  have hzw : z ⬝ᵥ w ≠ 0 := fun e ↦ by
    have hzero : ∀ y, x ⬝ᵥ H *ᵥ y = 0 := fun y ↦ by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, hker, zero_dotProduct]
    have h₁ : t * (x ⬝ᵥ w) = c * ((r ⬝ᵥ w) * (r ⬝ᵥ x)) := by
      have h := (hessian_eq_add_square hJ hJH x w).symm.trans (hJw x)
      rw [hzero, zero_add] at h
      exact h.symm
    have h₂ : t * (w ⬝ᵥ w) ≤ c * (r ⬝ᵥ w) ^ 2 := by
      have h := (hessian_eq_add_square hJ hJH w w).symm.trans (hJw w)
      rw [← h, ← sq]
      exact add_le_of_nonpos_left (hnp w).1
    -- the value of the covector along the axis is large against the square of the direction
    have h₃ : (r ⬝ᵥ x) * (w ⬝ᵥ w) ≤ (x ⬝ᵥ w) * (r ⬝ᵥ w) := by
      refine le_of_mul_le_mul_left ?_ ht
      calc t * ((r ⬝ᵥ x) * (w ⬝ᵥ w)) = (r ⬝ᵥ x) * (t * (w ⬝ᵥ w)) := by ring
        _ ≤ (r ⬝ᵥ x) * (c * (r ⬝ᵥ w) ^ 2) := mul_le_mul_of_nonneg_left h₂ hrx.le
        _ = t * (x ⬝ᵥ w) * (r ⬝ᵥ w) := by rw [h₁]; ring
        _ = t * ((x ⬝ᵥ w) * (r ⬝ᵥ w)) := by ring
    have h₄ := hclose w hrw
    dsimp only at h₄
    set d := (r ⬝ᵥ x) • z - (r ⬝ᵥ z) • x with hd
    have h₅ : d ⬝ᵥ w = -((r ⬝ᵥ z) * (x ⬝ᵥ w)) := by
      rw [hd, sub_dotProduct, smul_dotProduct, smul_dotProduct, e, smul_zero, zero_sub, smul_eq_mul]
    have h₆ : (d ⬝ᵥ w) ^ 2 ≤ (d ⬝ᵥ d) * (w ⬝ᵥ w) := by
      simp only [dotProduct, ← sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [h₅, neg_sq] at h₆
    have h₇ := pow_le_pow_left₀ (mul_pos hrx hww).le h₃ 2
    nlinarith [mul_le_mul_of_nonneg_right h₆ (sq_nonneg (r ⬝ᵥ w)),
      mul_le_mul_of_nonneg_left h₇ (sq_nonneg (r ⬝ᵥ z)), mul_lt_mul_of_pos_left h₄ hww]
  set P := Matrix.toLin' (1 - lineProjection w) with hPdef
  have hP : ∀ u, P u = u - ((w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ u)) • w := fun u ↦ by
    rw [hPdef, Matrix.toLin'_apply, sub_mulVec, one_mulVec, lineProjection_mulVec]
  have hPw : ∀ u, P u ⬝ᵥ w = 0 := fun u ↦ by
    rw [hP, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm w u, mul_right_comm,
      inv_mul_cancel₀ hww.ne', one_mul, sub_self]
  have hPfix : ∀ u, u ⬝ᵥ w = 0 → P u = u := fun u hu ↦ by
    rw [hP, dotProduct_comm w u, hu, mul_zero, zero_smul, sub_zero]
  refine ⟨m.le_succ, P, ⟨fun u ↦ hPfix _ (hPw u), fun u u' ↦ ?_, ?_, fun u u' ↦ ?_, fun u hu ↦
    hbelow _ (hPw u) hu⟩, fun u hu hu0 ↦ ?_, ?_⟩
  · simp only [hP, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w u', dotProduct_comm u w]
    ring
  · have h := trace_eq_finrank_range (P := P) fun u ↦ hPfix _ (hPw u)
    rw [hPdef, LinearMap.toMatrix'_toLin', trace_sub, lineProjection, trace_smul, trace_vecMulVec,
      smul_eq_mul, inv_mul_cancel₀ hww.ne', trace_one, Fintype.card_fin, Nat.cast_succ,
      add_sub_cancel_right] at h
    exact_mod_cast h.symm
  · have e : J.hessian (P u) (u' - P u') = 0 := by
      rw [hP u', sub_sub_cancel, hJ.hessian_eq, mulVec_smul, dotProduct_smul, ← hJ.hessian_eq,
        hJw, hPw, mul_zero, smul_zero]
    exact ⟨e, (hJ.symm _ _).trans e⟩
  · rw [hP, sub_eq_zero] at hu
    rw [hu, hJ.hessian_eq, mulVec_smul, hHw, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    have h0 : (w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ u) ≠ 0 := fun e ↦ hu0 (by rw [hu, e, zero_smul])
    simp only [smul_eq_mul]
    nlinarith [mul_pos (mul_self_pos.2 h0) (mul_pos ht hww)]
  · refine Fintype.linearIndependent_iff.2 fun q hq ↦ ?_
    have hs : P (∑ j : Fin m, q j • J.label j.castSucc) = 0 := by
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hq
      rw [map_smul]
      rfl
    rw [hP, sub_eq_zero] at hs
    have h0 := congrArg (· ⬝ᵥ z) hs
    simp only [sum_dotProduct, smul_dotProduct, hzlab, smul_eq_mul, dotProduct_comm w z,
      mul_zero, Finset.sum_const_zero] at h0
    rw [(mul_eq_zero.1 h0.symm).resolve_right hzw, zero_smul] at hs
    exact Fintype.linearIndependent_iff.1 (hlab.comp _ (Fin.castSucc_injective m)) q hs

end CobordismGeneral.CriticalData

end
