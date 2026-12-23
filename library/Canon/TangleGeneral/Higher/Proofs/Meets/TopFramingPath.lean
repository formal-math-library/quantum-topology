import Canon.TangleGeneral.Higher.Proofs.Meets.TopMark

/-!
# Paths of dual framings at the top axis

At the top axis a vector killed by the timed rows is off the dual vectors of the others, so with
it in front two dual framings become frames, and straight lines of these stay invertible.  With
coordinates in these frames straight too, the dual framings run invertibly from the one to the
other when the determinants of their rows have one sign, and their timed parts run straight, so
stay positively pairing with the slopes.

## Main definitions

* `TangleGeneral.Higher.killedFrame ξ Γ`: the dual framing with first vector `ξ`.
* `TangleGeneral.Higher.topFramingPath ξ Γ Γ'`: **the dual framings on the way.**

## Main results

* `TangleGeneral.Higher.det_mul_det_pos_of_line`: signs along invertible segments.
* `TangleGeneral.Higher.isUnit_det_topFramingPath`: **they stay invertible.**
* `TangleGeneral.Higher.pairing_pos_topFramingPath`: **their timed parts pair positively.**
-/

open Set Matrix CobordismGeneral
open CobordismGeneral.Generation (Coord)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The determinant of a matrix fixing the vectors away from the first coordinate. -/
private theorem det_eq_apply_zero_of_mulVec_eq (T : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (hT : ∀ x : Coord (n + 2), x 0 = 0 → T *ᵥ x = x) : T.det = T 0 0 := by
  have e : T = (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).updateCol 0 fun r ↦ T r 0 := by
    ext r b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [updateCol_ne hb]
      have := congrFun (hT (Pi.single b 1) (Pi.single_eq_of_ne hb.symm _)) r
      simpa [mulVec_single_one, Matrix.one_apply, Pi.single_apply] using this
  conv_lhs => rw [e]
  rw [← cramer_apply, cramer_one]
  rfl

/-- Matrices joined by a segment of invertible ones have determinants of one sign. -/
theorem det_mul_det_pos_of_line {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit ((1 - t) • A + t • B).det) : 0 < A.det * B.det := by
  by_contra hneg
  have hcont : ContinuousOn (fun t : ℝ ↦ ((1 - t) • A + t • B).det) (Icc 0 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).matrix_det.continuousOn
  obtain ⟨t, ht, e⟩ : (0 : ℝ) ∈ (fun t : ℝ ↦ ((1 - t) • A + t • B).det) '' Icc 0 1 := by
    rcases mul_nonpos_iff.1 (not_lt.1 hneg) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact isPreconnected_Icc.intermediate_value (right_mem_Icc.2 zero_le_one)
        (left_mem_Icc.2 zero_le_one) hcont ⟨by simpa using hb, by simpa using ha⟩
    · exact isPreconnected_Icc.intermediate_value (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) hcont ⟨by simpa using ha, by simpa using hb⟩
  exact (h t ht).ne_zero e

section Framing

variable {ξ : Coord (n + 2)} {Γ Γ' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}

/-- The dual framing with first vector `ξ`. -/
def killedFrame (ξ : Coord (n + 2)) (Γ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Γ⁻¹.updateCol 0 ξ

/-- **The dual framings on the way**: straight in straight frames with first vector `ξ`. -/
def topFramingPath (ξ : Coord (n + 2)) (Γ Γ' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (c : ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  ((1 - c) • killedFrame ξ Γ + c • killedFrame ξ Γ') *
    ((1 - c) • ((killedFrame ξ Γ)⁻¹ * Γ⁻¹) + c • ((killedFrame ξ Γ')⁻¹ * Γ'⁻¹))

/-- Away from the first coordinate the frame is the framing. -/
theorem killedFrame_mulVec_eq {x : Coord (n + 2)} (hx : x 0 = 0) :
    killedFrame ξ Γ *ᵥ x = Γ⁻¹ *ᵥ x := by
  funext i
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simp [hx]
  · simp [killedFrame, updateCol_ne hj]

/-- The frame on any vector. -/
theorem killedFrame_mulVec (x : Coord (n + 2)) :
    killedFrame ξ Γ *ᵥ x = x 0 • ξ + Γ⁻¹ *ᵥ (x - x 0 • Pi.single 0 1) := by
  set e : Coord (n + 2) := Pi.single 0 1 with he
  have h0 : killedFrame ξ Γ *ᵥ (x 0 • e) = x 0 • ξ := by
    rw [mulVec_smul, he, mulVec_single_one]
    exact congrArg (x 0 • ·) (funext fun i ↦ by simp [killedFrame])
  have hx' : (x - x 0 • e) 0 = 0 := by simp [e]
  conv_lhs => rw [← add_sub_cancel (x 0 • e) x, mulVec_add, h0, killedFrame_mulVec_eq hx']

variable {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {D : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {i : ι} (hξ : ξ ≠ 0)
  (hker : ∀ a : Fin (n + 1), (g i *ᵥ D ξ) (Fin.natAdd k a) = 0)
  (hΓ : IsUnit Γ.det) (hL : ∀ j u, u ≠ 0 → (Γ *ᵥ u) 0 = 0 →
    0 < ∑ a : Fin (n + 1), (g j *ᵥ D u) (Fin.natAdd k a) * (Γ *ᵥ u) a.succ)
  (hΓ' : IsUnit Γ'.det) (hL' : ∀ j u, u ≠ 0 → (Γ' *ᵥ u) 0 = 0 →
    0 < ∑ a : Fin (n + 1), (g j *ᵥ D u) (Fin.natAdd k a) * (Γ' *ᵥ u) a.succ)
include hΓ hL hΓ' hL'

/-- **Straight dual vectors pair positively with the slopes.** -/
theorem pairing_pos_line {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (j : ι) {x : Coord (n + 2)}
    (hx : x ≠ 0) (hx0 : x 0 = 0) :
    0 < ∑ a : Fin (n + 1),
      (g j *ᵥ D ((1 - c) • (Γ⁻¹ *ᵥ x) + c • (Γ'⁻¹ *ᵥ x))) (Fin.natAdd k a) * x a.succ := by
  have key : ∀ {B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}, IsUnit B.det →
      (∀ j u, u ≠ 0 → (B *ᵥ u) 0 = 0 →
        0 < ∑ a : Fin (n + 1), (g j *ᵥ D u) (Fin.natAdd k a) * (B *ᵥ u) a.succ) →
      0 < ∑ a : Fin (n + 1), (g j *ᵥ D (B⁻¹ *ᵥ x)) (Fin.natAdd k a) * x a.succ :=
    fun {B} hB h ↦ by
      have hBx : B *ᵥ (B⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
      have := h j (B⁻¹ *ᵥ x) (fun e ↦ hx (by rw [← hBx, e, mulVec_zero])) (by rw [hBx, hx0])
      rwa [hBx] at this
  refine (mem_Ioi.1 ((convex_Ioi (0 : ℝ)) (key hΓ hL) (key hΓ' hL') (sub_nonneg.2 hc.2) hc.1
    (sub_add_cancel 1 c))).trans_eq ?_
  simp only [map_add, map_smul, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

include hξ hker

/-- The straight frames are invertible. -/
theorem isUnit_det_killedFrame_line {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsUnit ((1 - c) • killedFrame ξ Γ + c • killedFrame ξ Γ').det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun x hx ↦ ?_
  have hx' : ((1 - c) • killedFrame ξ Γ + c • killedFrame ξ Γ') *ᵥ x = 0 := hx
  rw [add_mulVec, smul_mulVec, smul_mulVec, killedFrame_mulVec, killedFrame_mulVec] at hx'
  set y := x - x 0 • Pi.single (0 : Fin (n + 2)) (1 : ℝ) with hy
  have hline : x 0 • ξ + ((1 - c) • (Γ⁻¹ *ᵥ y) + c • (Γ'⁻¹ *ᵥ y)) = 0 := by
    rw [← hx']
    module
  have hy0 : y = 0 := by_contra fun hne ↦ by
    refine (pairing_pos_line hΓ hL hΓ' hL' hc i hne (by simp [y])).ne' ?_
    rw [eq_neg_of_add_eq_zero_right hline]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [map_neg, map_smul, mulVec_neg, mulVec_smul, hker a]
  rw [hy0, mulVec_zero, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero] at hline
  have h0 : x 0 = 0 := (smul_eq_zero.1 hline).resolve_right hξ
  rw [hy, h0, zero_smul, sub_zero] at hy0
  exact hy0

/-- The straight coordinates keep the vectors away from the first and the sign of the first. -/
private theorem coords_spec {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hsign : 0 < Γ.det * Γ'.det) :
    IsUnit ((1 - c) • ((killedFrame ξ Γ)⁻¹ * Γ⁻¹) + c • ((killedFrame ξ Γ')⁻¹ * Γ'⁻¹)).det ∧
      ∀ x : Coord (n + 2), x 0 = 0 →
        ((1 - c) • ((killedFrame ξ Γ)⁻¹ * Γ⁻¹) + c • ((killedFrame ξ Γ')⁻¹ * Γ'⁻¹)) *ᵥ x = x := by
  have hN : ∀ t ∈ Icc (0 : ℝ) 1,
      IsUnit ((1 - t) • killedFrame ξ Γ + t • killedFrame ξ Γ').det :=
    fun t ht ↦ isUnit_det_killedFrame_line hξ hker hΓ hL hΓ' hL' ht
  have h0 : IsUnit (killedFrame ξ Γ).det := by simpa using hN 0 ⟨le_rfl, zero_le_one⟩
  have h1 : IsUnit (killedFrame ξ Γ').det := by simpa using hN 1 ⟨zero_le_one, le_rfl⟩
  have hfix : ∀ {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}, IsUnit (killedFrame ξ A).det →
      ∀ x : Coord (n + 2), x 0 = 0 → ((killedFrame ξ A)⁻¹ * A⁻¹) *ᵥ x = x := fun hA x hx ↦ by
    rw [← mulVec_mulVec, ← killedFrame_mulVec_eq (ξ := ξ) hx, mulVec_mulVec,
      nonsing_inv_mul _ hA, one_mulVec]
  have hfixc : ∀ x : Coord (n + 2), x 0 = 0 →
      ((1 - c) • ((killedFrame ξ Γ)⁻¹ * Γ⁻¹) + c • ((killedFrame ξ Γ')⁻¹ * Γ'⁻¹)) *ᵥ x = x :=
    fun x hx ↦ by
      rw [add_mulVec, smul_mulVec, smul_mulVec, hfix h0 x hx, hfix h1 x hx, ← add_smul,
        sub_add_cancel, one_smul]
  refine ⟨?_, hfixc⟩
  have hdet := det_eq_apply_zero_of_mulVec_eq (n := n)
  have hsame : 0 < (killedFrame ξ Γ).det * (killedFrame ξ Γ').det :=
    det_mul_det_pos_of_line hN
  rw [hdet _ hfixc, isUnit_iff_ne_zero]
  have e₀ := hdet _ (hfix h0)
  have e₁ := hdet _ (hfix h1)
  rw [det_mul, det_nonsing_inv, det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    ← mul_inv] at e₀ e₁
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← e₀, ← e₁]
  set a := (killedFrame ξ Γ).det * Γ.det
  set b := (killedFrame ξ Γ').det * Γ'.det
  have hab : 0 < a * b := (mul_pos hsame hsign).trans_eq (by simp only [a, b]; ring)
  have hpos : 0 < ((1 - c) * a⁻¹ + c * b⁻¹) * a := by
    have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne'
    have hba : 0 < b⁻¹ * a := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨pa, pb⟩ | ⟨pa, pb⟩
      · exact mul_pos (inv_pos.2 pb) pa
      · exact mul_pos_of_neg_of_neg (inv_lt_zero.2 pb) pa
    rw [add_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one, mul_assoc]
    rcases hc.1.eq_or_lt with rfl | hc0
    · simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hc.2) (mul_pos hc0 hba)
  exact left_ne_zero_of_mul hpos.ne'

variable (hsign : 0 < Γ.det * Γ'.det)
include hsign

/-- **The framings on the way are invertible.** -/
theorem isUnit_det_topFramingPath {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsUnit (topFramingPath ξ Γ Γ' c).det := by
  rw [topFramingPath, det_mul]
  exact (isUnit_det_killedFrame_line hξ hker hΓ hL hΓ' hL' hc).mul
    (coords_spec hξ hker hΓ hL hΓ' hL' hc hsign).1

/-- **Away from the first coordinate they run straight.** -/
theorem topFramingPath_mulVec {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {x : Coord (n + 2)} (hx : x 0 = 0) :
    topFramingPath ξ Γ Γ' c *ᵥ x = (1 - c) • (Γ⁻¹ *ᵥ x) + c • (Γ'⁻¹ *ᵥ x) := by
  rw [topFramingPath, ← mulVec_mulVec, (coords_spec hξ hker hΓ hL hΓ' hL' hc hsign).2 x hx,
    add_mulVec, smul_mulVec, smul_mulVec, killedFrame_mulVec_eq hx, killedFrame_mulVec_eq hx]

omit hsign in
/-- They start at the first framing and end at the second. -/
theorem topFramingPath_ends :
    topFramingPath ξ Γ Γ' 0 = Γ⁻¹ ∧ topFramingPath ξ Γ Γ' 1 = Γ'⁻¹ := by
  have h0 : IsUnit (killedFrame ξ Γ).det := by
    simpa using isUnit_det_killedFrame_line hξ hker hΓ hL hΓ' hL' (left_mem_Icc.2 zero_le_one)
  have h1 : IsUnit (killedFrame ξ Γ').det := by
    simpa using isUnit_det_killedFrame_line hξ hker hΓ hL hΓ' hL' (right_mem_Icc.2 zero_le_one)
  simp [topFramingPath, ← Matrix.mul_assoc, mul_nonsing_inv _ h0, mul_nonsing_inv _ h1]

/-- **Their timed parts pair positively with the slopes.** -/
theorem pairing_pos_topFramingPath {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (j : ι) {u : Coord (n + 2)}
    (hu : u ≠ 0) (hu0 : ((topFramingPath ξ Γ Γ' c)⁻¹ *ᵥ u) 0 = 0) :
    0 < ∑ a : Fin (n + 1), (g j *ᵥ D u) (Fin.natAdd k a) *
      ((topFramingPath ξ Γ Γ' c)⁻¹ *ᵥ u) a.succ := by
  set A := topFramingPath ξ Γ Γ' c
  set x := A⁻¹ *ᵥ u with hx
  have hA : IsUnit A.det := isUnit_det_topFramingPath hξ hker hΓ hL hΓ' hL' hsign hc
  have e : u = (1 - c) • (Γ⁻¹ *ᵥ x) + c • (Γ'⁻¹ *ᵥ x) := by
    rw [← topFramingPath_mulVec hξ hker hΓ hL hΓ' hL' hsign hc hu0, hx, mulVec_mulVec,
      mul_nonsing_inv _ hA, one_mulVec]
  have hxne : x ≠ 0 := fun h0 ↦ hu (by rw [e, h0, mulVec_zero, mulVec_zero]; simp)
  conv_rhs => rw [e]
  exact pairing_pos_line hΓ hL hΓ' hL' hc j hxne hu0

end Framing

end TangleGeneral.Higher

end
