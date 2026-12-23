import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Data
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedForms

/-!
# Matched forms give the data of the slope class in every orthonormal frame

Let a form on coordinates of a plane be matched with rows, let an inner product be compatible and
let covectors agree with the rows on the orthogonal of their kernel.  Read in a frame orthonormal
for the product these are a Morse point of the index of the rows with the slope of its step.  As
the hypotheses are convex in covectors and product this gives the paths of data of the class.

## Main results

* `TangleGeneral.Higher.isMorse_and_isMorseSlope_of_isMatchedForm`: the data.
* `TangleGeneral.Higher.isMatchedForm_of_isMorseSlope`: conversely.
-/

open Matrix CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {n j : ℕ} {R β : Matrix (Fin j) (Fin (n + 1)) ℝ}
  {H g E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- In an orthonormal frame a compatible product makes a matched form aligned. -/
theorem IsMatchedForm.isAlignedForm_frame (h : IsMatchedForm R β H) (hg : IsCompatible β H g)
    (hE : Eᵀ * g * E = 1) :
    IsAlignedForm (R * E) (β * E) (Eᵀ * H * E) ∧ IsSlopeForm (R * E) (β * E) (Eᵀ * H * E) ∧
      IsUnit (β * E * (β * E)ᵀ).det ∧
        ∀ w z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (E *ᵥ ((β * E)ᵀ *ᵥ w)) = 0 := by
  have hu : IsUnit E.det := isUnit_det_of_left_inverse hE
  have hinj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)
  have hgE : g * E * Eᵀ = 1 := mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc]; exact hE)
  have hne : ∀ {v : Fin (n + 1) → ℝ}, v ≠ 0 → E *ᵥ v ≠ 0 := fun hv h0 ↦
    hv (hinj (h0.trans (mulVec_zero _).symm))
  have hform : ∀ u v, u ⬝ᵥ (Eᵀ * H * E) *ᵥ v = (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ v) := fun u v ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Eᵀ, vecMul_transpose]
  have horth : ∀ w z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (E *ᵥ ((β * E)ᵀ *ᵥ w)) = 0 := fun w z hz ↦ by
    set x := E *ᵥ ((β * E)ᵀ *ᵥ w) with hx
    have hgx : g *ᵥ x = βᵀ *ᵥ w := by
      rw [hx, mulVec_mulVec, mulVec_mulVec, transpose_mul, ← Matrix.mul_assoc, hgE,
        Matrix.one_mul]
    set m := negProjection β H *ᵥ x
    have hzx : β *ᵥ (x - m) = 0 := by
      rw [mulVec_sub, mulVec_mulVec x β (negProjection β H), h.mul_negProjection, sub_self]
    have h₁ : (x - m) ⬝ᵥ g *ᵥ x = 0 := by
      rw [hgx, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hzx, zero_dotProduct]
    have h₂ : (x - m) ⬝ᵥ g *ᵥ m = 0 := hg _ _ hzx fun z' hz' ↦ h.orth_negProjection x z' hz'
    have h₃ : (x - m) ⬝ᵥ g *ᵥ (x - m) = 0 := by rw [mulVec_sub, dotProduct_sub, h₁, h₂, sub_self]
    obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu) (x - m)
    have e : y ⬝ᵥ (Eᵀ * g * E) *ᵥ y = (x - m) ⬝ᵥ g *ᵥ (x - m) := by
      rw [← hy, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y Eᵀ, vecMul_transpose]
    rw [hE, one_mulVec, h₃] at e
    have hxm : x = m := sub_eq_zero.1 (by
      rw [← hy, dotProduct_self_eq_zero.1 e, mulVec_zero])
    exact hxm ▸ h.orth_negProjection x z hz
  have hsl : IsSlopeForm (R * E) (β * E) (Eᵀ * H * E) := fun u hu' hle ↦ by
    rw [hform] at hle
    simpa only [mulVec_mulVec] using h.slope (E *ᵥ u) (hne hu') hle
  have hsymm : (Eᵀ * H * E)ᵀ = Eᵀ * H * E := by simp [transpose_mul, h.symm, Matrix.mul_assoc]
  refine ⟨⟨hsymm, fun c w hw ↦ ?_, fun c hc ↦ ?_, fun w hw hw' ↦ ?_,
    fun u hu' hne' ↦ hsl.pos_rows hu' hne'⟩, hsl, ?_, horth⟩
  · rw [hform, h.dotProduct_comm_mulVec]
    exact horth c _ (by rwa [mulVec_mulVec])
  · rw [hform]
    exact h.neg_of_orth (hne hc) fun z hz ↦ horth c z hz
  · rw [hform]
    exact h.pos_of_mulVec_eq_zero (by rwa [mulVec_mulVec]) (hne hw')
  · obtain ⟨V, hV⟩ := h.exists_neg
    have hBV : IsUnit ((β * E) * (E⁻¹ * V)).det := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, mul_nonsing_inv _ hu, Matrix.one_mul]
      exact h.isUnit_det_mul hV
    refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
    have hb : (β * E)ᵀ *ᵥ (c - c') = 0 := dotProduct_self_eq_zero.1 (by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, mulVec_sub,
        he, sub_self, zero_dotProduct])
    refine sub_eq_zero.1 (mulVec_injective_iff_isUnit.2
      (isUnit_transpose _ |>.2 ((isUnit_iff_isUnit_det _).2 hBV))
      ((?_ : ((β * E) * (E⁻¹ * V))ᵀ *ᵥ (c - c') = 0).trans (mulVec_zero _).symm))
    rw [transpose_mul, ← mulVec_mulVec, hb, mulVec_zero]

/-- **Matched forms give the data of the slope class**: in a frame orthonormal for a compatible
product, with labels agreeing with the rows on the orthogonal of their kernel. -/
theorem isMorse_and_isMorseSlope_of_isMatchedForm {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (hjn : j ≤ n) (h : IsMatchedForm R β H) (hg : IsCompatible β H g) (hE : Eᵀ * g * E = 1)
    (hH : J.hessianMatrix = Eᵀ * H * E)
    (hR : ∀ u i, (R *ᵥ (E *ᵥ u)) i = J.slope u (rowDir i))
    (hlabel : ∀ (i : Fin j) (w : Fin (n + 1) → ℝ),
      (∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (E *ᵥ w) = 0) →
        J.label (i.castLE (hjn.trans n.le_succ)) ⬝ᵥ w = (β *ᵥ (E *ᵥ w)) i) :
    J.IsMorse j ∧ J.IsMorseSlope j := by
  obtain ⟨hal, hsl, hB, horth⟩ := h.isAlignedForm_frame hg hE
  rw [← hH] at hal hsl
  set B := β * E with hBdef
  obtain ⟨hspl, hpos⟩ := isSplitting_of_isAlignedForm hJ hal hB
  obtain ⟨hM, hneg⟩ := hspl.isNegativeProjection hJ fun u hPu ↦ by
    rcases eq_or_ne u 0 with rfl | hne
    · rw [hJ.hessian_eq]; simp
    · exact (hpos u hPu hne).le
  rw [LinearMap.toMatrix'_toLin'] at hM hneg
  have hoff : IsPositiveOff J.hessianMatrix (rowProjection B) := fun v hv hne ↦ by
    rw [← hJ.hessian_eq]
    exact hpos v (by simpa using hv) hne
  have hlab : ∀ i : Fin j,
      rowProjection B *ᵥ J.label (i.castLE (hjn.trans n.le_succ)) = B i := fun i ↦ by
    refine dotProduct_eq _ _ fun w ↦ ?_
    have e : rowProjection B *ᵥ w = Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ w)) := by
      simp [rowProjection, mulVec_mulVec, Matrix.mul_assoc]
    have hh := hlabel i (rowProjection B *ᵥ w) fun z hz ↦ by
      rw [e]
      exact horth _ z hz
    rw [mulVec_mulVec, ← hBdef, mulVec_mulVec, mul_rowProjection hB] at hh
    rw [← transpose_rowProjection, mulVec_transpose, ← dotProduct_mulVec, hh]
    rfl
  have hlin : LinearIndependent ℝ
      fun i : Fin j ↦ rowProjection B *ᵥ J.label (i.castLE (hjn.trans n.le_succ)) := by
    simp only [hlab]
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hz : Bᵀ *ᵥ c = 0 := by
      rw [← hc]
      ext a
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    exact congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB)
      (show (B * Bᵀ) *ᵥ c = (B * Bᵀ) *ᵥ 0 by rw [← mulVec_mulVec, hz]; simp)) i
  have hm : J.IsMorse j :=
    (CriticalData.isMorse_iff hJ).2 ⟨hjn.trans n.le_succ, _, hM, hneg, hoff, hlin⟩
  have hrows : Matrix.of (J.framingRows j) = B := funext fun i ↦ by
    show J.framingRows j i = B i
    rw [CriticalData.framingRows, dif_pos (hjn.trans n.le_succ),
      CriticalData.framingProjection_eq hM (Or.inr hoff), hlab]
  refine ⟨hm, (isMorseSlope_iff (R := R * E) hJ hm hjn fun u i ↦ ?_).2 (hrows.symm ▸ hsl)⟩
  rw [← mulVec_mulVec]
  exact hR u i

/-- **The data of the slope class are of this kind**: the rows of the framing, read off a frame,
are matched, the product of the frame is compatible and the labels agree with the rows. -/
theorem isMatchedForm_of_isMorseSlope {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (hjn : j ≤ n) (hm : J.IsMorse j) (hs : J.IsMorseSlope j) (hsymm : Hᵀ = H)
    (hE : Eᵀ * g * E = 1) (hH : J.hessianMatrix = Eᵀ * H * E)
    (hR : ∀ u i, (R *ᵥ (E *ᵥ u)) i = J.slope u (rowDir i)) :
    ∃ β, IsMatchedForm R β H ∧ IsCompatible β H g ∧
      ∀ (i : Fin j) (w : Fin (n + 1) → ℝ),
        (∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (E *ᵥ w) = 0) →
          J.label (i.castLE (hjn.trans n.le_succ)) ⬝ᵥ w = (β *ᵥ (E *ᵥ w)) i := by
  have hu : IsUnit E.det := isUnit_det_of_left_inverse hE
  set B := Matrix.of (J.framingRows j) with hBdef
  obtain ⟨hal, hsl, hpp⟩ := isAlignedForm_of_isMorseSlope (R := R * E) hJ hm hjn
    (fun u i ↦ by rw [← mulVec_mulVec]; exact hR u i) hs
  have hB := isUnit_det_mul_transpose hpp.isUnit_det
  have hback : ∀ u, E *ᵥ (E⁻¹ *ᵥ u) = u := fun u ↦ by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hfwd : ∀ u, (B * E⁻¹) *ᵥ (E *ᵥ u) = B *ᵥ u := fun u ↦ by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hform : ∀ u v, u ⬝ᵥ J.hessianMatrix *ᵥ v = (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ v) := fun u v ↦ by
    rw [hH, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Eᵀ, vecMul_transpose]
  have hfix : ∀ y, (∀ z, (B * E⁻¹) *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (E *ᵥ y) = 0) →
      rowProjection B *ᵥ y = y := fun y hy ↦ by
    set z := y - rowProjection B *ᵥ y
    have hz : B *ᵥ z = 0 := by
      rw [mulVec_sub, mulVec_mulVec, mul_rowProjection hB, sub_self]
    have h₁ : z ⬝ᵥ J.hessianMatrix *ᵥ y = 0 := by
      rw [hform]
      exact hy _ (by rw [hfwd, hz])
    have e : rowProjection B *ᵥ y = Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ y)) := by
      simp [rowProjection, mulVec_mulVec, Matrix.mul_assoc]
    have hsymJ : ∀ a b, a ⬝ᵥ J.hessianMatrix *ᵥ b = b ⬝ᵥ J.hessianMatrix *ᵥ a := fun a b ↦ by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hal.symm, dotProduct_comm]
    have h₂ : z ⬝ᵥ J.hessianMatrix *ᵥ (rowProjection B *ᵥ y) = 0 := by
      rw [hsymJ, e]
      exact hal.orth _ z hz
    have h₃ : z ⬝ᵥ J.hessianMatrix *ᵥ z = 0 := by rw [mulVec_sub, dotProduct_sub, h₁, h₂, sub_self]
    exact (sub_eq_zero.1 (by_contra fun hne ↦ (hal.pos z hz hne).ne' h₃)).symm
  refine ⟨B * E⁻¹, ⟨hsymm, fun u hne hle ↦ ?_, ⟨E * Bᵀ, fun c hc ↦ ?_⟩⟩,
    fun u w hu' hw ↦ ?_, fun i w hw ↦ ?_⟩
  · have hne' : E⁻¹ *ᵥ u ≠ 0 := fun h0 ↦ hne (by rw [← hback u, h0, mulVec_zero])
    have h := hsl _ hne' (by rwa [hform, hback])
    rwa [← hfwd, ← mulVec_mulVec _ R E, hback] at h
  · rw [← mulVec_mulVec, ← hform]
    refine hal.neg c fun h0 ↦ hc ?_
    exact mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB)
      (by rw [← mulVec_mulVec, h0, mulVec_zero, mulVec_zero])
  · set y := E⁻¹ *ᵥ u
    set y' := E⁻¹ *ᵥ w
    have hg' : u ⬝ᵥ g *ᵥ w = y ⬝ᵥ y' := by
      conv_rhs => rw [← one_mulVec y', ← hE, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose, hback, hback]
    have hy : B *ᵥ y = 0 := by rwa [← hfwd, hback]
    have hy' := hfix y' fun z hz ↦ by rw [hback]; exact hw z hz
    rw [hg', ← hy', rowProjection, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose, hy, zero_dotProduct]
  · have hw' := hfix w hw
    obtain ⟨hM, -, hoff, -⟩ := framingRows_spec hJ hm
    obtain ⟨hspl, hpos⟩ := isSplitting_of_isAlignedForm hJ hal hB
    obtain ⟨hP, -⟩ := hspl.isNegativeProjection hJ fun v hv ↦ by
      rcases eq_or_ne v 0 with rfl | hne
      · rw [hJ.hessian_eq]; simp
      · exact (hpos v hv hne).le
    rw [LinearMap.toMatrix'_toLin'] at hP
    have e : J.framingProjection j = rowProjection B := (hM.eq_of_isPositiveOff hP hoff).symm
    rw [hfwd, ← hw', dotProduct_mulVec, ← mulVec_transpose, transpose_rowProjection, hw', ← e]
    show _ = J.framingRows j i ⬝ᵥ w
    rw [CriticalData.framingRows, dif_pos (hjn.trans n.le_succ)]

end TangleGeneral.Higher
