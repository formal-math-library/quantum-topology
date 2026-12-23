import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.RowFrame
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope

/-!
# The rows of a birth with the slope of its step

At birth data with the slope of a step the rows with times, and for the one without the functional
of its projected framing row, are linear rows off which the Hessian is positive and whose last
rises with the cubic term along the kernel.

## Main results

* `TangleGeneral.Higher.exists_rows_of_isFoldSlope`: these rows.
* `TangleGeneral.Higher.exists_rowCoordinates_of_isFoldSlope`: coordinates beginning with them.
-/

open Module Matrix CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {n : ℕ}

/-- **The rows at a birth with the slope of its step.** -/
theorem exists_rows_of_isFoldSlope {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    {p : Fin (n + 1)} (hb : J.IsBirth p) (hs : J.IsFoldSlope p)
    (T : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) (hT : ∀ u, J.slope u = T u) :
    ∃ R₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ,
      (∀ i : Fin (n + 1), ∀ (hi : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i), ∀ u,
        R₀ u i = J.slope u (rowDir (⟨i, Nat.lt_succ_of_le hi⟩ : Fin ((p : ℕ) + 1)))) ∧
      (∀ u, u ≠ 0 → (∀ i, i ≤ p → R₀ u i = 0) → 0 < J.hessian u u) ∧
      ∀ u, u ≠ 0 → (∀ w, J.hessian u w = 0) → 0 < R₀ u p * J.cubic u := by
  obtain ⟨_, _, v₀, _, _, _, hv₀, hker₀, _, _, _, _, _, hc₀⟩ := id hb
  have hcv : J.cubic v₀ ≠ 0 := right_ne_zero_of_mul hc₀.ne'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : p = 0 := Fin.eq_zero p
    let e₁ : Fin 1 → ℝ := fun _ ↦ 1
    have hsc : ∀ u : Fin 1 → ℝ, u = u 0 • e₁ := fun u ↦ funext fun i ↦ by
      simp [e₁, Fin.eq_zero i]
    have hc : J.cubic e₁ ≠ 0 := fun h0 ↦ hcv (by
      rw [hsc v₀, hJ.cubic_smul, h0, mul_zero])
    refine ⟨LinearMap.pi fun _ ↦ J.cubic e₁ • LinearMap.proj 0,
      fun i _ hi' ↦ absurd hi' (by omega), fun u hu hz ↦ ?_, fun u hu _ ↦ ?_⟩
    · have := hz 0 le_rfl
      simp [hc] at this
      exact absurd (funext fun i ↦ by rw [Fin.eq_zero i, this]; rfl) hu
    · have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by rw [hsc u, h0, zero_smul])
      conv_rhs => rw [hsc u, hJ.cubic_smul]
      simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        Pi.smul_apply, e₁]
      have := pow_pos (mul_pos (sq_pos_of_ne_zero hu0) (sq_pos_of_ne_zero hu0)) 1
      nlinarith [mul_pos this (sq_pos_of_ne_zero hc)]
  have hj : (p : ℕ) ≤ n := Nat.lt_succ_iff.1 p.isLt
  obtain ⟨-, -, P, -, -, -, hP, hPpos, -⟩ := (CriticalData.isBirth_iff hJ).1 hb
  have hfix : ∀ u, (∀ w, J.hessian u w = 0) → P *ᵥ u = u := fun u hker ↦ by
    have hMu : J.hessianMatrix *ᵥ u = 0 := funext fun i ↦ by
      have := (hJ.symm (Pi.single i 1) u).trans (hker _)
      simpa [hJ.hessian_eq, single_dotProduct] using this
    by_contra hne
    refine (hPpos (u - P *ᵥ u) ?_ (sub_ne_zero.2 (Ne.symm hne))).ne' ?_
    · rw [mulVec_sub, mulVec_mulVec, hP.mul_self, sub_self]
    · rw [mulVec_sub J.hessianMatrix, mulVec_mulVec, hP.commute, ← mulVec_mulVec, hMu]
      simp
  obtain ⟨v, hv₁, hkerv, hPv⟩ := Generation.exists_unit_kernel hJ hv₀ hker₀ hP hPpos
  let L : Fin ((p : ℕ) + 1) → (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := fun i ↦
    if (p : ℕ) + 1 ≤ n + i then (LinearMap.proj (rowDir i)).comp T
    else dotProductBilin ℝ ℝ (P *ᵥ J.label (i.castLE (Nat.succ_le_succ hj)))
  let R₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ := LinearMap.pi fun i ↦
    if hi : i ≤ p then L ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  have hR : ∀ (i : Fin (n + 1)) (hi : i ≤ p) u, R₀ u i = L ⟨i, Nat.lt_succ_of_le hi⟩ u :=
    fun i hi u ↦ by simp [R₀, hi]
  have htimed : ∀ (i : Fin (n + 1)) (hi : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i) u,
      R₀ u i = J.slope u (rowDir (⟨i, Nat.lt_succ_of_le hi⟩ : Fin ((p : ℕ) + 1))) :=
    fun i hi hi' u ↦ by
      rw [hR i hi, hT]
      simp only [L, if_pos hi', LinearMap.comp_apply, LinearMap.proj_apply]
  refine ⟨R₀, htimed, fun u hu hz ↦ ?_, fun u hu hker ↦ ?_⟩
  · by_contra hle
    have hrow : ∀ i : Fin ((p : ℕ) + 1), L i u = 0 := fun i ↦ by
      have hi : (⟨i, by omega⟩ : Fin (n + 1)) ≤ p := Fin.le_def.2 (Nat.lt_succ_iff.1 i.isLt)
      simpa [hR _ hi] using hz _ hi
    have ht : J.IsTimed hj P u := fun i hi ↦ by
      have := hrow i
      simp only [L, if_neg (show ¬(p : ℕ) + 1 ≤ n + i by omega)] at this
      simpa using this
    refine ((hs hj hn P hP).1 u hu (not_lt.1 hle) ht).ne'
      (Finset.sum_eq_zero fun i _ ↦ ?_)
    by_cases hi : (p : ℕ) + 1 ≤ n + i
    · have := hrow i
      simp only [L, if_pos hi, LinearMap.comp_apply, LinearMap.proj_apply, ← hT] at this
      rw [this, zero_mul]
    · rw [ht i (by omega), mul_zero]
  · have hsq := CriticalData.dotProduct_self_pos hu
    set c := (Real.sqrt (u ⬝ᵥ u))⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hsq)
    have h₁ : (c • u) ⬝ᵥ (c • u) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul, hc, ← mul_inv,
        Real.mul_self_sqrt hsq.le, smul_eq_mul, inv_mul_cancel₀ hsq.ne']
    have hk : ∀ w, J.hessian (c • u) w = 0 := fun w ↦ by
      rw [hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq, hker, smul_zero]
    have hrise := (hs hj hn P hP).2 _ (hfix _ hk) h₁ hk
    have hlast : R₀ (c • u) p = J.slope (c • u) (rowDir (Fin.last (p : ℕ))) :=
      htimed p le_rfl (by omega) _
    rw [← hlast, map_smul, Pi.smul_apply, smul_eq_mul, hJ.cubic_smul,
      show c * R₀ u p * (c ^ 3 * J.cubic u) = c ^ 4 * (R₀ u p * J.cubic u) by ring] at hrise
    exact pos_of_mul_pos_right hrise (pow_pos hcpos 4).le

/-- **Coordinates by the rows at a birth with the slope of its step**: the rows with times are
coordinates up to the axis, with the signs of the birth across it and a kernel vector rising by
one along it with positive cubic term; the slope may be read with positive factors. -/
theorem exists_rowCoordinates_of_isFoldSlope {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    {p : Fin (n + 1)} (hb : J.IsBirth p) {d : Fin (n + 1) → ℝ} (hd : ∀ i, 0 < d i)
    (hs : CriticalData.IsFoldSlope { J with slope := fun u i ↦ d i * J.slope u i } p)
    (T : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) (hT : ∀ u, J.slope u = T u) :
    ∃ (e : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (u₀ : Fin (n + 1) → ℝ),
      (∀ i : Fin ((p : ℕ) + 1), (p : ℕ) + 1 ≤ n + i →
        ∀ u, J.slope u (rowDir i) = e u (i.castLE p.isLt)) ∧
      (∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → J.hessian (e.symm v) (e.symm v) < 0) ∧
      (∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < J.hessian (e.symm v) (e.symm v)) ∧
      e u₀ p = 1 ∧ (∀ w, J.hessian u₀ w = 0) ∧ 0 < J.cubic u₀ := by
  obtain ⟨R₀, htimed, hpos, hrise⟩ := exists_rows_of_isFoldSlope
    (J := { J with slope := fun u i ↦ d i * J.slope u i })
    ⟨hJ.hessian_eq, hJ.transpose_eq, hJ.cubic_smul⟩
    (CriticalData.IsBirth.congr (J := J) rfl rfl (fun _ _ ↦ rfl) hb) hs
    (LinearMap.pi fun i ↦ d i • (LinearMap.proj i).comp T) fun u ↦ funext fun i ↦ by simp [hT]
  let r : Fin (n + 1) → ℝ := fun i ↦
    if hi : i ≤ p then (d (rowDir (⟨i, Nat.lt_succ_of_le hi⟩ : Fin ((p : ℕ) + 1))))⁻¹ else 1
  have hr : ∀ i, 0 < r i := fun i ↦ by
    simp only [r]
    split_ifs with hi
    exacts [inv_pos.2 (hd _), one_pos]
  let R₁ : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ :=
    LinearMap.pi fun i ↦ r i • (LinearMap.proj i).comp R₀
  have hR₁ : ∀ u i, R₁ u i = r i * R₀ u i := fun u i ↦ by simp [R₁]
  obtain ⟨e, u₀, hrow, h⟩ := exists_rowEquiv_of_isBirth hJ hb R₁
    (fun u hu hz ↦ hpos u hu fun i hi ↦
      (mul_eq_zero.1 ((hR₁ u i).symm.trans (hz i hi))).resolve_left (hr i).ne')
    fun u hu hker ↦ by
      rw [hR₁, mul_assoc]
      exact mul_pos (hr p) (hrise u hu hker)
  refine ⟨e, u₀, fun i hi u ↦ ?_, h⟩
  have hip : i.castLE p.isLt ≤ p := Fin.le_def.2 (Nat.lt_succ_iff.1 i.isLt)
  rw [← hrow _ hip u, hR₁, htimed _ hip hi u]
  simp only [r, dif_pos hip]
  exact (inv_mul_cancel_left₀ (hd _).ne' _).symm

end TangleGeneral.Higher
