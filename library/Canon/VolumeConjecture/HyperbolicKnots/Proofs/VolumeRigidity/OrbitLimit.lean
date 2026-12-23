import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.Coordinates

/-!
# Orbits of points at infinity

The cross-ratio of four successive points of an orbit at infinity depends on the trace of the
isometry alone.  So if the points of an orbit tend, in moving coordinates, to those of a parabolic
orbit, the isometry is parabolic and its fixed point tends to the parabolic fixed point.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.crossRatio_orbit`
* `KashaevVolumeConjecture.VolumeRigidity.HasCoordinate.of_orbit`
-/

noncomputable section

open Hyperbolic Filter Topology Matrix
open Canon.IdealTetrahedron (vecDet)
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.VolumeRigidity

/-- The determinant of two points at infinity is that of their vectors. -/
theorem det_eq (p q : OnePoint ℂ) : PreBloch.det p q = vecDet (coordVec p) (coordVec q) := by
  simp [PreBloch.det, vecDet, coordVec]

/-- The cross-ratio of the points at infinity of four vectors. -/
theorem crossRatio_eq_vecDet {x : Fin 4 → OnePoint ℂ} {v : Fin 4 → Fin 2 → ℂ}
    (h : ∀ i, ∃ r : ℂ, r ≠ 0 ∧ v i = r • coordVec (x i)) :
    PreBloch.crossRatio (x 0) (x 1) (x 2) (x 3) = vecDet (v 3) (v 0) * vecDet (v 2) (v 1) /
      (vecDet (v 3) (v 1) * vecDet (v 2) (v 0)) := by
  choose r hr e using h
  have hs : ∀ (a b : ℂ) (v w : Fin 2 → ℂ), vecDet (a • v) (b • w) = a * b * vecDet v w :=
    fun a b v w => by simp [vecDet]; ring
  simp only [e, hs, PreBloch.crossRatio, det_eq]
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have h3 := hr 3
  rw [show r 3 * r 0 * vecDet (coordVec (x 3)) (coordVec (x 0)) *
    (r 2 * r 1 * vecDet (coordVec (x 2)) (coordVec (x 1))) = (r 0 * r 1 * r 2 * r 3) *
      (vecDet (coordVec (x 3)) (coordVec (x 0)) * vecDet (coordVec (x 2)) (coordVec (x 1))) by ring,
    show r 3 * r 1 * vecDet (coordVec (x 3)) (coordVec (x 1)) *
    (r 2 * r 0 * vecDet (coordVec (x 2)) (coordVec (x 0))) = (r 0 * r 1 * r 2 * r 3) *
      (vecDet (coordVec (x 3)) (coordVec (x 1)) * vecDet (coordVec (x 2)) (coordVec (x 0))) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3)]

/-- Cayley–Hamilton. -/
theorem mulVec_mulVec (A : SL(2, ℂ)) (v : Fin 2 → ℂ) :
    A.1 *ᵥ (A.1 *ᵥ v) = A.1.trace • (A.1 *ᵥ v) - v := by
  have h := A.2
  rw [det_fin_two] at h
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, trace_fin_two]
  · linear_combination (-v 0) * h
  · linear_combination (-v 1) * h

/-- Vectors of two distinct points are independent. -/
theorem vecDet_ne_zero {p q : OnePoint ℂ} (h : p ≠ q) {v w : Fin 2 → ℂ}
    (hv : ∃ r : ℂ, r ≠ 0 ∧ v = r • coordVec p) (hw : ∃ r : ℂ, r ≠ 0 ∧ w = r • coordVec q) :
    vecDet v w ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hv
  obtain ⟨s, hs, rfl⟩ := hw
  have e : vecDet (r • coordVec p) (s • coordVec q) = r * s * PreBloch.det p q := by
    rw [det_eq]
    simp [vecDet]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero hr hs) (det_ne_zero h)

/-- A matrix carries vectors of a point to vectors of the image. -/
theorem exists_mulVec_eq (A : SL(2, ℂ)) {p : OnePoint ℂ} {v : Fin 2 → ℂ}
    (hv : ∃ r : ℂ, r ≠ 0 ∧ v = r • coordVec p) :
    ∃ r : ℂ, r ≠ 0 ∧ A.1 *ᵥ v = r • coordVec (moebiusAtInfinity A p) := by
  obtain ⟨r, hr, rfl⟩ := hv
  obtain ⟨s, hs, h⟩ := exists_mulVec_coordVec A p
  exact ⟨r * s, mul_ne_zero hr hs, by rw [mulVec_smul, h, smul_smul]⟩

variable {A : SL(2, ℂ)} {x : ℕ → OnePoint ℂ}

/-- The cross-ratio of four successive points of an orbit depends on the trace alone. -/
theorem crossRatio_orbit (hx : ∀ j, x (j + 1) = moebiusAtInfinity A (x j)) (h : x 1 ≠ x 0) :
    PreBloch.crossRatio (x 0) (x 1) (x 2) (x 3) = (A.1.trace ^ 2 - 1) / A.1.trace ^ 2 := by
  set v := coordVec (x 0)
  set w := A.1 *ᵥ v
  have h0 : ∃ r : ℂ, r ≠ 0 ∧ v = r • coordVec (x 0) := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have h1 := exists_mulVec_eq A h0
  rw [← hx] at h1
  have h2 := exists_mulVec_eq A h1
  rw [← hx] at h2
  have h3 := exists_mulVec_eq A h2
  rw [← hx] at h3
  have hD : vecDet w v ≠ 0 := vecDet_ne_zero h h1 h0
  have e : A.1 *ᵥ w = A.1.trace • w - v := mulVec_mulVec A v
  have e' : A.1 *ᵥ (A.1 *ᵥ w) = A.1.trace • (A.1 *ᵥ w) - w := mulVec_mulVec A w
  refine (crossRatio_eq_vecDet (x := ![x 0, x 1, x 2, x 3])
    (v := ![v, w, A.1 *ᵥ w, A.1 *ᵥ (A.1 *ᵥ w)]) fun i => by fin_cases i <;> assumption).trans ?_
  simp only [Matrix.cons_val]
  rw [e', e]
  generalize A.1.trace = t
  have e1 : vecDet (t • (t • w - v) - w) v = (t ^ 2 - 1) * vecDet w v := by simp [vecDet]; ring
  have e2 : vecDet (t • w - v) w = vecDet w v := by simp [vecDet]; ring
  have e3 : vecDet (t • (t • w - v) - w) w = t * vecDet w v := by simp [vecDet]; ring
  have e4 : vecDet (t • w - v) v = t * vecDet w v := by simp [vecDet]; ring
  rw [e1, e2, e3, e4]
  by_cases ht : t = 0
  · simp [ht]
  field_simp

/-- Three successive points of an orbit and a fixed point. -/
theorem crossRatio_fixed (hx : ∀ j, x (j + 1) = moebiusAtInfinity A (x j)) (h : x 1 ≠ x 0)
    {q : OnePoint ℂ} (hq : moebiusAtInfinity A q = q) :
    (PreBloch.crossRatio (x 1) (x 0) (x 2) q - 2) ^ 2 =
      (A.1.trace ^ 2 - 4) * (PreBloch.crossRatio (x 1) (x 0) (x 2) q - 1) := by
  have hqx : q ≠ x 0 := fun e => h (by rw [hx, ← e, hq])
  set v := coordVec (x 0)
  set w := A.1 *ᵥ v
  have h0 : ∃ r : ℂ, r ≠ 0 ∧ v = r • coordVec (x 0) := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have h1 := exists_mulVec_eq A h0
  rw [← hx] at h1
  have h2 := exists_mulVec_eq A h1
  rw [← hx] at h2
  obtain ⟨r, hr, h3⟩ := exists_mulVec_coordVec A q
  rw [hq] at h3
  have h4 : ∃ r : ℂ, r ≠ 0 ∧ coordVec q = r • coordVec q := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have hD : vecDet w v ≠ 0 := vecDet_ne_zero h h1 h0
  have hD' := vecDet_ne_zero hqx h4 h0
  have e : A.1 *ᵥ w = A.1.trace • w - v := mulVec_mulVec A v
  have e1 : r * vecDet (coordVec q) w = vecDet (coordVec q) v := by
    have hA := A.2
    rw [det_fin_two] at hA
    have h5 : r * vecDet (coordVec q) w = vecDet (A.1 *ᵥ coordVec q) w := by
      rw [h3]
      simp [vecDet]
      ring
    rw [h5]
    simp only [vecDet, w, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (coordVec q 0 * v 1 - coordVec q 1 * v 0) * hA
  have e2 : r ^ 2 - A.1.trace * r + 1 = 0 := by
    have h5 := mulVec_mulVec A (coordVec q)
    rw [h3, mulVec_smul, h3] at h5
    have h6 : (r ^ 2 - A.1.trace * r + 1) * vecDet (coordVec q) v = 0 := by
      have h7 := congrArg (fun u => vecDet u v) h5
      simp only [vecDet, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h7 ⊢
      linear_combination h7
    exact (mul_eq_zero.1 h6).resolve_right hD'
  have e3 : vecDet (A.1.trace • w - v) v = A.1.trace * vecDet w v := by simp [vecDet]; ring
  have e4 : vecDet (A.1.trace • w - v) w = vecDet w v := by simp [vecDet]; ring
  have hs : PreBloch.crossRatio (x 1) (x 0) (x 2) q = A.1.trace / r := by
    refine (crossRatio_eq_vecDet (x := ![x 1, x 0, x 2, q]) (v := ![w, v, A.1 *ᵥ w, coordVec q])
      fun i => by fin_cases i <;> assumption).trans ?_
    simp only [Matrix.cons_val, e]
    rw [e3, e4, div_eq_div_iff (mul_ne_zero hD' hD) hr, ← e1]
    ring
  have e5 : A.1.trace = (r ^ 2 + 1) / r := by
    rw [eq_div_iff hr]
    linear_combination -e2
  rw [hs, e5]
  field_simp
  ring

/-- Three successive points of a parabolic orbit and the fixed point. -/
theorem crossRatio_parabolic (hx : ∀ j, x (j + 1) = moebiusAtInfinity A (x j)) (h : x 1 ≠ x 0)
    (ht : A.1.trace ^ 2 = 4) {q : OnePoint ℂ} (hq : moebiusAtInfinity A q = q) :
    PreBloch.crossRatio (x 1) (x 0) (x 2) q = 2 := by
  have h1 := crossRatio_fixed hx h hq
  rw [ht, sub_self, zero_mul] at h1
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

section Limit

variable {T : Type*} {l : Filter T} {o p i a b c d : T → OnePoint ℂ} {α β γ δ : ℂ}

/-- The limit of the cross-ratio of four moving points. -/
theorem HasCoordinate.tendsto_crossRatio (h : ∀ᶠ t in l, IsFrame (o t) (p t) (i t))
    (ha : HasCoordinate l o p i a α) (hb : HasCoordinate l o p i b β)
    (hc : HasCoordinate l o p i c γ) (hd : HasCoordinate l o p i d δ) (h1 : δ ≠ β) (h2 : γ ≠ α) :
    Tendsto (fun t => PreBloch.crossRatio (a t) (b t) (c t) (d t)) l
      (𝓝 (PreBloch.crossRatio α β γ δ)) := by
  rw [crossRatio_coe]
  refine (((hd.2.sub ha.2).mul (hc.2.sub hb.2)).div ((hd.2.sub hb.2).mul (hc.2.sub ha.2))
    (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2))).congr' ?_
  filter_upwards [h, ha.1, hb.1, hc.1, hd.1] with t ht h3 h4 h5 h6
  exact (ht.crossRatio_eq h3 h4 h5 h6).symm

/-- **The coordinate of a parabolic fixed point.**  If successive points of the orbits of moving
isometries tend to those of a parabolic orbit, fixed points of these isometries tend to the
parabolic fixed point. -/
theorem HasCoordinate.of_orbit (h : ∀ᶠ t in l, IsFrame (o t) (p t) (i t))
    {B : T → SL(2, ℂ)} {k : SL(2, ℂ)} {q : T → OnePoint ℂ}
    (hq : ∀ t, moebiusAtInfinity (B t) (q t) = q t) (hk : k.1.IsParabolic)
    {f : ℂ} (hf : moebiusAtInfinity k f = f) {y : ℕ → T → OnePoint ℂ}
    (hy : ∀ j t, y (j + 1) t = moebiusAtInfinity (B t) (y j t)) {ζ : ℕ → ℂ}
    (hζ : ∀ j, (ζ (j + 1) : OnePoint ℂ) = moebiusAtInfinity k (ζ j)) (hζf : ζ 0 ≠ f)
    (hyζ : ∀ j, HasCoordinate l o p i (y j) (ζ j)) : HasCoordinate l o p i q f := by
  have hfix : ∀ z : ℂ, moebiusAtInfinity k z = z → z = f := fun z hz => by
    have h1 := (Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff (g := k.toGL) hk).1 hz
    have h2 := (Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff (g := k.toGL) hk).1 hf
    exact OnePoint.coe_injective (h1.trans h2.symm)
  have htr : k.1.trace ^ 2 = 4 := by
    have h1 := hk.2
    rw [discr_fin_two, k.2] at h1
    linear_combination h1
  have hne : ∀ j, ζ j ≠ f ∧ ζ (j + 1) ≠ ζ j := fun j => by
    have h1 : ζ j ≠ f := by
      induction j with
      | zero => exact hζf
      | succ j ih =>
        intro e
        refine ih (OnePoint.coe_injective (MulAction.injective k.toGL ?_))
        exact (hζ j).symm.trans ((congrArg _ e).trans hf.symm)
    exact ⟨h1, fun e => h1 (hfix _ (by rw [← hζ, e]))⟩
  have h34 := crossRatio_orbit (A := k) (x := fun j => (ζ j : OnePoint ℂ)) hζ
    fun e => (hne 0).2 (OnePoint.coe_injective e)
  have hpar := crossRatio_parabolic (A := k) (x := fun j => (ζ j : OnePoint ℂ)) hζ
    (fun e => (hne 0).2 (OnePoint.coe_injective e)) htr hf
  rw [htr] at h34
  have h34' : PreBloch.crossRatio (ζ 0) (ζ 1) (ζ 2) (ζ 3) ≠ 0 := by
    rw [h34]
    norm_num
  rw [crossRatio_coe] at h34'
  obtain ⟨h31, h20⟩ := mul_ne_zero_iff.1 (div_ne_zero_iff.1 h34').2
  have hy1 : ∀ᶠ t in l, y 1 t ≠ y 0 t :=
    (((hyζ 1).2.sub (hyζ 0).2).eventually_ne (sub_ne_zero.2 (hne 0).2)).mono fun t ht e =>
      ht (by rw [e, sub_self])
  have hB : Tendsto (fun t => (B t).1.trace ^ 2) l (𝓝 4) := by
    have h1 := HasCoordinate.tendsto_crossRatio h (hyζ 0) (hyζ 1) (hyζ 2) (hyζ 3)
      (sub_ne_zero.1 h31) (sub_ne_zero.1 h20)
    rw [h34] at h1
    have h2 := ((tendsto_const_nhds (x := (1 : ℂ))).sub h1).inv₀ (by norm_num)
    rw [show ((1 : ℂ) - (4 - 1) / 4)⁻¹ = 4 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [hy1, h1.eventually_ne (b₂ := 0) (by norm_num)] with t ht h0
    rw [crossRatio_orbit (A := B t) (x := fun j => y j t) (fun j => hy j t) ht] at h0 ⊢
    have h3 : (B t).1.trace ^ 2 ≠ 0 := fun e => h0 (by rw [e, div_zero])
    rw [one_sub_div h3, sub_sub_cancel, one_div, inv_inv]
  have hs : Tendsto (fun t => PreBloch.crossRatio (y 1 t) (y 0 t) (y 2 t) (q t)) l (𝓝 2) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [Metric.tendsto_nhds.1 hB (δ ^ 2 / (δ + 1)) (by positivity), hy1] with t ht h1
    have e := congrArg norm
      (crossRatio_fixed (A := B t) (x := fun j => y j t) (fun j => hy j t) h1 (hq t))
    rw [norm_pow, norm_mul] at e
    rw [dist_eq_norm] at ht ⊢
    set s := PreBloch.crossRatio (y 1 t) (y 0 t) (y 2 t) (q t)
    have e1 : ‖s - 1‖ ≤ ‖s - 2‖ + 1 := by
      have h2 := norm_add_le (s - 2) 1
      rwa [norm_one, show s - 2 + 1 = s - 1 by ring] at h2
    by_contra hn
    rw [not_lt] at hn
    rw [lt_div_iff₀ (by positivity)] at ht
    have e2 : ‖s - 2‖ ^ 2 * (δ + 1) ≤ ‖(B t).1.trace ^ 2 - 4‖ * (δ + 1) * (‖s - 2‖ + 1) := by
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left e1
        (mul_nonneg (norm_nonneg ((B t).1.trace ^ 2 - 4)) (by positivity : 0 ≤ δ + 1))]
    have e3 := mul_lt_mul_of_pos_right ht (by positivity : 0 < ‖s - 2‖ + 1)
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (by positivity : 0 ≤ ‖s - 2‖ * δ),
      mul_nonneg (sub_nonneg.2 hn) (by positivity : 0 ≤ ‖s - 2‖ + δ)]
  rw [crossRatio_coe] at hpar
  have h21 := sub_ne_zero.2 (hne 1).2
  have h0f := sub_ne_zero.2 (hne 0).1.symm
  rw [div_eq_iff (mul_ne_zero h0f h21)] at hpar
  have h2r : (2 : ℂ) - (ζ 2 - ζ 0) / (ζ 2 - ζ 1) ≠ 0 := fun e => by
    rw [sub_eq_zero, eq_div_iff h21] at e
    rw [← e] at hpar
    refine (hne 0).2 (sub_eq_zero.1 (mul_right_cancel₀ h21 ?_))
    linear_combination -hpar / 2
  have key := HasCoordinate.of_triangle h (hyζ 0) (hyζ 1) (hyζ 2) (hne 1).2 hs two_ne_zero
    (sub_ne_zero.1 h2r)
  convert key using 1
  rw [eq_div_iff h2r]
  field_simp
  linear_combination -hpar

end Limit

end KashaevVolumeConjecture.VolumeRigidity
