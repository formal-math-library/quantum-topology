import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscBox
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscSlab
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Planes through a parallel copy of a meridian disc

A band round the curve of a meridian disc is, on one side and at one height of the collar, an
annulus. Its inner circle bounds a copy of the disc pushed off to that side, so the annulus is
part of a plane thickened in the handlebody which stays below the heights above it.

## Main results

* `Canon.DiscPlane.exists_discCap`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein.LineKink (Space)
open Skein (boxMap)

namespace DiscCap

/-- A smooth radius which is nowhere less than the distance to the origin and equals it from `1/4`
on. -/
def capRadius (w : ℂ) : ℝ :=
  1 / 4 + Real.smoothTransition (8 * ‖w‖ - 1) * (‖w‖ - 1 / 4)

lemma capRadius_eq {w : ℂ} (hw : 1 / 4 ≤ ‖w‖) : capRadius w = ‖w‖ := by
  rw [capRadius, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma norm_le_capRadius (w : ℂ) : ‖w‖ ≤ capRadius w := by
  rcases le_or_gt (1 / 4) ‖w‖ with h | h
  · rw [capRadius_eq h]
  · have h1 := Real.smoothTransition.le_one (8 * ‖w‖ - 1)
    rw [capRadius]
    nlinarith

lemma capRadius_ge (w : ℂ) : 1 / 8 ≤ capRadius w := by
  rcases le_or_gt ‖w‖ (1 / 8) with h | h
  · rw [capRadius, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · exact h.le.trans (norm_le_capRadius w)

lemma capRadius_le (w : ℂ) : capRadius w ≤ max (1 / 4) ‖w‖ := by
  have h0 := Real.smoothTransition.nonneg (8 * ‖w‖ - 1)
  have h1 := Real.smoothTransition.le_one (8 * ‖w‖ - 1)
  rw [capRadius]
  rcases le_or_gt (1 / 4) ‖w‖ with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

lemma capRadius_pos (w : ℂ) : 0 < capRadius w := one_div_pos.2 (by norm_num : (0 : ℝ) < 8)
  |>.trans_le (capRadius_ge w)

lemma contDiff_capRadius : ContDiff ℝ ∞ capRadius := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · refine (contDiffAt_const (c := (1 / 4 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
      ((isOpen_Iio (a := (1 / 8 : ℝ))).mem_nhds (by simp [hw]))] with u hu
    have : ‖u‖ < 1 / 8 := hu
    rw [capRadius, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · have hn := contDiffAt_norm ℝ hw (n := ∞)
    exact contDiffAt_const.add ((Real.smoothTransition.contDiff.contDiffAt.comp w
      ((contDiffAt_const.mul hn).sub contDiffAt_const)).mul (hn.sub contDiffAt_const))

/-- The logarithm of `capRadius`. -/
def capLog (w : ℂ) : ℝ := Real.log (capRadius w)

lemma contDiff_capLog : ContDiff ℝ ∞ capLog :=
  contDiff_capRadius.log fun w => (capRadius_pos w).ne'

lemma abs_capLog_le {w : ℂ} (hw : ‖w‖ ≤ 19) : |capLog w| ≤ 3 := by
  have h3 : (19 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have := Real.exp_one_gt_d9
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this.le 3)
  rw [capLog, abs_le, Real.le_log_iff_exp_le (capRadius_pos w),
    Real.log_le_iff_le_exp (capRadius_pos w)]
  constructor
  · rw [Real.exp_neg]
    exact le_trans (inv_anti₀ (by norm_num) h3) (le_trans (by norm_num) (capRadius_ge w))
  · exact (capRadius_le w).trans (max_le (by linarith) (hw.trans h3))

/-- The thickened plane: far from the origin the cylinder of radius `R`, capped at the low end. -/
def capPoint (R κ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (R • Real.exp (p.2 - capLog p.1) • p.1,
    κ * Real.exp (capLog p.1 - p.2 + capLog (Real.exp (p.2 - capLog p.1) • p.1)))

/-- The inverse of `capPoint`. -/
def capBack (R κ : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (Real.exp (Real.log (q.2 / κ) - capLog (R⁻¹ • q.1)) • R⁻¹ • q.1,
    capLog (Real.exp (Real.log (q.2 / κ) - capLog (R⁻¹ • q.1)) • R⁻¹ • q.1) -
      (Real.log (q.2 / κ) - capLog (R⁻¹ • q.1)))

variable {R κ : ℝ}

lemma capBack_capPoint (hR : R ≠ 0) (hκ : κ ≠ 0) (p : ℂ × ℝ) :
    capBack R κ (capPoint R κ p) = p := by
  obtain ⟨w, z⟩ := p
  simp only [capBack, capPoint]
  rw [inv_smul_smul₀ hR, mul_div_cancel_left₀ _ hκ, Real.log_exp, add_sub_cancel_right,
    smul_smul, ← Real.exp_add, show capLog w - z + (z - capLog w) = 0 by ring, Real.exp_zero,
    one_smul, sub_sub_cancel]

lemma contDiff_capPoint (R κ : ℝ) : ContDiff ℝ ∞ (capPoint R κ) := by
  have hl := contDiff_capLog.comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ))
  have hv := (Real.contDiff_exp.comp (contDiff_snd.sub hl)).smul
    (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ))
  exact (hv.const_smul R).prodMk (contDiff_const.mul (Real.contDiff_exp.comp
    ((hl.sub contDiff_snd).add (contDiff_capLog.comp hv))))

lemma bijective_fderiv_capPoint (hR : R ≠ 0) (hκ : 0 < κ) (p : ℂ × ℝ) :
    Bijective (fderiv ℝ (capPoint R κ) p) := by
  have hb : DifferentiableAt ℝ (capBack R κ) (capPoint R κ p) := by
    have hq : (capPoint R κ p).2 / κ ≠ 0 :=
      (div_pos (mul_pos hκ (Real.exp_pos _)) hκ).ne'
    have hl : DifferentiableAt ℝ (fun q : ℂ × ℝ => Real.log (q.2 / κ)) (capPoint R κ p) :=
      DifferentiableAt.log (by fun_prop) hq
    have hv : DifferentiableAt ℝ (fun q : ℂ × ℝ => R⁻¹ • q.1) (capPoint R κ p) :=
      differentiableAt_fst.const_smul R⁻¹
    have hc := ((contDiff_capLog.differentiable (by simp)).differentiableAt).comp _ hv
    have hw := (hl.sub hc).exp.smul hv
    exact hw.prodMk ((((contDiff_capLog.differentiable (by simp)).differentiableAt).comp _ hw).sub
      (hl.sub hc))
  have h := (hb.hasFDerivAt.comp p
    ((contDiff_capPoint R κ).differentiable (by simp) p).hasFDerivAt).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq
      (Eventually.of_forall (capBack_capPoint hR hκ.ne')))
  have hinj : Injective (fderiv ℝ (capPoint R κ) p) := Injective.of_comp
    (f := fderiv ℝ (capBack R κ) (capPoint R κ p)) (by
      rw [← ContinuousLinearMap.coe_comp, h]
      exact injective_id)
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (capPoint R κ) p).toLinearMap) hinj⟩

lemma norm_capPoint_fst_le (hR : 0 < R) (w : ℂ) (z : ℝ) :
    ‖(capPoint R κ (w, z)).1‖ ≤ R * Real.exp z := by
  rw [capPoint, norm_smul, norm_smul, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_sub, capLog,
    Real.exp_log (capRadius_pos w)]
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (capRadius_pos w)]
  exact mul_le_mul_of_nonneg_left (norm_le_capRadius w) (Real.exp_pos z).le

lemma capPoint_snd_mem (hκ : 0 < κ) {w : ℂ} {z : ℝ} (hw : ‖w‖ ≤ 19) (hz : |z| ≤ 1) :
    (capPoint R κ (w, z)).2 ∈ Icc 0 (κ * Real.exp 7) := by
  refine ⟨(mul_pos hκ (Real.exp_pos _)).le, mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hκ.le⟩
  have h1 := abs_capLog_le hw
  have h2 : ‖Real.exp (z - capLog w) • w‖ ≤ 19 := by
    have h := norm_capPoint_fst_le (κ := κ) one_pos w z
    rw [capPoint, one_smul, one_mul] at h
    have e1 : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.2 (abs_le.1 hz).2
    have e2 := Real.exp_one_lt_d9
    norm_num at e2
    linarith
  linarith [abs_le.1 h1, abs_le.1 (abs_capLog_le h2), abs_le.1 hz]

lemma capPoint_of_norm {w : ℂ} {r z : ℝ} (hr : 1 ≤ r) (hw : ‖w‖ = r) (hz : |z| ≤ 1) :
    capPoint R κ (w, z) = ((R * Real.exp z / r) • w, κ * r) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hl : capLog w = Real.log r := by rw [capLog, capRadius_eq (by linarith), hw]
  have hv : ‖Real.exp (z - capLog w) • w‖ = Real.exp z := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hl, Real.exp_sub, Real.exp_log hr0,
      hw, div_mul_cancel₀ _ hr0.ne']
  have h4 : 1 / 4 ≤ Real.exp z := by
    have e1 : Real.exp (-1) ≤ Real.exp z := Real.exp_le_exp.2 (abs_le.1 hz).1
    rw [Real.exp_neg] at e1
    have e2 := Real.exp_one_lt_d9
    norm_num at e2
    have e3 : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
    linarith
  have hl2 : capLog (Real.exp (z - capLog w) • w) = z := by
    rw [capLog, capRadius_eq (hv.symm ▸ h4), hv, Real.log_exp]
  simp only [capPoint, hl2]
  rw [hl, sub_add_cancel, Real.exp_log hr0, smul_smul, Real.exp_sub, Real.exp_log hr0,
    mul_div_assoc]

/-- Space as the product of the plane and the downward line. -/
def spaceSplit : Space ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I, -q 2)
      invFun := fun x => !₂[x.1.re, x.1.im, -x.2]
      map_add' := fun a b => by ext <;> simp <;> ring
      map_smul' := fun a b => by ext <;> simp [mul_assoc]
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext <;> simp }

lemma spaceSplit_apply (q : Space) :
    spaceSplit q = ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I, -q 2) := rfl

lemma mem_modelBox {a b c : ℝ} (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1) :
    !₂[a, b, c] ∈ Skein.modelBox := fun i => by
  fin_cases i
  exacts [ha, hb, hc]

/-- The window of space carried by `capPoint`, with the third axis turned to the second. -/
def capWindow (R κ δ : ℝ) (p : Space) : ℂ × ℝ :=
  capPoint R κ (spaceSplit (boxMap 4 δ (tiltAxes p)))

lemma capWindow_bounds {δ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hδ : δ ≠ 0) (hδ' : |δ| ≤ 1 / 3)
    (p : Space) :
    ‖(capWindow R κ δ p).1‖ ≤ R * Real.exp (3 * |δ|) ∧
      (capWindow R κ δ p).2 ∈ Icc 0 (κ * Real.exp 7) := by
  obtain ⟨h0, h1, h2⟩ := Skein.abs_boxMap_lt (by norm_num : (4 : ℝ) ≠ 0) hδ (tiltAxes p)
  set q := boxMap 4 δ (tiltAxes p)
  have hz : |-q 2| ≤ 3 * |δ| := by rw [abs_neg]; exact h2.le
  refine ⟨?_, ?_⟩
  · exact (norm_capPoint_fst_le hR _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ((le_abs_self _).trans hz)) hR.le)
  · refine capPoint_snd_mem hκ ?_ (hz.trans (by linarith))
    rw [Complex.norm_add_mul_I]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    norm_num at h0 h1
    nlinarith [abs_lt.1 h0, abs_lt.1 h1]

lemma contDiff_capWindow (R κ δ : ℝ) : ContDiff ℝ ∞ (capWindow R κ δ) :=
  (contDiff_capPoint R κ).comp (spaceSplit.contDiff.comp
    ((Skein.contDiff_boxMap 4 δ).comp tiltAxes.contDiff))

lemma injective_capWindow {δ : ℝ} (hR : R ≠ 0) (hκ : κ ≠ 0) (hδ : δ ≠ 0) :
    Injective (capWindow R κ δ) :=
  ((LeftInverse.injective (capBack_capPoint hR hκ)).comp spaceSplit.injective).comp
    ((Skein.injective_boxMap (by norm_num) hδ).comp injective_tiltAxes)

lemma bijective_fderiv_capWindow {δ : ℝ} (hR : R ≠ 0) (hκ : 0 < κ) (hδ : δ ≠ 0) (p : Space) :
    Bijective (fderiv ℝ (capWindow R κ δ) p) := by
  set q := spaceSplit (boxMap 4 δ (tiltAxes p))
  have h : HasFDerivAt (capWindow R κ δ) ((fderiv ℝ (capPoint R κ) q).comp
      ((spaceSplit : Space →L[ℝ] ℂ × ℝ).comp
        ((fderiv ℝ (boxMap 4 δ) (tiltAxes p)).comp tiltAxes))) p :=
    ((contDiff_capPoint R κ).differentiable (by simp) q).hasFDerivAt.comp p
      (spaceSplit.hasFDerivAt.comp p
        (((Skein.contDiff_boxMap 4 δ).differentiable (by simp) _).hasFDerivAt.comp p
          tiltAxes.hasFDerivAt))
  rw [h.fderiv]
  refine (bijective_fderiv_capPoint hR hκ q).comp (spaceSplit.bijective.comp
    ((Skein.bijective_fderiv_boxMap (by norm_num) hδ _).comp ?_))
  exact ⟨injective_tiltAxes,
    LinearMap.surjective_of_injective (f := tiltAxes.toLinearMap) injective_tiltAxes⟩

/-- On the annulus the window is the cylinder, with the radius exponential in the third
coordinate and the second coordinate linear in the radius of the annulus. -/
lemma capWindow_annulus {δ ν r t z : ℝ} (hδ : |δ| ≤ 1) (hν : |ν| = 1) (hr : 1 < r) (hr' : r < 4)
    (hz : |z| < 1) (hs : R = Real.exp (2 * π * (Real.log R / (2 * π)))) :
    capWindow R κ δ (boxMap 1 ν (tiltAxes !₂[r * Real.cos (2 * π * t) / 4,
        r * Real.sin (2 * π * t) / 4, z])) =
      (polarExp (Real.log R / (2 * π) + δ / (2 * π) * z) (-ν * t), κ * r) := by
  have hπ := Real.pi_ne_zero
  have hc : |r * Real.cos (2 * π * t) / 4| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos (one_pos.trans hr)]
    norm_num
    nlinarith [Real.abs_cos_le_one (2 * π * t)]
  have hsn : |r * Real.sin (2 * π * t) / 4| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos (one_pos.trans hr)]
    norm_num
    nlinarith [Real.abs_sin_le_one (2 * π * t)]
  have ht : tiltAxes !₂[r * Real.cos (2 * π * t) / 4, r * Real.sin (2 * π * t) / 4, z] =
      !₂[r * Real.cos (2 * π * t) / 4, z, -(r * Real.sin (2 * π * t) / 4)] := by
    ext i; fin_cases i <;> simp [tiltAxes]
  rw [ht, Skein.boxMap_of_mem (mem_modelBox hc hz (by rwa [abs_neg]))]
  have hk : tiltAxes !₂[1 * (r * Real.cos (2 * π * t) / 4), 1 * z,
      ν * -(r * Real.sin (2 * π * t) / 4)] =
      !₂[r * Real.cos (2 * π * t) / 4, -(ν * (r * Real.sin (2 * π * t) / 4)), -z] := by
    ext i; fin_cases i <;> simp [tiltAxes]
  simp only [Matrix.cons_val, Fin.isValue] at hk ⊢
  rw [capWindow, hk, Skein.boxMap_of_mem
    (mem_modelBox hc (by rwa [abs_neg, abs_mul, hν, one_mul]) (by rwa [abs_neg]))]
  have hsplit : spaceSplit !₂[4 * (r * Real.cos (2 * π * t) / 4),
      4 * -(ν * (r * Real.sin (2 * π * t) / 4)), δ * -z] =
      (r • polarExp 0 (-ν * t), δ * z) := by
    have hcs : Real.cos (2 * π * (-ν * t)) = Real.cos (2 * π * t) ∧
        Real.sin (2 * π * (-ν * t)) = -ν * Real.sin (2 * π * t) := by
      rcases (abs_eq zero_le_one).1 hν with rfl | rfl <;> simp
    rw [spaceSplit_apply, polarExp]
    refine Prod.ext ?_ (by simp)
    have e : (2 * π : ℂ) * ((0 : ℝ) + ((-ν * t : ℝ) : ℂ) * Complex.I) =
        ((2 * π * (-ν * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcs.1, hcs.2]
    apply Complex.ext <;> simp <;> ring
  simp only [Matrix.cons_val, Fin.isValue] at hsplit ⊢
  rw [hsplit, capPoint_of_norm hr.le ?_ ?_]
  · refine Prod.ext ?_ rfl
    show (R * Real.exp (δ * z) / r) • r • polarExp 0 (-ν * t) = _
    rw [smul_smul, div_mul_cancel₀ _ (one_pos.trans hr).ne']
    nth_rewrite 1 [hs]
    rw [← Real.exp_add, polarExp, polarExp, Complex.real_smul, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  · rw [norm_smul, norm_polarExp, Real.norm_of_nonneg (by linarith), mul_zero, Real.exp_zero,
      mul_one]
  · rw [abs_mul]
    nlinarith [abs_nonneg δ, abs_nonneg z]

end DiscCap

open DiscCap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}
  {hc : IsBoundaryCollar oP oU c} {γ : SimpleClosedCurve I F} {d : openUnitDisc → U}

/-- The parts of a meridian disc below the circle of height `σ₁` avoid the parts of the collar
above greater heights. -/
lemma DiscPlane.toFun_notMem_upper (D : DiscPlane hc γ d) {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (2 * π * σ₁)) (x : F) {k : openUnitInterval}
    (hk : (D.height σ₁ : ℝ) < k) : D.toFun z ≠ c (x, k) := fun h => by
  have hm : StrictMono fun u => (D.height u : ℝ) := strictMono_of_deriv_pos D.deriv_height_pos
  have h0 : D.height 0 < k := lt_of_le_of_lt (show (D.height 0 : ℝ) ≤ D.height σ₁ from
    hm.monotone hσ₁) hk
  obtain ⟨s, rfl⟩ := D.mem_range_of_lt (x, k) h0 (by
    rw [← D.range_eq, ← h]; exact mem_range_self z)
  obtain ⟨σ, hσ, rfl⟩ := D.exists_height k h0
  have e := D.injective (h.trans (D.apply_polarExp σ s hσ.le).symm)
  rw [e, norm_polarExp, Real.exp_le_exp] at hz
  have : σ ≤ σ₁ := le_of_mul_le_mul_left hz (by positivity)
  exact absurd hk (not_lt.2 (hm.monotone this))

/-- **Caps.** On one side of the curve of a meridian disc, at a height `h` above the disc, the
annulus of a band is part of a positively thickened plane which misses the collar above the
heights near `h`; where it meets the collar at heights from `h` on it lies over the band, at the
distance of its point from the axis. -/
theorem DiscPlane.exists_discCap [CompactSpace F] (D : DiscPlane hc γ d) {b : ℝ × ℝ → F}
    (hb : IsAnnularBand I b) (hcore : ∀ t, b (t, 0) = γ t) {h : openUnitInterval}
    (hh : D.height 0 < h) {η : ℝ} (hη : 0 < η) :
    ∃ (sg ρ : ℝ) (τ : ℝ → openUnitInterval) (Ψ : Space → U), (sg = 1 ∨ sg = -1) ∧
      0 < ρ ∧ 4 * ρ < 1 ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ τ ∧ (∀ z, 0 < deriv (fun u => (τ u : ℝ)) z) ∧
      (∀ z, |z| ≤ 1 → |(τ z : ℝ) - h| < η) ∧ τ 0 = h ∧ Skein.IsPositiveEmbedding oU Ψ ∧
      (∀ r t z, 1 < r → r < 4 → |z| < 1 →
        Ψ !₂[r * Real.cos (2 * π * t), r * Real.sin (2 * π * t), z] =
          c (b (sg * t, ρ * r), τ z)) ∧
      (∀ (p : Space) (x : F) (k : openUnitInterval), p 0 ^ 2 + p 1 ^ 2 < 16 → |p 2| < 1 → h ≤ k →
        Ψ p = c (x, k) → ∃ t r, 0 ≤ r ∧ r ^ 2 = p 0 ^ 2 + p 1 ^ 2 ∧ x = b (t, ρ * r)) ∧
      Disjoint (Ψ '' {p | p 0 ^ 2 + p 1 ^ 2 < 16 ∧ |p 2| < 1})
        (c '' (univ ×ˢ {k : openUnitInterval | (h : ℝ) + η ≤ k})) := by
  have hπ := Real.pi_pos
  have hmono : StrictMono fun u => (D.height u : ℝ) := strictMono_of_deriv_pos D.deriv_height_pos
  obtain ⟨σh, hσh, rfl⟩ := D.exists_height h hh
  set σ₁ := max (σh / 2) (σh - 1 / (2 * π))
  have hσ₁ : 0 < σ₁ := lt_max_of_lt_left (half_pos hσh)
  have hσ₁' : σ₁ < σh := max_lt (half_lt_self hσh) (sub_lt_self _ (by positivity))
  obtain ⟨G, ε, O, hε, -, hKO, hG, hGinj, hGbij, hGU, hG0, hGc⟩ :=
    D.exists_slab hb hcore (σ₂ := σh + 1 / (2 * π)) hσ₁
  obtain ⟨δ₀, hδ₀, hδh⟩ := Metric.continuous_iff.1 D.contDiff_height.continuous σh η hη
  set δ := min (1 / 3) (min δ₀ (σh - σ₁))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδ₀ (sub_pos.2 hσ₁'))
  have hδ1 : δ ≤ 1 / 3 := min_le_left _ _
  have hδa : |δ| ≤ 1 / 3 := by rwa [abs_of_pos hδ]
  have hd : ∀ z, |z| ≤ 1 → |δ / (2 * π) * z| < min δ₀ (σh - σ₁) := fun z hz => by
    have h2 : 1 < 2 * π := by linarith [Real.pi_gt_three]
    rw [abs_mul, abs_div, abs_of_pos hδ, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    calc δ / (2 * π) * |z| ≤ δ / (2 * π) := mul_le_of_le_one_right (by positivity) hz
      _ < δ := div_lt_self hδ h2
      _ ≤ _ := min_le_right _ _
  set R := Real.exp (2 * π * σh)
  have hR : 0 < R := Real.exp_pos _
  have hlR : Real.log R / (2 * π) = σh := by
    rw [Real.log_exp]; field_simp
  -- a compact part of the slab, and above which height it stays outside the collar
  set Q : Set (ℂ × ℝ) := Metric.closedBall 0 (Real.exp (2 * π * (σh + 1 / (2 * π)))) ×ˢ Icc (-ε) ε
  have hQ : IsCompact (Subtype.val ⁻¹' (G '' Q) : Set U) := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset]
    · exact ((isCompact_closedBall _ _).prod isCompact_Icc).image hG.continuous
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨_, hGU (hKO hq)⟩, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hc.exists_disjoint _ hQ
  have hIcc : IsCompact (Icc (D.height σh) t₁) := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert isCompact_Icc (a := (D.height σh : ℝ)) (b := (t₁ : ℝ)) using 1
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, (D.height σh).2.1.trans_le hx.1, hx.2.trans_lt t₁.2.2⟩, hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  set B : Set Space := Subtype.val '' (c '' (univ ×ˢ Icc (D.height σh) t₁))
  have hB : IsClosed B :=
    ((((isCompact_univ.prod hIcc).image hc.contMDiff.continuous)).image
      continuous_subtype_val).isClosed
  have hKB : Metric.closedBall (0 : ℂ) (Real.exp (2 * π * σ₁)) ×ˢ {(0 : ℝ)} ⊆ G ⁻¹' Bᶜ := by
    rintro ⟨z, y⟩ ⟨hz, rfl : y = 0⟩ ⟨_, ⟨⟨x, k⟩, ⟨-, hk, -⟩, rfl⟩, e⟩
    rw [hG0] at e
    refine D.toFun_notMem_upper hσ₁.le (by simpa using hz) x ?_ (Subtype.ext e.symm)
    exact lt_of_lt_of_le (hmono hσ₁') hk
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    (isCompact_singleton (x := (0 : ℝ))) (hB.isOpen_compl.preimage hG.continuous) hKB
  obtain ⟨ε', hε', hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  -- the window
  set κ := min (1 / 2) (min ε (ε' / 2)) / Real.exp 7
  have hκ : 0 < κ := div_pos (lt_min (by norm_num) (lt_min hε (half_pos hε'))) (Real.exp_pos _)
  have hκ7 : κ * Real.exp 7 = min (1 / 2) (min ε (ε' / 2)) :=
    div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hκ4 : 4 * κ < 1 := by
    have h1 : κ * Real.exp 7 ≤ 1 / 2 := hκ7 ▸ min_le_left _ _
    nlinarith [Real.add_one_le_exp (7 : ℝ)]
  have hW : ∀ p, capWindow R κ δ p ∈ Q ∧ capWindow R κ δ p ∈ O := fun p => by
    obtain ⟨h1, h2⟩ := capWindow_bounds hR hκ hδ.ne' hδa p
    suffices hq : capWindow R κ δ p ∈ Q from ⟨hq, hKO hq⟩
    refine ⟨mem_closedBall_zero_iff.2 (h1.trans ?_), by linarith [h2.1], ?_⟩
    · rw [← Real.exp_add, abs_of_pos hδ]
      refine Real.exp_le_exp.2 ?_
      rw [mul_add, mul_one_div_cancel (by positivity)]
      linarith
    · exact h2.2.trans (hκ7 ▸ (min_le_right _ _).trans (min_le_left _ _))
  set Φ : Space → U := fun p => ⟨G (capWindow R κ δ p), hGU (hW p).2⟩
  have hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ Φ Set.univ x).1
      ((hG.comp (contDiff_capWindow R κ δ)).contMDiff x).contMDiffWithinAt
  have hbij : ∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) Φ p) := fun p => by
    have e1 : ∀ w, mfderiv (𝓡 3) (𝓡 3) Φ p w = fderiv ℝ (G ∘ capWindow R κ δ) p w := fun w =>
      (DiscChart.mfderiv_val hΦ p w).symm.trans
        (congrArg (fun L : Space →L[ℝ] Space => L w) mfderiv_eq_fderiv)
    have h2 := (hGbij _ (hW p).2).comp (bijective_fderiv_capWindow hR.ne' hκ hδ.ne' p)
    rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp p (hG.differentiable (by simp) _)
      ((contDiff_capWindow R κ δ).differentiable (by simp) _)] at h2
    exact (funext e1).symm ▸ h2
  obtain ⟨ν, hν, hpos⟩ := Skein.exists_sign_isPositiveEmbedding oU (F := Φ) (ρ := 3)
    (by norm_num) hΦ.contMDiffOn (fun p _ q _ e => injective_capWindow hR.ne' hκ.ne' hδ.ne'
      (hGinj (hW p).2 (hW q).2 (congrArg Subtype.val e))) (fun p _ => hbij p)
  have hφ := hpos 1 1 one_pos one_pos (by norm_num) (by norm_num)
  rw [mul_one] at hφ
  have hν1 : |ν| = 1 := by rcases hν with rfl | rfl <;> simp
  set T : Space → U := Φ ∘ boxMap 1 ν ∘ tiltAxes
  have hT : Skein.IsPositiveEmbedding oU T :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving
      (hφ.2.1.comp tiltAxes.contDiff.contMDiff) (hφ.1.injective.comp injective_tiltAxes)
      (hφ.isOrientationPreserving.comp isOrientationPreserving_tiltAxes
        (hφ.2.1.mdifferentiable (by simp))
        (tiltAxes.contDiff.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  have hscale : ∀ i, 0 < (![1 / 4, 1 / 4, 1] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> simp
  set Ψ : Space → U := T ∘ Skein.axisAffine ![1 / 4, 1 / 4, 1] 0
  have hΨ : ∀ a a' a'', Ψ !₂[a, a', a''] = T !₂[a / 4, a' / 4, a''] := fun a a' a'' => by
    show T _ = T _
    congr 1
    ext i
    fin_cases i <;> simp [Skein.axisAffine, div_eq_inv_mul]
  have hlev : ∀ (p : Space) (x : F) (k : openUnitInterval), |p 2| < 1 → D.height σh ≤ k →
      Ψ p = c (x, k) →
      let q := capWindow R κ δ (boxMap 1 ν (tiltAxes (Skein.axisAffine ![1 / 4, 1 / 4, 1] 0 p)))
      ∃ σ s, Real.exp (2 * π * σ₁) < ‖q.1‖ ∧ σ ≤ σh + δ / (2 * π) * p 2 ∧
        k = D.height σ ∧ x = b (s, q.2) := by
    intro p x k hp hk e
    set u₀ := boxMap 1 ν (tiltAxes (Skein.axisAffine ![1 / 4, 1 / 4, 1] 0 p))
    have he : G (capWindow R κ δ u₀) = (c (x, k) : Space) := congrArg Subtype.val e
    set q := capWindow R κ δ u₀
    have hu1 : u₀ 1 = p 2 := by
      have h1 : tiltAxes (Skein.axisAffine ![1 / 4, 1 / 4, 1] 0 p) 1 = p 2 := by
        simp [tiltAxes, Skein.axisAffine]
      show 1 * Skein.Torus.squash _ = _
      rw [h1, Skein.Torus.squash_eq_self hp.le, one_mul]
    have hq1 : ‖q.1‖ ≤ R * Real.exp (δ * p 2) := by
      refine (norm_capPoint_fst_le hR _ _).trans (le_of_eq ?_)
      have h2 : tiltAxes u₀ 2 = -p 2 := by simp [tiltAxes, hu1]
      show R * Real.exp (-(δ * Skein.Torus.squash (tiltAxes u₀ 2))) = _
      rw [h2, Skein.Torus.squash_eq_self (by simpa using hp.le)]
      simp
    rcases le_or_gt ‖q.1‖ (Real.exp (2 * π * σ₁)) with hq | hq
    · have hky : k ≤ t₁ := not_lt.1 fun hlt => disjoint_left.1 ht₁
        (show c (x, k) ∈ Subtype.val ⁻¹' (G '' Q) from ⟨q, (hW u₀).1, he⟩)
        ⟨(x, k), ⟨trivial, hlt⟩, rfl⟩
      refine (huv (show q ∈ u ×ˢ v from ⟨hu (mem_closedBall_zero_iff.2 hq), hεv ?_⟩)
        ⟨c (x, k), ⟨(x, k), ⟨trivial, ?_, hky⟩, rfl⟩, he.symm⟩).elim
      · have h2 := (capWindow_bounds hR hκ hδ.ne' hδa u₀).2
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h2.1]
        refine (h2.2.trans (hκ7 ▸ (min_le_right _ _).trans (min_le_right _ _))).trans_lt ?_
        exact half_lt_self hε'
      · exact hk
    · have hq1' : 1 ≤ ‖q.1‖ := (Real.one_le_exp (by positivity)).trans hq.le
      obtain ⟨σ, s, hσ, hqs⟩ := exists_polarExp_eq hq1'
      have hσ1 : σ₁ ≤ σ := by
        rw [← hqs, norm_polarExp, Real.exp_lt_exp] at hq
        exact (lt_of_mul_lt_mul_left hq (by positivity)).le
      have hσ2 : σ ≤ σh + δ / (2 * π) * p 2 := by
        rw [← hqs, norm_polarExp, ← Real.exp_add, Real.exp_le_exp] at hq1
        refine le_of_mul_le_mul_left (hq1.trans_eq ?_) (by positivity : (0 : ℝ) < 2 * π)
        field_simp
      have he' : G (polarExp σ s, q.2) = (c (x, k) : Space) := by
        rwa [show ((polarExp σ s, q.2) : ℂ × ℝ) = q from Prod.ext hqs rfl]
      rw [hGc σ s q.2 hσ1] at he'
      obtain ⟨hx, hk'⟩ := Prod.ext_iff.1 (hc.injective (Subtype.ext he'))
      refine ⟨σ, s, hq, hσ2, hk'.symm, hx.symm⟩
  have hmeet : ∀ (p : Space) (x : F) (k : openUnitInterval), p 0 ^ 2 + p 1 ^ 2 < 16 → |p 2| < 1 →
      D.height σh ≤ k → Ψ p = c (x, k) →
      ∃ t r, 0 ≤ r ∧ r ^ 2 = p 0 ^ 2 + p 1 ^ 2 ∧ x = b (t, κ * r) := by
    intro p x k hp' hp hk e
    obtain ⟨σ, s, hy, -, -, hx⟩ := hlev p x k hp hk e
    set w : ℂ := (p 0 : ℂ) + ((-ν * p 1 : ℝ) : ℂ) * Complex.I
    have hw : spaceSplit (boxMap 4 δ (tiltAxes (boxMap 1 ν (tiltAxes
        (Skein.axisAffine ![1 / 4, 1 / 4, 1] 0 p))))) = (w, δ * p 2) := by
      have h0 : |p 0 / 4| < 1 := by
        rw [abs_div, div_lt_one (by norm_num), abs_lt]; norm_num
        constructor <;> nlinarith [sq_nonneg (p 1)]
      have h1 : |p 1 / 4| < 1 := by
        rw [abs_div, div_lt_one (by norm_num), abs_lt]; norm_num
        constructor <;> nlinarith [sq_nonneg (p 0)]
      rw [show tiltAxes (Skein.axisAffine ![1 / 4, 1 / 4, 1] 0 p) = !₂[p 0 / 4, p 2, -(p 1 / 4)] by
          ext i; fin_cases i <;> simp [tiltAxes, Skein.axisAffine, div_eq_inv_mul],
        Skein.boxMap_of_mem (mem_modelBox h0 hp (by rwa [abs_neg]))]
      simp only [Matrix.cons_val, Fin.isValue]
      rw [show tiltAxes !₂[1 * (p 0 / 4), 1 * p 2, ν * -(p 1 / 4)] =
          !₂[p 0 / 4, -(ν * (p 1 / 4)), -p 2] by ext i; fin_cases i <;> simp [tiltAxes],
        Skein.boxMap_of_mem
          (mem_modelBox h0 (by rwa [abs_neg, abs_mul, hν1, one_mul]) (by rwa [abs_neg]))]
      simp only [spaceSplit_apply, w, Matrix.cons_val, Fin.isValue]
      push_cast
      refine Prod.ext ?_ (by ring)
      ring
    rw [capWindow, hw] at hy hx
    refine ⟨s, ‖w‖, norm_nonneg _, ?_, ?_⟩
    · rw [Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, neg_sq, ← sq_abs ν, hν1]
      ring
    set v : ℂ := Real.exp (δ * p 2 - capLog w) • w
    have hv : Real.exp (2 * π * σ₁) < R * ‖v‖ := by
      rw [capPoint, norm_smul, Real.norm_of_nonneg hR.le] at hy
      exact hy
    have hv4 : 1 / 4 ≤ ‖v‖ := by
      have h1 : R * Real.exp (-1) ≤ Real.exp (2 * π * σ₁) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 := mul_le_mul_of_nonneg_left (le_max_right (σh / 2) (σh - 1 / (2 * π)))
          (by positivity : (0 : ℝ) ≤ 2 * π)
        rw [mul_sub, mul_one_div_cancel (by positivity)] at h2
        exact (le_of_eq (sub_eq_add_neg _ _).symm).trans h2
      have h3 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have e2 := Real.exp_one_lt_d9
        norm_num at e2
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (by linarith)
      exact h3.trans (le_of_mul_le_mul_left (h1.trans hv.le) hR)
    have hnv : ‖v‖ = Real.exp (δ * p 2) * ‖w‖ / capRadius w := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_sub, capLog,
        Real.exp_log (capRadius_pos w)]
      ring
    rw [hx, capPoint]
    show b (s, κ * Real.exp (capLog w - δ * p 2 + capLog v)) = _
    rw [capLog, capLog, capRadius_eq hv4, Real.exp_add, Real.exp_sub,
      Real.exp_log (capRadius_pos w), Real.exp_log (lt_of_lt_of_le (by norm_num) hv4), hnv]
    have := capRadius_pos w
    field_simp
  refine ⟨-ν, κ, fun z => D.height (σh + δ / (2 * π) * z), Ψ, ?_, hκ, hκ4,
    D.contMDiff_height.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff,
    fun z => ?_, fun z hz => ?_, by simp, hT.comp_axisAffine hscale 0,
    fun r t z hr hr' hz => ?_, hmeet, ?_⟩
  · rcases hν with rfl | rfl <;> simp
  · have h1 : HasDerivAt (fun u => σh + δ / (2 * π) * u) (δ / (2 * π)) z := by
      simpa using ((hasDerivAt_id z).const_mul (δ / (2 * π))).const_add σh
    have h2 := ((D.contDiff_height.differentiable (by simp) _).hasDerivAt).comp z h1
    rw [show (fun u => (D.height (σh + δ / (2 * π) * u) : ℝ)) =
      (fun u => (D.height u : ℝ)) ∘ fun u => σh + δ / (2 * π) * u from rfl, h2.deriv]
    exact mul_pos (D.deriv_height_pos _) (by positivity)
  · have h1 := (hd z hz).trans_le (min_le_left _ _)
    exact hδh (σh + δ / (2 * π) * z) (by rwa [Real.dist_eq, add_sub_cancel_left])
  · refine (hΨ _ _ _).trans (Subtype.ext ?_)
    show G (capWindow R κ δ (boxMap 1 ν (tiltAxes _))) = _
    rw [capWindow_annulus (by linarith [hδa]) hν1 hr hr' hz (by rw [hlR]), hlR,
      hGc _ _ _ ?_]
    have := (abs_lt.1 ((hd z hz.le).trans_le (min_le_right _ _))).1
    linarith
  · rw [disjoint_left]
    rintro _ ⟨p, ⟨hp', hp⟩, rfl⟩ ⟨⟨x, k⟩, ⟨-, hk⟩, e⟩
    obtain ⟨σ, s, -, hσ, hk', -⟩ := hlev p x k hp
      (show (D.height σh : ℝ) ≤ k by linarith [show (D.height σh : ℝ) + η ≤ k from hk]) e.symm
    have h3 := hδh (σh + δ / (2 * π) * p 2) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (hd _ hp.le).trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h3
    have h4 : (D.height σ : ℝ) ≤ D.height (σh + δ / (2 * π) * p 2) := hmono.monotone hσ
    have h5 : (D.height σh : ℝ) + η ≤ k := hk
    rw [hk'] at h5
    linarith [(abs_lt.1 h3).2]

end Canon
