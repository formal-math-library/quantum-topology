/-
The mixed form of two maps that are triangular in a cusp.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeProduct

/-!
# The mixed form at a cusp

Let the group have one cusp at infinity, let `g` and `f` be upper triangular high above it with
corners `exp l` and `exp L`, the function `L` being invariant there.  The mixed form of `g` and
`f` is then `-2 d (L dl)` in the cusp, so it differs by an exact invariant form from one that
vanishes there, and by Stokes' theorem the integral of the density of `g f` is the sum of the two
integrals.

## Main definitions

* `VolumeConjecture.Expansion.cuspExtension`: the invariant extension of a function of the cusp.
* `VolumeConjecture.Expansion.cuspPrimitive`: a function times the corner of `g⁻¹ dg`.

## Main results

* `VolumeConjecture.Expansion.setIntegral_chernSimonsDensity_mul_of_cusp`
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix ContinuousAlternatingMap
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding tangentBasis contDiffAt_coordinateMap
  lt_t_of_dist_le)

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The value of a function of the cusp at the translate above the height, zero if there is
none. -/
def cuspExtension (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (T : ℝ) (ψ : ℂ × ℝ → ℂ)
    (y : ℂ × ℝ) : ℂ :=
  open scoped Classical in
  if h : ∃ γ : Γ, T < (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y).2 then
    ψ (coordinateMap (h.choose : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)
  else 0

section Extension

variable {T : ℝ} {ψ : ℂ × ℝ → ℂ}
  (hψ : ∀ (γ : Γ) (p : UpperHalfSpace), T < p.t → T < (γ • p).t →
    ψ (coords (γ • p)) = ψ (coords p))

include hψ in
/-- The extension at any translate above the height. -/
theorem cuspExtension_of_lt {γ : Γ} {p : UpperHalfSpace} (hp : T < (γ • p).t) :
    cuspExtension Γ T ψ (coords p) = ψ (coords (γ • p)) := by
  have h : ∃ δ : Γ, T < (coordinateMap (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (coords p)).2 :=
    ⟨γ, by rw [coordinateMap_coords]; exact hp⟩
  rw [cuspExtension, dif_pos h]
  have hδ := h.choose_spec
  generalize h.choose = δ at hδ ⊢
  rw [coordinateMap_coords] at hδ ⊢
  have := hψ (δ * γ⁻¹) (γ • p) hp (by rw [← mul_smul, inv_mul_cancel_right]; exact hδ)
  rwa [← mul_smul, inv_mul_cancel_right] at this

/-- Without a translate above the height the extension is zero. -/
theorem cuspExtension_of_not_lt {p : UpperHalfSpace} (hp : ∀ γ : Γ, (γ • p).t ≤ T) :
    cuspExtension Γ T ψ (coords p) = 0 :=
  dif_neg fun ⟨γ, hγ⟩ => by
    rw [coordinateMap_coords] at hγ
    exact not_lt.2 (hp γ) hγ

include hψ in
/-- The extension is invariant. -/
theorem cuspExtension_smul (γ : Γ) (p : UpperHalfSpace) :
    cuspExtension Γ T ψ (coords (γ • p)) = cuspExtension Γ T ψ (coords p) := by
  by_cases h : ∃ δ : Γ, T < (δ • p).t
  · obtain ⟨δ, hδ⟩ := h
    have e : (δ * γ⁻¹) • γ • p = δ • p := by rw [← mul_smul, inv_mul_cancel_right]
    rw [cuspExtension_of_lt hψ hδ, cuspExtension_of_lt hψ (γ := δ * γ⁻¹) (by rw [e]; exact hδ), e]
  · push Not at h
    rw [cuspExtension_of_not_lt h, cuspExtension_of_not_lt fun δ => by
      rw [← mul_smul]; exact h _]

include hψ in
/-- A function that vanishes up to a greater height has a smooth extension. -/
theorem contDiffAt_cuspExtension (hT : 0 < T) {T' : ℝ} (hTT' : T < T')
    (hd : ContDiffOn ℝ 2 ψ {y | T < y.2}) (h0 : ∀ y, T < y.2 → y.2 ≤ T' → ψ y = 0)
    (p : UpperHalfSpace) : ContDiffAt ℝ 2 (cuspExtension Γ T ψ) (coords p) := by
  by_cases h : ∃ γ : Γ, T < (γ • p).t
  · obtain ⟨γ, hγ⟩ := h
    refine ContDiffAt.congr_of_eventuallyEq (f := fun y => ψ (coordinateMap γ.1 y)) ?_ ?_
    · refine ContDiffAt.comp (coords p) ?_
        ((contDiffAt_coordinateMap γ.1 p.t_pos).of_le (by norm_num))
      rw [coordinateMap_coords]
      exact hd.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hγ)
    · rw [EventuallyEq, ← map_coords_nhds, eventually_map]
      filter_upwards [((continuous_snd.comp continuous_coords).comp γ.1.continuous).continuousAt
        (x := p) |>.eventually (lt_mem_nhds hγ)] with q hq
      rw [coordinateMap_coords, cuspExtension_of_lt hψ hq]
      rfl
  · push Not at h
    have hq : (1 : ℝ) < T' / T := (one_lt_div hT).2 hTT'
    refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℂ)) contDiffAt_const ?_
    rw [EventuallyEq, ← map_coords_nhds, eventually_map]
    filter_upwards [Metric.ball_mem_nhds p (Real.log_pos hq)] with q hq'
    by_cases hex : ∃ γ : Γ, T < (γ • q).t
    · obtain ⟨γ, hγ⟩ := hex
      rw [cuspExtension_of_lt hψ hγ]
      refine h0 _ hγ (le_of_not_gt fun hlt => not_lt.2 (h γ) ?_)
      refine lt_t_of_dist_le hT (r := Real.log (T' / T)) (q := γ • q) ?_ ?_
      · show dist (γ.1 p) (γ.1 q) ≤ _
        rw [γ.1.dist_eq, dist_comm]
        exact (Metric.mem_ball.1 hq').le
      · rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hT.ne']
        exact hlt
    · push Not at hex
      exact cuspExtension_of_not_lt hex

end Extension

/-- The corner of `g⁻¹ dg` as a covector. -/
def leftCorner (g : UpperHalfSpace → SL(2, ℂ)) (y : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) 0)).comp (leftMap g y)

/-- The corner of `g⁻¹ dg` at a vector. -/
theorem leftCorner_apply (g : UpperHalfSpace → SL(2, ℂ)) (y v : ℂ × ℝ) :
    leftCorner g y v = leftForm g y v 0 0 :=
  rfl

/-- A covector as a 1-form. -/
def covectorForm : (ℂ × ℝ →L[ℝ] ℂ) →L[ℝ] (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ((ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℝ) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv :
    _ →L[ℝ] _)

/-- The 1-form of a covector has its values. -/
theorem covectorForm_apply (A : ℂ × ℝ →L[ℝ] ℂ) (v : Fin 1 → ℂ × ℝ) :
    covectorForm A v = A (v 0) :=
  rfl

/-- A function times the corner of `g⁻¹ dg`. -/
def cuspPrimitive (Φ : ℂ × ℝ → ℂ) (g : UpperHalfSpace → SL(2, ℂ)) (y : ℂ × ℝ) :
    (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ :=
  covectorForm ((ContinuousLinearMap.mul ℝ ℂ (Φ y)).comp (leftCorner g y))

variable {g f : UpperHalfSpace → SL(2, ℂ)}

/-- An invariant function times the corner is an invariant form. -/
theorem isInvariantForm_cuspPrimitive {Φ : ℂ × ℝ → ℂ}
    (hΦ : ∀ (γ : Γ) p, Φ (coords (γ • p)) = Φ (coords p))
    (hg : ContDiffOn ℝ 1 (gaugeEntries g) {x | 0 < x.2})
    (hgγ : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g q = c * g (moebius a q)) :
    IsInvariantForm Γ (cuspPrimitive Φ g) := by
  intro γ p
  obtain ⟨a, c, ha, heq⟩ := hgγ γ p
  have hsm : γ • p = moebius a p := by rw [ha]; rfl
  have hd : DifferentiableAt ℝ (gaugeEntries g) (coords (moebius a p)) :=
    (hg.contDiffAt (isOpen_upperHalf.mem_nhds (moebius a p).t_pos)).differentiableAt one_ne_zero
  ext v
  simp only [compContinuousLinearMap_apply, cuspPrimitive, covectorForm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Function.comp_apply,
    leftCorner_apply]
  rw [hΦ, ← ha, leftForm_comp (moebius a) c hd heq (v 0), hsm]

/-- The primitive of class two. -/
theorem contDiffOn_cuspPrimitive {Φ : ℂ × ℝ → ℂ} (hΦ : ContDiffOn ℝ 2 Φ {x | 0 < x.2})
    (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2}) :
    ContDiffOn ℝ 2 (cuspPrimitive Φ g) {x | 0 < x.2} := by
  have hl : ContDiffOn ℝ 2 (leftMap g) {x | 0 < x.2} :=
    (mulEntries.contDiff.comp_contDiffOn (adjugateEntries.contDiff.comp_contDiffOn
      (hg.of_le (WithTop.coe_le_coe.2 le_top)))).clm_comp
      (hg.fderiv_of_isOpen isOpen_upperHalf (WithTop.coe_le_coe.2 le_top))
  exact covectorForm.contDiff.comp_contDiffOn
    (((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hΦ).clm_comp
      (contDiffOn_const.clm_comp hl))

/-- The forms of an upper triangular map with a logarithm of its corner. -/
theorem forms_of_triangular {l : ℂ × ℝ → ℂ} {x : ℂ × ℝ} (hx : 0 < x.2)
    (hg : DifferentiableAt ℝ (gaugeEntries g) x) (hl : DifferentiableAt ℝ l x)
    (h : ∀ᶠ y in 𝓝 x, gaugeEntries g y 1 0 = 0 ∧ gaugeEntries g y 0 0 = Complex.exp (l y))
    (v : ℂ × ℝ) :
    (leftForm g x v 0 0 = fderiv ℝ l x v ∧ leftForm g x v 1 0 = 0 ∧
      leftForm g x v 1 1 = -fderiv ℝ l x v) ∧
    (rightForm g x v 0 0 = fderiv ℝ l x v ∧ rightForm g x v 1 0 = 0 ∧
      rightForm g x v 1 1 = -fderiv ℝ l x v) := by
  have hd := fun i j => hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hg.hasFDerivAt i) j
  have h11 : (fun y => gaugeEntries g y 1 1) =ᶠ[𝓝 x] fun y => Complex.exp (-l y) := by
    filter_upwards [h, eventually_snd_pos hx] with y hy hpos
    obtain ⟨h10, h00⟩ := hy
    have hdet := Matrix.SpecialLinearGroup.det_coe (g (UpperHalfSpace.mk y.1 y.2 hpos))
    simp only [gaugeEntries, dif_pos hpos] at h10 h00 ⊢
    rw [Matrix.det_fin_two, h10, h00, mul_zero, sub_zero] at hdet
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right hdet
  have h00' : (fun y => gaugeEntries g y 0 0) =ᶠ[𝓝 x] fun y => Complex.exp (l y) :=
    h.mono fun y hy => hy.2
  have h10' : (fun y => gaugeEntries g y 1 0) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
    h.mono fun y hy => hy.1
  have d00 : fderiv ℝ (gaugeEntries g) x v 0 0 = Complex.exp (l x) * fderiv ℝ l x v := by
    have := DFunLike.congr_fun
      ((hd 0 0).unique (hl.hasFDerivAt.cexp.congr_of_eventuallyEq h00')) v
    simpa using this
  have d11 : fderiv ℝ (gaugeEntries g) x v 1 1 = -(Complex.exp (-l x) * fderiv ℝ l x v) := by
    have := DFunLike.congr_fun
      ((hd 1 1).unique (hl.hasFDerivAt.neg.cexp.congr_of_eventuallyEq h11)) v
    simpa using this
  have d10 : fderiv ℝ (gaugeEntries g) x v 1 0 = 0 := by
    have := DFunLike.congr_fun
      ((hd 1 0).unique ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq h10')) v
    simpa using this
  obtain ⟨e10, e00⟩ := h.self_of_nhds
  have e11 : gaugeEntries g x 1 1 = Complex.exp (-l x) := h11.self_of_nhds
  have hee : Complex.exp (-l x) * Complex.exp (l x) = 1 := by rw [← Complex.exp_add]; simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [leftForm, rightForm, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, d00, d11, d10, e00, e10, e11]
  · linear_combination fderiv ℝ l x v * hee
  · ring
  · linear_combination (-fderiv ℝ l x v) * hee
  · linear_combination fderiv ℝ l x v * hee
  · ring
  · linear_combination (-fderiv ℝ l x v) * hee

/-- In the cusp the mixed form is minus twice the differential of `L dl`. -/
theorem mixedTwoForm_add_extDeriv_eq_zero {l L Φ : ℂ × ℝ → ℂ} {x : ℂ × ℝ} (hx : 0 < x.2)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (gaugeEntries g) y)
    (hf : DifferentiableAt ℝ (gaugeEntries f) x) (hl : ContDiffAt ℝ 2 l x)
    (hL : ContDiffAt ℝ 2 L x)
    (hgl : ∀ᶠ y in 𝓝 x, gaugeEntries g y 1 0 = 0 ∧ gaugeEntries g y 0 0 = Complex.exp (l y))
    (hfL : ∀ᶠ y in 𝓝 x, gaugeEntries f y 1 0 = 0 ∧ gaugeEntries f y 0 0 = Complex.exp (L y))
    (hΦ : Φ =ᶠ[𝓝 x] L) :
    mixedTwoForm g f x + (2 : ℝ) • extDeriv (cuspPrimitive Φ g) x = 0 := by
  have hev : cuspPrimitive Φ g =ᶠ[𝓝 x]
      fun y => covectorForm ((ContinuousLinearMap.mul ℝ ℂ (L y)).comp (fderiv ℝ l y)) := by
    filter_upwards [hΦ, hg, eventually_snd_pos hx, eventually_eventually_nhds.2 hgl,
      hl.eventually (by simp)] with y hΦy hgy hy hgly hly
    rw [cuspPrimitive, hΦy]
    congr 2
    exact ContinuousLinearMap.ext fun v =>
      (forms_of_triangular hy hgy (hly.differentiableAt two_ne_zero) hgly v).1.1
  have hdl : DifferentiableAt ℝ (fderiv ℝ l) x :=
    (hl.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hLd := hL.differentiableAt two_ne_zero
  have hω : DifferentiableAt ℝ
      (fun y => covectorForm ((ContinuousLinearMap.mul ℝ ℂ (L y)).comp (fderiv ℝ l y))) x :=
    covectorForm.differentiableAt.comp x
      (((ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp x hLd).clm_comp hdl)
  have hterm : ∀ u w : ℂ × ℝ, fderiv ℝ (fun y => L y * fderiv ℝ l y w) x u =
      L x * fderiv ℝ (fderiv ℝ l) x u w + fderiv ℝ l x w * fderiv ℝ L x u := fun u w => by
    rw [fderiv_fun_mul hLd (hdl.clm_apply (differentiableAt_const w)),
      fderiv_clm_apply hdl (differentiableAt_const w)]
    simp
  have hsymm := hl.isSymmSndFDerivAt (by simp)
  ext v
  change _ = (0 : ℂ)
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, mixedTwoForm_apply,
    hev.extDeriv_eq, extDeriv_apply hω, Fin.sum_univ_two]
  simp only [covectorForm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, Fin.removeNth]
  rw [show (fun y => L y * fderiv ℝ l y (v ((0 : Fin 2).succAbove 0))) =
      fun y => L y * fderiv ℝ l y (v 1) from rfl,
    show (fun y => L y * fderiv ℝ l y (v ((1 : Fin 2).succAbove 0))) =
      fun y => L y * fderiv ℝ l y (v 0) from rfl, hterm, hterm]
  have fg := forms_of_triangular hx hg.self_of_nhds (hl.differentiableAt two_ne_zero) hgl
  have ff := forms_of_triangular hx hf hLd hfL
  simp only [mixedForm, trace_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    fg (v 0), fg (v 1), ff (v 0), ff (v 1)]
  rw [Complex.real_smul, hsymm.eq (v 1) (v 0)]
  push_cast
  ring

variable {U F : Set UpperHalfSpace}

/-- **The integral of a product that is triangular in the cusp**: the sum of the two integrals. -/
theorem setIntegral_chernSimonsDensity_mul_of_cusp (hu : IsUnfolding Γ U)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (hF : IsFundamentalDomain Γ F volume)
    {T : ℝ} (hT : 0 < T)
    (hcov : ∀ M, ∃ K, IsCompact K ∧
      ∀ p : UpperHalfSpace, (∃ γ : Γ, γ • p ∈ K) ∨ ∃ γ : Γ, M < (γ • p).t)
    (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2})
    (hf : ContDiffOn ℝ ∞ (gaugeEntries f) {x | 0 < x.2})
    (hgγ : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g q = c * g (moebius a q))
    (hfγ : ∀ (γ : Γ) (p : UpperHalfSpace), f (γ • p) = f p ∨ f (γ • p) = -f p)
    {l L : ℂ × ℝ → ℂ} (hl : ContDiffOn ℝ 2 l {y | T < y.2}) (hL : ContDiffOn ℝ 2 L {y | T < y.2})
    (hgl : ∀ y : ℂ × ℝ, T < y.2 →
      gaugeEntries g y 1 0 = 0 ∧ gaugeEntries g y 0 0 = Complex.exp (l y))
    (hfL : ∀ y : ℂ × ℝ, T < y.2 →
      gaugeEntries f y 1 0 = 0 ∧ gaugeEntries f y 0 0 = Complex.exp (L y))
    (hLγ : ∀ (γ : Γ) (p : UpperHalfSpace), T < p.t → T < (γ • p).t →
      (γ • p).t = p.t ∧ L (coords (γ • p)) = L (coords p)) :
    ∫ p in F, hyperbolicDensity (chernSimonsDensity fun q => g q * f q) p =
      (∫ p in F, hyperbolicDensity (chernSimonsDensity g) p) +
        ∫ p in F, hyperbolicDensity (chernSimonsDensity f) p := by
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hg2 : ContDiffOn ℝ 2 (gaugeEntries g) {x | 0 < x.2} := hg.of_le h2
  have hf2 : ContDiffOn ℝ 2 (gaugeEntries f) {x | 0 < x.2} := hf.of_le h2
  have hg1 := hg2.of_le one_le_two
  have hf1 := hf2.of_le one_le_two
  set ψ : ℂ × ℝ → ℂ := fun y => (Real.smoothTransition (y.2 / (2 * T) - 1) : ℂ) * L y with hψd
  have hψ : ∀ (γ : Γ) (p : UpperHalfSpace), T < p.t → T < (γ • p).t →
      ψ (coords (γ • p)) = ψ (coords p) := fun γ p hp hγp => by
    obtain ⟨ht, hLp⟩ := hLγ γ p hp hγp
    show (Real.smoothTransition ((γ • p).t / (2 * T) - 1) : ℂ) * L (coords (γ • p)) = _
    rw [ht, hLp]
    rfl
  have hψc : ContDiffOn ℝ 2 ψ {y | T < y.2} :=
    ((Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.div_const _).sub contDiff_const))).contDiffOn).mul hL
  have hψ0 : ∀ y : ℂ × ℝ, T < y.2 → y.2 ≤ 2 * T → ψ y = 0 := fun y _ hy => by
    rw [hψd]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one (by linarith)]
                                                 exact hy),
      Complex.ofReal_zero, zero_mul]
  set Φ := cuspExtension Γ T ψ with hΦd
  have hΦ : ContDiffOn ℝ 2 Φ {x | 0 < x.2} := fun x hx =>
    (contDiffAt_cuspExtension hψ hT (by linarith) hψc hψ0
      (UpperHalfSpace.mk x.1 x.2 hx)).contDiffWithinAt
  set β := cuspPrimitive Φ g
  have hβ : ContDiffOn ℝ 2 β {x | 0 < x.2} := contDiffOn_cuspPrimitive hΦ hg
  have hβd : ContDiffOn ℝ 1 (extDeriv β) {x | 0 < x.2} :=
    (alternatizeUncurryFinCLM ℝ (ℂ × ℝ) ℂ).contDiff.comp_contDiffOn
      (hβ.fderiv_of_isOpen isOpen_upperHalf le_rfl)
  set η := fun y => mixedTwoForm g f y + (2 : ℝ) • extDeriv β y with hηd
  have hm := contDiffOn_mixedTwoForm hg2 hf2
  have hη : ContDiffOn ℝ 1 η {x | 0 < x.2} := hm.add (hβd.const_smul (2 : ℝ))
  have hηi : IsInvariantForm Γ η := fun γ p => by
    have e1 := isInvariantForm_mixedTwoForm hg1 hf1 hgγ hfγ γ p
    have e2 := (isInvariantForm_cuspPrimitive (cuspExtension_smul hψ) hg1 hgγ).extDeriv
      (hβ.of_le one_le_two) γ p
    ext v
    simpa [hηd, β, hΦd] using
      congrArg₂ (fun a b : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ => a v + (2 : ℝ) • b v) e1 e2
  obtain ⟨K, hK, hKcov⟩ := hcov (4 * T)
  have hdeep : ∀ p : UpperHalfSpace, (∀ γ : Γ, γ • p ∉ K) → ∃ γ : Γ, 4 * T < (γ • p).t :=
    fun p hp => (hKcov p).resolve_left fun ⟨γ, hγ⟩ => hp γ hγ
  have hnhds : ∀ q : UpperHalfSpace, 4 * T < q.t → ∀ᶠ y in 𝓝 (coords q), 4 * T < y.2 :=
    fun q hq => (isOpen_lt continuous_const continuous_snd).eventually_mem hq
  have hηsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → η (coords p) = 0 := fun p hp => by
    obtain ⟨γ, hγ⟩ := hdeep p hp
    set q := γ • p with hq
    have hzero : η (coords q) = 0 := by
      have hmem : {y : ℂ × ℝ | T < y.2} ∈ 𝓝 (coords q) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds
          (show T < q.t by linarith)
      refine mixedTwoForm_add_extDeriv_eq_zero q.t_pos ?_
        ((hf1.contDiffAt (isOpen_upperHalf.mem_nhds q.t_pos)).differentiableAt one_ne_zero)
        (hl.contDiffAt hmem) (hL.contDiffAt hmem) (Filter.mem_of_superset hmem hgl)
        (Filter.mem_of_superset hmem hfL) ?_
      · filter_upwards [eventually_snd_pos q.t_pos] with y hy
        exact (hg1.contDiffAt (isOpen_upperHalf.mem_nhds hy)).differentiableAt one_ne_zero
      · filter_upwards [hnhds q hγ] with y hy
        have hy0 : 0 < y.2 := by linarith
        have hone : ((1 : Γ) • UpperHalfSpace.mk y.1 y.2 hy0) = UpperHalfSpace.mk y.1 y.2 hy0 :=
          one_smul _ _
        show cuspExtension Γ T ψ (coords (UpperHalfSpace.mk y.1 y.2 hy0)) = _
        rw [cuspExtension_of_lt hψ (γ := 1) (by rw [hone]; show T < y.2; linarith), hone]
        show (Real.smoothTransition (y.2 / (2 * T) - 1) : ℂ) * L y = L y
        rw [Real.smoothTransition.one_of_one_le (by
          rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith), Complex.ofReal_one, one_mul]
    rw [← hηi γ p, ← hq, hzero]
    ext v
    rfl
  have hzero : ∀ {k : UpperHalfSpace → SL(2, ℂ)}, ContDiffOn ℝ 1 (gaugeEntries k) {x | 0 < x.2} →
      (∀ y : ℂ × ℝ, T < y.2 → gaugeEntries k y 1 0 = 0) → ∀ q : UpperHalfSpace, 4 * T < q.t →
        hyperbolicDensity (chernSimonsDensity k) q = 0 := fun hk h q hq => by
    rw [hyperbolicDensity, chernSimonsDensity_eq_zero_of_coset (x := coords q) q.t_pos
      ((hk.contDiffAt (isOpen_upperHalf.mem_nhds q.t_pos)).differentiableAt one_ne_zero) 1
      Matrix.det_one ((hnhds q hq).mono fun y hy => by
        rw [Matrix.one_mul]; exact h y (by linarith)), smul_zero]
  have hgf1 := contDiffOn_gaugeEntries_mul hg1 hf1
  have hfm : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, f q = c * f (moebius a q) := fun γ p =>
    let ⟨a, c, ha, _, h⟩ := exists_moved_of_sign hor hf1.continuousOn hfγ γ p
    ⟨a, c, ha, h⟩
  have hsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → hyperbolicDensity (chernSimonsDensity g) p = 0 ∧
      hyperbolicDensity (chernSimonsDensity f) p = 0 ∧
      hyperbolicDensity (chernSimonsDensity fun q => g q * f q) p = 0 := fun p hp => by
    obtain ⟨γ, hγ⟩ := hdeep p hp
    refine ⟨?_, ?_, ?_⟩
    · rw [← hyperbolicDensity_chernSimonsDensity_moved hg1 hgγ γ p]
      exact hzero hg1 (fun y hy => (hgl y hy).1) _ hγ
    · rw [← hyperbolicDensity_chernSimonsDensity_moved hf1 hfm γ p]
      exact hzero hf1 (fun y hy => (hfL y hy).1) _ hγ
    · rw [← hyperbolicDensity_chernSimonsDensity_moved hgf1
        (exists_moved_mul hf1.continuousOn hgγ hfγ) γ p]
      refine hzero hgf1 (fun y hy => ?_) _ hγ
      rw [gaugeEntries_mul]
      simp [Matrix.mul_apply, (hgl y hy).1, (hfL y hy).1]
  rw [setIntegral_chernSimonsDensity_mul hu hor hF hg2 hf2 hgγ hfγ hK hsupp]
  have hd : ∀ p : UpperHalfSpace,
      hyperbolicDensity (fun y => extDeriv (mixedTwoForm g f) y tangentBasis) p =
        hyperbolicDensity (fun y => extDeriv η y tangentBasis) p := fun p => by
    have hmem := isOpen_upperHalf.mem_nhds (x := coords p) p.t_pos
    have hb := (hβd.contDiffAt hmem).differentiableAt one_ne_zero
    simp only [hyperbolicDensity, hηd]
    rw [extDeriv_fun_add ((hm.contDiffAt hmem).differentiableAt one_ne_zero)
      (hb.fun_const_smul (2 : ℝ)),
      show extDeriv (fun y => (2 : ℝ) • extDeriv β y) (coords p) =
        (2 : ℝ) • extDeriv (extDeriv β) (coords p) from extDeriv_smul 2 (extDeriv β),
      extDeriv_extDeriv_apply (hβ.contDiffAt hmem) (by simp), smul_zero, add_zero]
  simp only [hd]
  rw [setIntegral_extDeriv_eq_zero hu hor hF hηi hη hK hηsupp, mul_zero, add_zero]

end VolumeConjecture.Expansion

end
