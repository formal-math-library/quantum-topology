import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Multiples
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Phase
import Canon.StatementNotions.HolomorphicVolumeForm

/-!
# Tests for holomorphic volume forms on the resolved conifold

* `iff_coordinates`: in holomorphic coordinates they are the forms `h dz ∧ ds ∧ dt` with `h`
  holomorphic and without zeros.
* `standard`, `exp_smul`, `smul_iff`: the standard form and its multiples.
* `not_entry_smul`, `not_exp_re_smul`, `not_conj`, `not_zero`: forms with a zero, of type `(3, 0)` but
  not closed, and of another type.
* `hasZeroMaslovClass_iff`: every one of them measures Maslov class zero as the standard form does.
-/

namespace StatementNotions.HolomorphicVolumeFormSanity

open ConifoldTransition StatementNotions.HolomorphicVolumeForm
open scoped ContDiff

variable {Ω : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ}

/-- **In holomorphic coordinates** `(z, s, t)` the holomorphic volume forms are the smooth forms
`h dz ∧ ds ∧ dt` with `h` holomorphic and without zeros. -/
theorem iff_coordinates : IsHolomorphicVolumeForm Ω ↔ ContDiff ℝ ∞ Ω ∧
    ∀ e e' : Fin 2 → ℂ, e 0 * e' 1 - e 1 * e' 0 = 1 → ∃ h : (Fin 3 → ℂ) → ℂ,
      Differentiable ℂ h ∧ (∀ y, h y ≠ 0) ∧ ∀ (y : Fin 3 → ℂ) (w : Fin 3 → Fin 3 → ℂ),
        Ω (chart e e' y) (fun i => fderiv ℝ (chart e e') y (w i)) =
          h y * Matrix.det (Matrix.of w) := by
  constructor
  · rintro ⟨hs, hx⟩
    refine ⟨hs, fun e e' h => ?_⟩
    have hdet := apply_fderiv_chart h fun x hx' => (hx x hx').2.1
    refine ⟨coefficient Ω e e', fun y => ?_, fun y h0 => ?_, hdet⟩
    · refine (differentiableAt_iff_restrictScalars ℝ
        ((contDiff_coefficient h hs).differentiable (by simp) y)).2 (exists_restrictScalars_eq
          ((sum_mul_det_eq_zero_iff _).1 fun w => ?_))
      rw [← extDeriv_chart h hs hdet]
      exact (hx _ (chart_mem h y)).1 _ fun i => fderiv_chart_mem h y _
    · obtain ⟨u, hu, v, hv, w, hw, hne⟩ := (hx _ (chart_mem h y)).2.2
      obtain ⟨a, rfl⟩ := exists_fderiv_chart_eq h y hu
      obtain ⟨b, rfl⟩ := exists_fderiv_chart_eq h y hv
      obtain ⟨c, rfl⟩ := exists_fderiv_chart_eq h y hw
      refine hne ((congrArg (Ω _) (funext fun i => ?_)).trans ((hdet y ![a, b, c]).trans
        (by rw [h0, zero_mul])))
      fin_cases i <;> rfl
  · rintro ⟨hs, hc⟩
    refine ⟨hs, fun x hx => ?_⟩
    obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hx
    obtain ⟨k, hk, hk0, hdet⟩ := hc e e' h
    obtain rfl : k = coefficient Ω e e' := funext fun y => by
      have h1 := hdet y fun i => Pi.single i 1
      rw [show Matrix.of (fun i => Pi.single i (1 : ℂ)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) from
        Matrix.ext fun i j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one,
        mul_one] at h1
      exact h1.symm
    refine ⟨fun v hv => ?_, fun u hu v hv w hw => ?_, ?_⟩
    · choose w hw using fun i => exists_fderiv_chart_eq h y (hv i)
      rw [← funext hw, extDeriv_chart h hs hdet]
      refine (sum_mul_det_eq_zero_iff _).2 (fun a => ?_) w
      rw [(hk y).fderiv_restrictScalars ℝ]
      simp
    · obtain ⟨a, rfl⟩ := exists_fderiv_chart_eq h y hu
      obtain ⟨b, rfl⟩ := exists_fderiv_chart_eq h y hv
      obtain ⟨c, rfl⟩ := exists_fderiv_chart_eq h y hw
      have hvec : ∀ a : Fin 3 → ℂ, Ω (chart e e' y) ![fderiv ℝ (chart e e') y a,
          fderiv ℝ (chart e e') y b, fderiv ℝ (chart e e') y c] =
            coefficient Ω e e' y * Matrix.det (Matrix.of ![a, b, c]) := fun a =>
        (congrArg (Ω _) (funext fun i => by fin_cases i <;> rfl)).trans (hdet y ![a, b, c])
      rw [← fderiv_chart_I_smul h, hvec, hvec, Matrix.det_fin_three, Matrix.det_fin_three]
      simp
      ring
    · refine ⟨_, fderiv_chart_mem h y (Pi.single 0 1), _, fderiv_chart_mem h y (Pi.single 1 1), _,
        fderiv_chart_mem h y (Pi.single 2 1), fun h0 => hk0 y ((congrArg (Ω _) (funext fun i => ?_)).trans
          h0)⟩
      fin_cases i <;> rfl

/-- **A smooth multiple of the standard form** is a holomorphic volume form exactly when the factor
is holomorphic and nowhere zero on the resolved conifold. -/
theorem smul_iff {k : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → ℂ} (hk : ContDiff ℝ ∞ k) :
    IsHolomorphicVolumeForm (fun x => k x • standardVolume x) ↔
      ∀ x ∈ resolvedConifold, k x ≠ 0 ∧ ∀ v ∈ resolvedConifoldTangent x,
        fderiv ℝ k x (complexStructure x v) = Complex.I * fderiv ℝ k x v := by
  have hs : ContDiff ℝ ∞ fun x => k x • standardVolume x := hk.smul contDiff_standardVolume
  have hval : ∀ {e e' : Fin 2 → ℂ}, e 0 * e' 1 - e 1 * e' 0 = 1 → ∀ y w,
      (k (chart e e' y) • standardVolume (chart e e' y)) (fun i => fderiv ℝ (chart e e') y (w i)) =
        k (chart e e' y) * Matrix.det (Matrix.of w) := fun h y w => by
    rw [ContinuousAlternatingMap.smul_apply, standardVolume_apply, holomorphicVolume_fderiv_chart h,
      smul_eq_mul]
  rw [iff_coordinates]
  constructor
  · rintro ⟨-, hc⟩ x hx
    obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hx
    obtain ⟨g, hg, hg0, hdet⟩ := hc e e' h
    obtain rfl : g = k ∘ chart e e' := funext fun y => by
      have h1 := (hdet y (fun i => Pi.single i 1)).symm.trans (hval h y _)
      rwa [show Matrix.of (fun i => Pi.single i (1 : ℂ)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) from
        Matrix.ext fun i j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one,
        mul_one, mul_one] at h1
    refine ⟨hg0 y, fun v hv => ?_⟩
    obtain ⟨a, rfl⟩ := exists_fderiv_chart_eq h y hv
    have hcomp : ∀ a, fderiv ℝ k (chart e e' y) (fderiv ℝ (chart e e') y a) =
        fderiv ℝ (k ∘ chart e e') y a := fun a => by
      rw [fderiv_comp y (hk.differentiable (by simp) _) ((contDiff_chart h).differentiable (by simp) y)]
      rfl
    rw [← fderiv_chart_I_smul h, hcomp, hcomp, (hg y).fderiv_restrictScalars ℝ]
    simp
  · intro hx
    refine ⟨hs, fun e e' h => ⟨k ∘ chart e e', fun y => ?_, fun y => (hx _ (chart_mem h y)).1, hval h⟩⟩
    have hd := (hk.comp (contDiff_chart h)).differentiable (by simp) y
    refine (differentiableAt_iff_restrictScalars ℝ hd).2 (exists_restrictScalars_eq fun a => ?_)
    rw [fderiv_comp y (hk.differentiable (by simp) _) ((contDiff_chart h).differentiable (by simp) y),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fderiv_chart_I_smul h]
    exact (hx _ (chart_mem h y)).2 _ (fderiv_chart_mem h y a)

/-- The standard form `du ∧ ds ∧ dt` is a holomorphic volume form. -/
theorem standard : IsHolomorphicVolumeForm standardVolume := by
  have := (smul_iff (k := fun _ => 1) contDiff_const).2 fun x _ => ⟨one_ne_zero, fun v _ => by simp⟩
  simpa using this

/-- The exponential of a matrix entry times the standard form is another holomorphic volume
form. -/
theorem exp_smul :
    IsHolomorphicVolumeForm fun x => Complex.exp (x.2 0 0) • standardVolume x := by
  refine (smul_iff (by fun_prop)).2 fun x _ => ⟨Complex.exp_ne_zero _, fun v _ => ?_⟩
  have h : fderiv ℝ (fun x => Complex.exp (x.2 0 0)) x = Complex.exp (x.2 0 0) • entry :=
    (entry.hasFDerivAt (x := x)).cexp.fderiv
  rw [h]
  simp [complexStructure, entry]
  ring

/-- A matrix entry times the standard form is not a holomorphic volume form: it vanishes on the zero
section. -/
theorem not_entry_smul : ¬ IsHolomorphicVolumeForm fun x => x.2 0 0 • standardVolume x := fun h =>
  ((smul_iff (by fun_prop)).1 h _ (northPoint_mem 0)).1 rfl

/-- The exponential of the real part of a matrix entry times the standard form is not a holomorphic
volume form: it is nowhere zero and of type `(3, 0)`, but it is not closed. -/
theorem not_exp_re_smul :
    ¬ IsHolomorphicVolumeForm fun x => Complex.exp ((x.2 0 0).re : ℂ) • standardVolume x := fun h => by
  have hk : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      Complex.exp ((x.2 0 0).re : ℂ) :=
    ((Complex.ofRealCLM.comp (Complex.reCLM.comp entry)).contDiff).cexp
  have hd : ∀ x, fderiv ℝ (fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      Complex.exp ((x.2 0 0).re : ℂ)) x =
        Complex.exp ((x.2 0 0).re : ℂ) • Complex.ofRealCLM.comp (Complex.reCLM.comp entry) := fun x =>
    ((Complex.ofRealCLM.comp (Complex.reCLM.comp entry)).hasFDerivAt (x := x)).cexp.fderiv
  have h1 := ((smul_iff hk).1 h _ (northPoint_mem 0)).2 _ (northPoint_tangent 0 1)
  rw [hd] at h1
  simp [complexStructure, entry] at h1
  exact Complex.I_ne_zero h1.symm

/-- The complex conjugate of the standard form is not a holomorphic volume form: it is of type
`(0, 3)`. -/
theorem not_conj : ¬ IsHolomorphicVolumeForm conjVolume := fun h => by
  obtain ⟨u, hu, v, hv, w, hw, hne⟩ := exists_standardVolume_ne_zero (northPoint_mem 0)
  have h1 := (h.2 _ (northPoint_mem 0)).2.1 u hu v hv w hw
  rw [conjVolume_apply, conjVolume_apply] at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [Complex.conj_conj, map_mul, Complex.conj_I, Complex.conj_conj,
    standardVolume_complexStructure hu hv hw] at h2
  have h3 : 2 * Complex.I * standardVolume (![0, 0, 1], ![![0, 0], 0]) ![u, v, w] = 0 := by
    linear_combination h2
  simp [hne] at h3

/-- The zero form is not a holomorphic volume form. -/
theorem not_zero : ¬ IsHolomorphicVolumeForm 0 := fun h => by
  obtain ⟨u, -, v, -, w, -, hne⟩ := (h.2 _ (northPoint_mem 0)).2.2
  exact hne rfl

/-- **Maslov class zero can be measured by any holomorphic volume form**: the phase of each along a
solid torus has a periodic lift when that of the standard form has one, and conversely. -/
theorem hasZeroMaslovClass_iff (hΩ : IsHolomorphicVolumeForm Ω)
    (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : HasZeroMaslovClass i ↔
      ContDiff ℝ ∞ i ∧ (∀ x, i x ∈ resolvedConifold) ∧ (∀ t v, i (t + 2 * Real.pi, v) = i (t, v)) ∧
      ∃ θ : ℝ × ℂ → ℝ, Continuous θ ∧ (∀ t v, θ (t + 2 * Real.pi, v) = θ (t, v)) ∧
        ∀ x, let a := Ω (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1), fderiv ℝ i x (0, Complex.I)]
          a ≠ 0 ∧ a = (‖a‖ : ℂ) * Complex.exp (θ x * Complex.I) := by
  refine and_congr_right fun hi => and_congr_right fun hX => and_congr_right fun hp => ?_
  obtain ⟨g, hg, hg0, hgΩ⟩ := exists_ratio hΩ.1 (fun x hx => (hΩ.2 x hx).2.1)
    fun x hx => (hΩ.2 x hx).2.2
  obtain ⟨L, hL, hLp, hLg⟩ := exists_periodic_log hg hg0 hi.continuous hX hp
  have hval : ∀ x, Ω (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1), fderiv ℝ i x (0, Complex.I)] =
      Complex.exp (L x) * holomorphicVolume (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1),
        fderiv ℝ i x (0, Complex.I)] := fun x => by
    rw [hLg]
    refine hgΩ _ (hX x) _ fun k => ?_
    have := fun u => fderiv_mem_resolvedConifoldTangent (hi.differentiable (by simp) x)
      (Filter.Eventually.of_forall hX) u
    fin_cases k
    exacts [this _, this _, this _]
  constructor
  · rintro ⟨θ, hθ, hθp, h⟩
    refine ⟨fun x => θ x + (L x).im, by fun_prop, fun t v => by simp [hθp, hLp], fun x => ?_⟩
    simp only [hval]
    exact ⟨mul_ne_zero (Complex.exp_ne_zero _) (h x).1, exp_mul_eq_norm_mul_exp (h x).2⟩
  · rintro ⟨θ, hθ, hθp, h⟩
    refine ⟨fun x => θ x + (-L x).im, by fun_prop, fun t v => by simp [hθp, hLp], fun x => ?_⟩
    have hval' : holomorphicVolume (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1),
        fderiv ℝ i x (0, Complex.I)] = Complex.exp (-L x) *
          Ω (i x) ![fderiv ℝ i x (1, 0), fderiv ℝ i x (0, 1), fderiv ℝ i x (0, Complex.I)] := by
      rw [hval, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    simp only [hval']
    exact ⟨mul_ne_zero (Complex.exp_ne_zero _) (h x).1, exp_mul_eq_norm_mul_exp (h x).2⟩

end StatementNotions.HolomorphicVolumeFormSanity
