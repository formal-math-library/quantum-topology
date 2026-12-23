import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Homeomorph.Lemmas

open Set Metric
open scoped ContDiff

namespace PlanarAlgebra.FurtherChecks

open PlanarTangle

/-- The image by `φ.symm` undoes the image by `φ` (module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-def-planar-operad. -/
theorem symm_image_of_image_eq (φ : ℂ ≃ₜ ℂ) {s t : Set ℂ} (h : φ '' s = t) :
    φ.symm '' t = s := by
  subst h
  exact φ.toEquiv.symm_image_image s

/-- The image by `φ.trans χ` is the image by `χ` of the image by `φ`
(module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-def-planar-operad. -/
theorem trans_image (φ χ : ℂ ≃ₜ ℂ) (s : Set ℂ) : (φ.trans χ) '' s = χ '' (φ '' s) := by
  rw [Set.image_image]
  rfl

/-- The determinant of a composite of real-linear maps of `ℂ` is the product of the
determinants (module `Canon.Skein.Planar.Tangle`, `IsOrientedDiffeo`).
Catalogue: qt-def-planar-operad. -/
theorem det_comp_clm (A B : ℂ →L[ℝ] ℂ) :
    LinearMap.det ((A.comp B : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) := by
  have h : ((A.comp B : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = (A : ℂ →ₗ[ℝ] ℂ) ∘ₗ (B : ℂ →ₗ[ℝ] ℂ) := rfl
  rw [h, LinearMap.det_comp]

/-- The inverse of an orientation-preserving diffeomorphism of the plane is one
(module `Canon.Skein.Planar.Tangle`, `IsOrientedDiffeo`).
Catalogue: qt-def-planar-operad. -/
theorem isOrientedDiffeo_symm {φ : ℂ ≃ₜ ℂ} (h : IsOrientedDiffeo φ) :
    IsOrientedDiffeo φ.symm := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, fun z => ?_⟩
  have d1 : Differentiable ℝ φ := h1.differentiable (by simp)
  have d2 : Differentiable ℝ φ.symm := h2.differentiable (by simp)
  have hcomp : fderiv ℝ (φ ∘ φ.symm) z = (fderiv ℝ φ (φ.symm z)).comp (fderiv ℝ φ.symm z) :=
    fderiv_comp z (d1 _) (d2 _)
  have hid : (φ ∘ φ.symm) = id := funext φ.apply_symm_apply
  rw [hid, fderiv_id] at hcomp
  have hdet := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) hcomp
  simp only [ContinuousLinearMap.coe_id, LinearMap.det_id, det_comp_clm] at hdet
  have hpos := h3 (φ.symm z)
  by_contra hle
  have hle' : LinearMap.det (fderiv ℝ φ.symm z : ℂ →ₗ[ℝ] ℂ) ≤ 0 := not_lt.mp hle
  nlinarith

/-- The composite of two orientation-preserving diffeomorphisms of the plane is one
(module `Canon.Skein.Planar.Tangle`, `IsOrientedDiffeo`).
Catalogue: qt-def-planar-operad. -/
theorem isOrientedDiffeo_trans {φ χ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hχ : IsOrientedDiffeo χ) : IsOrientedDiffeo (φ.trans χ) := by
  obtain ⟨a1, a2, a3⟩ := hφ
  obtain ⟨b1, b2, b3⟩ := hχ
  have c1 : ContDiff ℝ ∞ (χ ∘ φ) := ContDiff.comp b1 a1
  have c2 : ContDiff ℝ ∞ (φ.symm ∘ χ.symm) := ContDiff.comp a2 b2
  refine ⟨c1, c2, fun z => ?_⟩
  have d1 : Differentiable ℝ φ := a1.differentiable (by simp)
  have d2 : Differentiable ℝ χ := b1.differentiable (by simp)
  have hcomp : fderiv ℝ (χ ∘ φ) z = (fderiv ℝ χ (φ z)).comp (fderiv ℝ φ z) :=
    fderiv_comp z (d2 _) (d1 _)
  have he : ⇑(φ.trans χ) = χ ∘ φ := rfl
  rw [he, hcomp, det_comp_clm]
  exact mul_pos (b3 _) (a3 _)

/-- `PlanarTangle.Equiv` is symmetric (module `Canon.Skein.Planar.Tangle`): the inverse
diffeomorphism carries `S` back onto `T`.
Catalogue: qt-def-planar-operad. -/
theorem equiv_symm {T S : PlanarTangle} (h : T.Equiv S) : S.Equiv T := by
  obtain ⟨φ, hφ, hB, hn, hi, hc, hb⟩ := h
  refine ⟨φ.symm, isOrientedDiffeo_symm hφ, symm_image_of_image_eq φ hB, hn.symm,
    fun i j hij => ?_, symm_image_of_image_eq φ hc, symm_image_of_image_eq φ hb⟩
  obtain ⟨e1, e2, e3, e4⟩ := hi j i hij.symm
  exact ⟨symm_image_of_image_eq φ e1, e2.symm, symm_image_of_image_eq φ e3,
    symm_image_of_image_eq φ e4⟩

/-- `PlanarTangle.Equiv` is transitive (module `Canon.Skein.Planar.Tangle`): the composite
diffeomorphism carries `T` onto `U`.
Catalogue: qt-def-planar-operad. -/
theorem equiv_trans {T S U : PlanarTangle} (h₁ : T.Equiv S) (h₂ : S.Equiv U) : T.Equiv U := by
  obtain ⟨φ, hφ, hB, hn, hi, hc, hb⟩ := h₁
  obtain ⟨χ, hχ, hB', hn', hi', hc', hb'⟩ := h₂
  refine ⟨φ.trans χ, isOrientedDiffeo_trans hφ hχ, by rw [trans_image, hB, hB'],
    hn.trans hn', fun i k hik => ?_, by rw [trans_image, hc, hc'],
    by rw [trans_image, hb, hb']⟩
  have hj : (i : ℕ) < S.diagram.n + 1 := by have := i.isLt; omega
  obtain ⟨e1, e2, e3, e4⟩ := hi i ⟨i, hj⟩ rfl
  obtain ⟨f1, f2, f3, f4⟩ := hi' ⟨i, hj⟩ k hik
  exact ⟨by rw [trans_image, e1, f1], e2.trans f2, by rw [trans_image, e3, f3],
    by rw [trans_image, e4, f4]⟩

/-- `IsComposite T i S R` is invariant under `PlanarTangle.Equiv` in its first argument `T`
(module `Canon.Skein.Planar.Tangle`): the representatives `T' ≈ T` serve for any `T₂ ≈ T`.
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem isComposite_congr_left {T T₂ S R : PlanarTangle} (i : ℕ) (h : T.Equiv T₂) :
    T.IsComposite i S R ↔ T₂.IsComposite i S R := by
  constructor
  · rintro ⟨T', S', ψ, t, hT, hrest⟩
    exact ⟨T', S', ψ, t, equiv_trans (equiv_symm h) hT, hrest⟩
  · rintro ⟨T', S', ψ, t, hT, hrest⟩
    exact ⟨T', S', ψ, t, equiv_trans h hT, hrest⟩

/-- `IsComposite T i S R` is invariant under `PlanarTangle.Equiv` in its second tangle `S`
(module `Canon.Skein.Planar.Tangle`): the representatives `S' ≈ S` serve for any `S₂ ≈ S`.
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem isComposite_congr_middle {T S S₂ R : PlanarTangle} (i : ℕ) (h : S.Equiv S₂) :
    T.IsComposite i S R ↔ T.IsComposite i S₂ R := by
  constructor
  · rintro ⟨T', S', ψ, t, hT, hS, hrest⟩
    exact ⟨T', S', ψ, t, hT, equiv_trans (equiv_symm h) hS, hrest⟩
  · rintro ⟨T', S', ψ, t, hT, hS, hrest⟩
    exact ⟨T', S', ψ, t, hT, equiv_trans h hS, hrest⟩

/-- The derivative of `φ.symm` at `φ z` undoes that of `φ` at `z`
(module `Canon.Skein.Planar.Tangle`, `IsOrientedDiffeo`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem fderiv_symm_apply {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ) (z v : ℂ) :
    fderiv ℝ φ.symm (φ z) (fderiv ℝ φ z v) = v := by
  have d1 : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have d2 : Differentiable ℝ φ.symm := hφ.2.1.differentiable (by simp)
  have hcomp : fderiv ℝ (φ.symm ∘ φ) z = (fderiv ℝ φ.symm (φ z)).comp (fderiv ℝ φ z) :=
    fderiv_comp z (d2 _) (d1 _)
  have hid : (φ.symm ∘ φ) = id := funext φ.symm_apply_apply
  rw [hid, fderiv_id] at hcomp
  have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp
  simpa using this.symm

/-- A homeomorphism carrying the closed unit disc onto itself carries the open disc onto itself
(module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem image_ball_of_closedBall {φ : ℂ ≃ₜ ℂ} (hB : φ '' closedBall 0 1 = closedBall 0 1) :
    φ '' ball (0 : ℂ) 1 = ball 0 1 := by
  rw [← interior_closedBall' (0 : ℂ) 1, φ.image_interior, hB]

/-- A homeomorphism carrying the closed unit disc onto itself carries the unit circle onto itself
(module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem image_sphere_of_closedBall {φ : ℂ ≃ₜ ℂ} (hB : φ '' closedBall 0 1 = closedBall 0 1) :
    φ '' sphere (0 : ℂ) 1 = sphere 0 1 := by
  rw [← frontier_closedBall' (0 : ℂ) 1, φ.image_frontier, hB]

/-- A diffeomorphism carrying the unit circle onto itself carries the tangent `e * I` at `e` to
a tangent at `φ e` (module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem tangent_image {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hS : φ '' sphere 0 1 = sphere 0 1) {e : ℂ} (he : ‖e‖ = 1) :
    (starRingEnd ℂ (φ e) * fderiv ℝ φ e (e * Complex.I)).re = 0 := by
  have dφ : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  let γ : ℝ → ℂ := fun t => e * Complex.exp (↑t * Complex.I)
  have hlin : HasDerivAt (fun t : ℝ => (↑t : ℂ) * Complex.I) Complex.I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
    simpa using this
  have hγd : HasDerivAt γ (e * Complex.I) 0 := by
    have := (hlin.cexp).const_mul e
    simpa using this
  have hγ0 : γ 0 = e := by simp [γ]
  have hcomp : HasDerivAt (φ ∘ γ) (fderiv ℝ φ e (e * Complex.I)) 0 := by
    have := (dφ (γ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd
    rwa [hγ0] at this
  have hH := hcomp.norm_sq
  have hconst : (fun t => ‖(φ ∘ γ) t‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext t
    have hm : γ t ∈ sphere (0 : ℂ) 1 := by
      simp [γ, he, Complex.norm_exp_ofReal_mul_I]
    have : φ (γ t) ∈ sphere (0 : ℂ) 1 := hS ▸ Set.mem_image_of_mem φ hm
    simp only [Function.comp_apply]
    rw [mem_sphere_zero_iff_norm.mp this]
    norm_num
  have hc : HasDerivAt (fun t => ‖(φ ∘ γ) t‖ ^ 2) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const _ _
  have h0 := hH.unique hc
  rw [Function.comp_apply, hγ0, Complex.inner] at h0
  rw [mul_comm]
  linarith

/-- `(conj a * x).re` in coordinates (module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem conj_mul_re (a x : ℂ) : (starRingEnd ℂ a * x).re = a.re * x.re + a.im * x.im := by
  simp [Complex.mul_re]

/-- A diffeomorphism carrying the unit circle onto itself keeps a vector at `e` transversal to the
circle transversal at `φ e` (module `Canon.Skein.Planar.Tangle`, `PlanarDiagram.transversal`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem transversal_image {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hS : φ '' sphere 0 1 = sphere 0 1) {e v : ℂ} (he : ‖e‖ = 1)
    (hv : (starRingEnd ℂ e * v).re ≠ 0) :
    (starRingEnd ℂ (φ e) * fderiv ℝ φ e v).re ≠ 0 := by
  intro hzero
  have hp : ‖φ e‖ = 1 := by
    have : φ e ∈ sphere (0 : ℂ) 1 :=
      hS ▸ Set.mem_image_of_mem φ (mem_sphere_zero_iff_norm.mpr he)
    exact mem_sphere_zero_iff_norm.mp this
  have sq1 : ∀ z : ℂ, ‖z‖ = 1 → z.re * z.re + z.im * z.im = 1 := by
    intro z hz
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]
    norm_num
  have he2 := sq1 e he
  have hp2 := sq1 (φ e) hp
  have hinj : ∀ w, fderiv ℝ φ e w = 0 → w = 0 := by
    intro w hw
    have := fderiv_symm_apply hφ e w
    rw [hw, map_zero] at this
    exact this.symm
  have ht := tangent_image hφ hS he
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = e.re * v.re + e.im * v.im := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = e.re * v.im - e.im * v.re := ⟨_, rfl⟩
  rw [conj_mul_re, ← ha] at hv
  have hvdec : v = a • e + b • (e * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        smul_eq_mul]
      rw [ha, hb]
      linear_combination (-v.re) * he2
    · simp only [Complex.add_im, Complex.smul_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        smul_eq_mul]
      rw [ha, hb]
      linear_combination (-v.im) * he2
  obtain ⟨u, hu⟩ : ∃ u, u = fderiv ℝ φ e e := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = fderiv ℝ φ e (e * Complex.I) := ⟨_, rfl⟩
  have hAv : fderiv ℝ φ e v = a • u + b • w := by
    rw [hvdec, map_add, map_smul, map_smul, hu, hw]
  rw [hAv, conj_mul_re] at hzero
  rw [← hw, conj_mul_re] at ht
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hzero
  have hau : a * ((φ e).re * u.re + (φ e).im * u.im) = 0 := by
    linear_combination hzero - b * ht
  have hu' : (φ e).re * u.re + (φ e).im * u.im = 0 := by
    rcases mul_eq_zero.mp hau with h | h
    · exact absurd h hv
    · exact h
  have hcross : u.re * w.im - u.im * w.re = 0 := by
    linear_combination ((φ e).re * w.im - (φ e).im * w.re) * hu' +
      ((φ e).im * u.re - (φ e).re * u.im) * ht - (u.re * w.im - u.im * w.re) * hp2
  by_cases hu0 : u = 0
  · have := hinj e (hu ▸ hu0)
    rw [this, norm_zero] at he
    exact zero_ne_one he
  · have hN : 0 < u.re ^ 2 + u.im ^ 2 := by
      by_contra hle
      apply hu0
      have h1 : u.re = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
      have h2 : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
      exact Complex.ext h1 h2
    set N := u.re ^ 2 + u.im ^ 2 with hNdef
    set K := u.re * w.re + u.im * w.im with hKdef
    have hz : N • (e * Complex.I) - K • e = 0 := by
      apply hinj
      rw [map_sub, map_smul, map_smul, ← hu, ← hw]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.zero_re]
        rw [hNdef, hKdef]
        linear_combination (-u.im) * hcross
      · simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul, Complex.zero_im]
        rw [hNdef, hKdef]
        linear_combination u.re * hcross
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul, Complex.zero_re,
      Complex.zero_im] at hre him
    have : N = 0 := by
      linear_combination e.re * him - e.im * hre - N * he2
    linarith

/-- The curves of a curve system carried by a diffeomorphism `φ` (module
`Canon.Skein.Planar.Tangle`, `CurveSystem`).
Catalogue: qt-con-composition-of-planar-tangles. -/
noncomputable def pushCurves (φ : ℂ ≃ₜ ℂ) (hφ : IsOrientedDiffeo φ) (C : CurveSystem) :
    CurveSystem where
  m := C.m
  l := C.l
  curve s := φ ∘ C.curve s
  smooth s := ContDiff.comp hφ.1 (C.smooth s)
  regular s t := by
    have d1 : Differentiable ℝ φ := hφ.1.differentiable (by simp)
    have dc : Differentiable ℝ (C.curve s) := (C.smooth s).differentiable (by simp)
    rw [fderiv_comp_deriv t (d1 _) (dc t)]
    intro h
    apply C.regular s t
    have := fderiv_symm_apply hφ (C.curve s t) (deriv (C.curve s) t)
    rw [h, map_zero] at this
    exact this.symm
  injOn_arc a := φ.injective.comp_injOn (C.injOn_arc a)
  periodic c := (C.periodic c).comp φ
  injOn_loop c := φ.injective.comp_injOn (C.injOn_loop c)
  disjoint s s' h := by
    simp only [Set.image_comp]
    exact (Set.disjoint_image_iff φ.injective).2 (C.disjoint h)

/-- The support of the carried curves is the image of the support (module
`Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem pushCurves_support (φ : ℂ ≃ₜ ℂ) (hφ : IsOrientedDiffeo φ) (C : CurveSystem) :
    (pushCurves φ hφ C).support = φ '' C.support := by
  simp only [CurveSystem.support, pushCurves, Set.image_iUnion, Set.image_comp]

/-- The charts of a planar diagram carried by `φ`: `D₀` keeps the identity chart (module
`Canon.Skein.Planar.Tangle`, `PlanarDiagram`).
Catalogue: qt-con-composition-of-planar-tangles. -/
noncomputable def pushChart (φ : ℂ ≃ₜ ℂ) (D : PlanarDiagram) : Fin (D.n + 1) → ℂ ≃ₜ ℂ :=
  Fin.cases (Homeomorph.refl ℂ) (fun i => (D.chart i.succ).trans φ)

/-- On a set that `φ` preserves, the carried chart is `φ` after the chart (module
`Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem pushChart_image (φ : ℂ ≃ₜ ℂ) (D : PlanarDiagram) (i : Fin (D.n + 1)) (s : Set ℂ)
    (hs : φ '' s = s) : pushChart φ D i '' s = φ '' (D.chart i '' s) := by
  cases i using Fin.cases with
  | zero => simp [pushChart, D.chart_zero, hs]
  | succ j => simp only [pushChart, Fin.cases_succ]; exact trans_image _ _ _

/-- A planar diagram carried by a diffeomorphism `φ` preserving the closed unit disc (module
`Canon.Skein.Planar.Tangle`, `PlanarDiagram`).
Catalogue: qt-con-composition-of-planar-tangles. -/
noncomputable def pushDiagram (φ : ℂ ≃ₜ ℂ) (hφ : IsOrientedDiffeo φ)
    (hB : φ '' closedBall 0 1 = closedBall 0 1) (D : PlanarDiagram) : PlanarDiagram where
  n := D.n
  chart := pushChart φ D
  chart_diffeo i := by
    cases i using Fin.cases with
    | zero => simpa [pushChart, D.chart_zero] using D.chart_diffeo 0
    | succ j => simpa [pushChart] using isOrientedDiffeo_trans (D.chart_diffeo j.succ) hφ
  chart_zero := rfl
  inside i := by
    simp only [pushChart, Fin.cases_succ, trans_image]
    rw [← image_ball_of_closedBall hB]
    exact image_mono (D.inside i)
  disjoint i j h := by
    simp only [pushChart, Fin.cases_succ, trans_image]
    exact (Set.disjoint_image_iff φ.injective).2 (D.disjoint h)
  colour := D.colour
  marks i := (D.marks i).image φ
  card_marks i := by
    rw [Finset.card_image_of_injective _ φ.injective]
    exact D.card_marks i
  marks_sub i := by
    rw [Finset.coe_image, pushChart_image φ D i _ (image_sphere_of_closedBall hB)]
    exact image_mono (D.marks_sub i)
  curves := pushCurves φ hφ D.curves
  interior := by
    have e1 : range (pushCurves φ hφ D.curves).endpoint = φ '' range D.curves.endpoint := by
      rw [← Set.range_comp]
      rfl
    have e2 : (ball (0 : ℂ) 1 \ ⋃ i : Fin D.n, pushChart φ D i.succ '' closedBall 0 1) =
        φ '' (ball 0 1 \ ⋃ i : Fin D.n, D.chart i.succ '' closedBall 0 1) := by
      rw [Set.image_sdiff φ.injective, Set.image_iUnion, image_ball_of_closedBall hB]
      congr 1
      apply Set.iUnion_congr
      intro i
      simp only [pushChart, Fin.cases_succ, trans_image]
    rw [pushCurves_support, e1, ← Set.image_sdiff φ.injective, e2]
    exact image_mono D.interior
  transversal x i hx := by
    rw [pushChart_image φ D i _ (image_sphere_of_closedBall hB)] at hx
    have hx' : D.curves.endpoint x ∈ D.chart i '' sphere 0 1 :=
      (φ.injective.mem_set_image).1 hx
    have h := D.transversal x i hx'
    have d1 : Differentiable ℝ φ := hφ.1.differentiable (by simp)
    have dc : Differentiable ℝ (D.curves.curve (.inl x.1)) :=
      (D.curves.smooth _).differentiable (by simp)
    have hd : deriv ((pushCurves φ hφ D.curves).curve (.inl x.1)) (bif x.2 then 1 else 0) =
        fderiv ℝ φ (D.curves.endpoint x)
          (deriv (D.curves.curve (.inl x.1)) (bif x.2 then 1 else 0)) :=
      fderiv_comp_deriv _ (d1 _) (dc _)
    have hE : (pushCurves φ hφ D.curves).endpoint x = φ (D.curves.endpoint x) := rfl
    rw [hd, hE]
    cases i using Fin.cases with
    | zero =>
      rw [D.chart_zero] at h hx'
      have hr : ⇑(Homeomorph.refl ℂ) = id := rfl
      simp only [pushChart, Fin.cases_zero, Homeomorph.refl_symm] at h ⊢
      rw [hr, fderiv_id] at h ⊢
      simp only [ContinuousLinearMap.id_apply, id] at h ⊢
      have he : ‖D.curves.endpoint x‖ = 1 := by simpa using hx'
      exact transversal_image hφ (image_sphere_of_closedBall hB) he h
    | succ j =>
      simp only [pushChart, Fin.cases_succ]
      have dcs : Differentiable ℝ (D.chart j.succ).symm :=
        (D.chart_diffeo j.succ).2.1.differentiable (by simp)
      have dps : Differentiable ℝ φ.symm := hφ.2.1.differentiable (by simp)
      have hco : ⇑((D.chart j.succ).trans φ).symm = (D.chart j.succ).symm ∘ φ.symm := rfl
      have hfd : fderiv ℝ ((D.chart j.succ).symm ∘ φ.symm) (φ (D.curves.endpoint x)) =
          (fderiv ℝ (D.chart j.succ).symm (φ.symm (φ (D.curves.endpoint x)))).comp
            (fderiv ℝ φ.symm (φ (D.curves.endpoint x))) :=
        fderiv_comp _ (dcs _) (dps _)
      rw [hco, hfd, ContinuousLinearMap.comp_apply, fderiv_symm_apply hφ,
        Function.comp_apply, φ.symm_apply_apply]
      exact h
  ends := by
    have h1 : Set.BijOn φ {p | ∃ i, p ∈ D.marks i} {p | ∃ i, p ∈ (D.marks i).image φ} := by
      have := (φ.injective.injOn (s := {p | ∃ i, p ∈ D.marks i})).bijOn_image
      convert this using 1
      ext p
      simp only [Finset.mem_image, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, q, hq, rfl⟩
        exact ⟨q, ⟨i, hq⟩, rfl⟩
      · rintro ⟨q, ⟨i, hq⟩, rfl⟩
        exact ⟨i, q, hq, rfl⟩
    exact h1.comp D.ends

/-- The discs of the carried diagram are the images of the discs (module
`Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem pushDiagram_disc (φ : ℂ ≃ₜ ℂ) (hφ : IsOrientedDiffeo φ)
    (hB : φ '' closedBall 0 1 = closedBall 0 1) (D : PlanarDiagram) (i : Fin (D.n + 1)) :
    (pushDiagram φ hφ hB D).disc i = φ '' D.disc i :=
  pushChart_image φ D i _ hB

/-- The regions of the carried diagram are the image of the regions (module
`Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem pushDiagram_complement (φ : ℂ ≃ₜ ℂ) (hφ : IsOrientedDiffeo φ)
    (hB : φ '' closedBall 0 1 = closedBall 0 1) (D : PlanarDiagram) :
    (pushDiagram φ hφ hB D).complement = φ '' D.complement := by
  have hc : (pushDiagram φ hφ hB D).curves = pushCurves φ hφ D.curves := rfl
  have hd : ∀ i : Fin D.n, (pushDiagram φ hφ hB D).disc i.succ = φ '' D.disc i.succ :=
    fun i => pushDiagram_disc φ hφ hB D i.succ
  simp only [PlanarDiagram.complement, hc, pushCurves_support]
  rw [Set.image_sdiff φ.injective, Set.image_union, Set.image_iUnion,
    image_ball_of_closedBall hB]
  congr 2
  exact Set.iUnion_congr fun i => hd i

/-- A planar tangle carried by a diffeomorphism `φ` preserving the closed unit disc (module
`Canon.Skein.Planar.Tangle`, `PlanarTangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
noncomputable def pushTangle (φ : ℂ ≃ₜ ℂ) (hφ : IsOrientedDiffeo φ)
    (hB : φ '' closedBall 0 1 = closedBall 0 1) (T : PlanarTangle) : PlanarTangle where
  diagram := pushDiagram φ hφ hB T.diagram
  black := φ '' T.black
  black_sub := by
    rw [pushDiagram_complement]
    exact image_mono T.black_sub
  black_union := by
    rintro _ ⟨y, hy, rfl⟩
    rw [pushDiagram_complement, ← φ.image_connectedComponentIn (T.black_sub hy)]
    exact image_mono (T.black_union y hy)
  alternate := by
    rw [pushDiagram_complement]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hmeet
    rw [← φ.image_connectedComponentIn hx, ← φ.image_connectedComponentIn hy] at hne hmeet
    rw [← φ.image_closure, ← φ.image_closure, ← Set.image_inter φ.injective,
      Set.image_nonempty] at hmeet
    have hne' : connectedComponentIn T.diagram.complement x ≠
        connectedComponentIn T.diagram.complement y := fun h => hne (by rw [h])
    rw [φ.injective.mem_set_image, φ.injective.mem_set_image]
    exact T.alternate x hx y hy hne' hmeet
  star i := φ '' T.star i
  star_zero i h := by rw [T.star_zero i h, Set.image_empty]
  star_spec i h := by
    obtain ⟨⟨z, hz, hst⟩, x, hx, hsub⟩ := T.star_spec i h
    have hS : (pushDiagram φ hφ hB T.diagram).chart i '' sphere 0 1 \
        ↑((pushDiagram φ hφ hB T.diagram).marks i) =
        φ '' (T.diagram.chart i '' sphere 0 1 \ ↑(T.diagram.marks i)) := by
      rw [Set.image_sdiff φ.injective]
      congr 1
      · exact pushChart_image φ T.diagram i _ (image_sphere_of_closedBall hB)
      · exact Finset.coe_image
    refine ⟨⟨φ z, ?_, ?_⟩, φ x, ?_, ?_⟩
    · rw [hS]
      exact Set.mem_image_of_mem φ hz
    · rw [hS, ← φ.image_connectedComponentIn hz, hst]
    · rw [pushDiagram_complement, ← Set.image_sdiff φ.injective]
      exact Set.mem_image_of_mem φ hx
    · rw [pushDiagram_complement, ← φ.image_connectedComponentIn hx.1, ← φ.image_closure]
      exact image_mono hsub

/-- A tangle is `Equiv` to the tangle carried by `φ` (module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem equiv_pushTangle (φ : ℂ ≃ₜ ℂ) (hφ : IsOrientedDiffeo φ)
    (hB : φ '' closedBall 0 1 = closedBall 0 1) (T : PlanarTangle) :
    T.Equiv (pushTangle φ hφ hB T) := by
  refine ⟨φ, hφ, hB, rfl, fun i j hij => ?_, (pushCurves_support φ hφ _).symm, rfl⟩
  have hji : j = i := Fin.ext hij.symm
  subst hji
  exact ⟨(pushDiagram_disc φ hφ hB T.diagram j).symm, rfl, Finset.coe_image.symm, rfl⟩

/-- `IsComposite T i S R` passes from `R` to any `R₂` with `R.Equiv R₂`
(module `Canon.Skein.Planar.Tangle`): the representative `T'` and the placing `ψ` are carried by
the diffeomorphism `φ` of `R ≈ R₂`.
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem isComposite_of_equiv_right {T S R R₂ : PlanarTangle} {i : ℕ} (h : R.Equiv R₂)
    (hc : T.IsComposite i S R) : T.IsComposite i S R₂ := by
  obtain ⟨T', S', ψ, t, hT, hS, hψ, ht, ht0, hdisc, hmarks, hstar, hn, hj1, hj2, hsupp, hb1,
    hb2⟩ := hc
  obtain ⟨φ, hφ, hB, hRn, hRi, hRs, hRb⟩ := h
  have hTb : (pushTangle φ hφ hB T').black = φ '' T'.black := rfl
  refine ⟨pushTangle φ hφ hB T', S', ψ.trans φ, t, equiv_trans hT (equiv_pushTangle φ hφ hB T'),
    hS, isOrientedDiffeo_trans hψ hφ, ht, ht0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trans_image, hdisc]
    exact (pushDiagram_disc φ hφ hB T'.diagram t).symm
  · rw [trans_image, hmarks]
    exact Finset.coe_image.symm
  · rw [trans_image, hstar]
    rfl
  · rw [← hRn]
    exact hn
  · intro j r hjt hr
    have hr' : (r : ℕ) < R.diagram.n + 1 := by rw [hRn]; exact r.isLt
    obtain ⟨a1, a2, a3, a4⟩ := hj1 j ⟨r, hr'⟩ hjt hr
    obtain ⟨b1, b2, b3, b4⟩ := hRi ⟨r, hr'⟩ r rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← b1, a1]
      exact (pushDiagram_disc φ hφ hB T'.diagram j).symm
    · rw [← b2, a2]
      rfl
    · apply Finset.coe_injective
      rw [← b3, a3]
      exact Finset.coe_image.symm
    · rw [← b4, a4]
      rfl
  · intro j r hj0 hr
    have hr' : (r : ℕ) < R.diagram.n + 1 := by rw [hRn]; exact r.isLt
    obtain ⟨a1, a2, a3, a4⟩ := hj2 j ⟨r, hr'⟩ hj0 hr
    obtain ⟨b1, b2, b3, b4⟩ := hRi ⟨r, hr'⟩ r rfl
    exact ⟨by rw [← b1, a1, trans_image], by rw [← b2, a2], by rw [← b3, a3, trans_image],
      by rw [← b4, a4, trans_image]⟩
  · rw [← hRs, hsupp, Set.image_union, trans_image]
    congr 1
    exact (pushCurves_support φ hφ _).symm
  · rw [← hRb, trans_image, hTb, ← Set.image_union]
    exact image_mono hb1
  · rw [← hRb, trans_image, hTb, ← Set.image_union]
    exact image_mono hb2

/-- `IsComposite T i S R` is invariant under `PlanarTangle.Equiv` in its composite `R`
(module `Canon.Skein.Planar.Tangle`).
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem isComposite_congr_right {T S R R₂ : PlanarTangle} (i : ℕ) (h : R.Equiv R₂) :
    T.IsComposite i S R ↔ T.IsComposite i S R₂ :=
  ⟨isComposite_of_equiv_right h, isComposite_of_equiv_right (equiv_symm h)⟩

end PlanarAlgebra.FurtherChecks
