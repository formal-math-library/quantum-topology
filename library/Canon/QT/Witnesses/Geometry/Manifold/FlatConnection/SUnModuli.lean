import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Geometry.Manifold.FlatConnection.SUnModuli.Sanity

open Bundle VectorField Complex FlatConnection Manifold
open FlatConnection.SUnModuli.Sanity.FubiniStudy
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.FlatConnection.SUnModuli

/-- The standard symplectic form `ω₀ = dx ∧ dy` on `ℂ = ℝ²`, `ω₀(v, w) = ⟪i v, w⟫_ℝ`. -/
def omega0 : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (innerSL ℝ (E := ℂ)).comp mulI

lemma omega0_apply (v w : ℂ) : omega0 v w = v.re * w.im - v.im * w.re := by
  change ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

/-- `ω₀` is nondegenerate: `ω₀(∂ₓ, ∂_y) = 1`. -/
theorem omega0_one_I : omega0 1 Complex.I = 1 := by
  rw [omega0_apply]; simp

/-- `ω₀` as a bilinear field on the tangent spaces of `ℂ`. -/
def omegaField (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := omega0

/-- The connection form `a(z)(v) = −(i/2) ω₀(z, v)`, linear in `z`. -/
def connForm : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (-(Complex.I / 2)) • (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ ofRealCLM).comp omega0

lemma connForm_apply (z v : ℂ) : connForm z v = -(Complex.I / 2) * (omega0 z v : ℂ) := rfl

/-- The prequantum covariant derivative `∇_v σ = Dσ(v) + a(z)(v) σ(z)` on `ℂ × ℂ → ℂ`. -/
def preCov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Trivial ℂ ℂ) where
  toFun σ x := fderiv ℝ (σ : ℂ → ℂ) x + (σ x : ℂ) • connForm x
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ => by
        refine ContinuousLinearMap.ext fun v => ?_
        change fderiv ℝ ((σ : ℂ → ℂ) + σ') x v + ((σ x : ℂ) + σ' x) * connForm x v =
          (fderiv ℝ (σ : ℂ → ℂ) x v + (σ x : ℂ) * connForm x v) +
            (fderiv ℝ (σ' : ℂ → ℂ) x v + (σ' x : ℂ) * connForm x v)
        rw [fderiv_add (mdifferentiableAt_trivial_iff.mp hσ)
          (mdifferentiableAt_trivial_iff.mp hσ'), add_apply]
        ring
      leibniz := fun {σ g x} hσ hg _ => by
        rw [mvfderiv_eq_fderiv]
        refine ContinuousLinearMap.ext fun v => ?_
        change fderiv ℝ (g • (σ : ℂ → ℂ)) x v + (g x • (σ x : ℂ)) * connForm x v =
          g x • (fderiv ℝ (σ : ℂ → ℂ) x v + (σ x : ℂ) * connForm x v) +
            fderiv ℝ g x v • (σ x : ℂ)
        rw [fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hg)
          (mdifferentiableAt_trivial_iff.mp hσ), add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply]
        simp only [Complex.real_smul]
        ring }

lemma preCov_apply (σ : Π x : ℂ, Trivial ℂ ℂ x) (x v : ℂ) :
    preCov σ x v = fderiv ℝ (σ : ℂ → ℂ) x v + (σ x : ℂ) * connForm x v := rfl

/-- `∇` is smooth: it maps smooth sections to smooth `1`-forms. -/
instance preCov_contMDiff : CovariantDerivative.ContMDiffCovariantDerivative preCov ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp [ContinuousLinearMap.inCoordinates]
  rw [contMDiff_trivial_iff] at hσ
  have hσ' : ContDiff ℝ ∞ (σ : ℂ → ℂ) := hσ.of_le le_self_add
  have h : ContDiff ℝ ∞ fun x => fderiv ℝ (σ : ℂ → ℂ) x + (σ x : ℂ) • connForm x :=
    (hσ.fderiv_right le_rfl).add (hσ'.smul connForm.contDiff)
  exact (h.contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ContinuousLinearMap.comp_id _)

/-- `∇` is metric: `⟨a σ, τ⟩ + ⟨σ, a τ⟩ = 0` since `a` is imaginary. -/
lemma pre_inner {σ τ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) (x v : ℂ) :
    fderiv ℝ (fun y => ⟪σ y, τ y⟫_ℂ) x v =
      ⟪fderiv ℝ σ x v + σ x * connForm x v, τ x⟫_ℂ +
        ⟪σ x, fderiv ℝ τ x v + τ x * connForm x v⟫_ℂ := by
  rw [flat_inner hσ hτ x v, inner_add_left, inner_add_right]
  simp only [RCLike.inner_apply', connForm_apply, map_mul, map_neg, map_div₀, conj_I,
    conj_ofReal, map_ofNat]
  ring

/-- Product rule for `y ↦ σ(y) a(y)(Y y)`. -/
lemma fderiv_mul_connForm {σ Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hY : ContDiff ℝ ∞ Y)
    (x v : ℂ) :
    fderiv ℝ (fun y => σ y * connForm y (Y y)) x v =
      fderiv ℝ σ x v * connForm x (Y x) +
        σ x * (connForm v (Y x) + connForm x (fderiv ℝ Y x v)) := by
  have h1 : HasFDerivAt (fun y => connForm y (Y y))
      (connForm.flip (Y x) + (connForm x).comp (fderiv ℝ Y x)) x := by
    have := connForm.hasFDerivAt.clm_apply (hY.differentiable (by simp) x).hasFDerivAt
    exact this.congr_fderiv (add_comm _ _)
  have h := (hσ.differentiable (by simp) x).hasFDerivAt.mul h1
  rw [show (fun y => σ y * connForm y (Y y)) = σ * fun y => connForm y (Y y) from rfl, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

lemma differentiableAt_cov {σ Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    DifferentiableAt ℝ (fun y => fderiv ℝ σ y (Y y)) x ∧
      DifferentiableAt ℝ (fun y => σ y * connForm y (Y y)) x :=
  ⟨((contDiff_infty_iff_fderiv.mp hσ).2.differentiable (by simp) x).clm_apply
      (hY.differentiable (by simp) x),
    (hσ.differentiable (by simp) x).mul
      ((connForm.differentiableAt).clm_apply (hY.differentiable (by simp) x))⟩

/-- The curvature of `∇ = d + a` is `da = −i ω₀`. -/
lemma pre_curvature {σ X Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    (fderiv ℝ (fun y => fderiv ℝ σ y (Y y) + σ y * connForm y (Y y)) x (X x) +
        (fderiv ℝ σ x (Y x) + σ x * connForm x (Y x)) * connForm x (X x)) -
      (fderiv ℝ (fun y => fderiv ℝ σ y (X y) + σ y * connForm y (X y)) x (Y x) +
        (fderiv ℝ σ x (X x) + σ x * connForm x (X x)) * connForm x (Y x)) -
      (fderiv ℝ σ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) +
        σ x * connForm x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x))) =
      -(Complex.I * (omega0 (X x) (Y x) : ℂ)) * σ x := by
  have hfl := flat_curvature hσ hX hY x
  obtain ⟨dY1, dY2⟩ := differentiableAt_cov hσ hY x
  obtain ⟨dX1, dX2⟩ := differentiableAt_cov hσ hX x
  rw [fderiv_fun_add dY1 dY2, fderiv_fun_add dX1 dX2, add_apply, add_apply,
    fderiv_mul_connForm hσ hY, fderiv_mul_connForm hσ hX]
  simp only [connForm_apply, map_sub, omega0_apply] at hfl ⊢
  push_cast
  linear_combination hfl

/-- The prequantum line bundle of the plane `(ℝ², dx ∧ dy)`: the trivial Hermitian line bundle
`ℂ × ℂ → ℂ` with `∇ = d − (i/2)(x dy − y dx)`, of curvature `F_∇ = −i ω₀`.
Catalogue: qt-con-prequantum-line-bundle-on-a-symplectic-manifold. -/
def planePrequantum : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) omegaField where
  cov := preCov
  contMDiff_cov := preCov_contMDiff
  finrank_eq_one _ := Module.finrank_self ℂ
  contMDiff_smul c σ hσ := by
    rw [contMDiff_trivial_iff] at hσ ⊢
    exact hσ.const_smul c
  cov_smul c σ hσ x v := by
    rw [contMDiff_trivial_iff] at hσ
    change fderiv ℝ (c • (σ : ℂ → ℂ)) x v + (c * σ x) * connForm x v =
      c * (fderiv ℝ (σ : ℂ → ℂ) x v + (σ x : ℂ) * connForm x v)
    rw [fderiv_const_smul (hσ.differentiable (by simp) x)]
    change c * fderiv ℝ (σ : ℂ → ℂ) x v + (c * σ x) * connForm x v = _
    ring
  contMDiff_inner σ τ hσ hτ := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [contMDiff_iff_contDiff]
    exact hσ.inner ℂ hτ
  cov_inner σ τ hσ hτ x v := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [mfderiv_eq_fderiv]
    exact pre_inner hσ hτ x v
  curvature σ X Y hσ hX hY x := by
    rw [contMDiff_trivial_iff] at hσ
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    rw [mlieBracket_apply]
    exact pre_curvature hσ hX hY x

/-- `D e^{−|z|²/4}(x) v = −½ Re(x̄ v) e^{−|x|²/4}`. -/
lemma fderiv_gaussian_apply (x v : ℂ) :
    fderiv ℝ (fun z : ℂ => ((Real.exp (-(‖z‖ ^ 2 / 4)) : ℝ) : ℂ)) x v =
      ((Real.exp (-(‖x‖ ^ 2 / 4)) * (-(2 * (x.re * v.re + x.im * v.im)) / 4) : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (fderiv ℝ (fun z : ℂ => ‖z‖ ^ 2) x) x :=
    ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have h3 := ofRealCLM.hasFDerivAt.comp x ((h1.mul_const (4 : ℝ)⁻¹).neg).exp
  have h4 : HasFDerivAt (fun z : ℂ => ((Real.exp (-(‖z‖ ^ 2 * 4⁻¹)) : ℝ) : ℂ)) _ x := h3
  simp only [div_eq_mul_inv]
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ofRealCLM_apply, smul_apply,
    neg_apply, Pi.neg_apply, fderiv_normSq_apply, smul_eq_mul]
  congr 1
  ring

/-- Value case (sign): for `F_∇ = −iω₀`, `J = i` and `∇_{Jv} s = i ∇_v s`, the frame
`s(z) = e^{−|z|²/4}` of the plane's prequantum bundle is holomorphic (`∇_v s = −½ x̄ v s`): a
decaying holomorphic frame, so the bundle is positive for the library's conventions.
Catalogue: qt-con-prequantum-line-bundle-on-a-symplectic-manifold. -/
theorem gaussian_mem_holomorphicSections :
    (fun z => ((Real.exp (-(‖z‖ ^ 2 / 4)) : ℝ) : ℂ) : Π z : ℂ, Trivial ℂ ℂ z) ∈
      holomorphicSections fsKahler planePrequantum := by
  refine ⟨contMDiff_trivial_iff.mpr ?_, fun x v => ?_⟩
  · exact ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).div_const 4).neg)
  have key : ∀ w : ℂ, preCov (fun z => ((Real.exp (-(‖z‖ ^ 2 / 4)) : ℝ) : ℂ)) x (Complex.I * w) =
      Complex.I * preCov (fun z => ((Real.exp (-(‖z‖ ^ 2 / 4)) : ℝ) : ℂ)) x w := by
    intro v
    rw [preCov_apply, preCov_apply, fderiv_gaussian_apply, fderiv_gaussian_apply,
      connForm_apply, connForm_apply, omega0_apply, omega0_apply]
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  exact key v

end QT.Witnesses.Geometry.Manifold.FlatConnection.SUnModuli

