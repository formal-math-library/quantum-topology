/-
Tests for the Seiberg-Witten configurations of vortices.
-/
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.SolidTorus.Equations
import Canon.Published5.SeibergWittenVortex

/-!
# Tests for the configurations of vortices

The length and the type of the spinor.  On three-space with the frame of a solid torus with a
rotationally symmetric metric and a twist `s`, the configuration of a pair `(B, α)` solves the Dirac
equation exactly when `α` is parallel along the core and holomorphic across it for `B`.  In the flat
case the vortex `2 √r exp (φ / 2) z ^ k` with a radial profile `φ` solves the Seiberg-Witten equations
for the perturbation `r e¹ ∧ e²` exactly when `φ` solves the vortex equation
`4 (φ' + σ φ'') = r (σ ^ k exp φ - 1)`, with `σ` the square of the distance from the core.
-/

noncomputable section

namespace Published5

open scoped Manifold ContDiff Quaternion
open Set Manifold SeibergWitten SeibergWitten.SolidTorus

section Spinor

/-- The product of a complex number and a spinor in coordinates, for the complex structure of the
first direction. -/
theorem spinorSMul_single_zero (c : ℂ) (p : ℍ[ℝ]) :
    (spinorSMul (Pi.single 0 1) c p).re = c.re * p.re + c.im * p.imI ∧
    (spinorSMul (Pi.single 0 1) c p).imI = c.re * p.imI - c.im * p.re ∧
    (spinorSMul (Pi.single 0 1) c p).imJ = c.re * p.imJ - c.im * p.imK ∧
    (spinorSMul (Pi.single 0 1) c p).imK = c.re * p.imK + c.im * p.imJ := by
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [spinorSMul, q₀, q₁, q₂, q₃] <;> ring

/-- The spinors of the first summand, the complex multiples of the quaternion `1`. -/
def firstSummand : ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => spinorSMul (Pi.single 0 1) c 1
      map_add' := fun c d => by
        simp only [spinorSMul, Complex.add_re, Complex.add_im, Quaternion.coe_add, add_smul]
        rw [← mul_add]
        congr 1
        abel
      map_smul' := fun t c => by
        simp only [spinorSMul, Complex.smul_re, Complex.smul_im, smul_eq_mul, Quaternion.coe_mul,
          mul_smul, RingHom.id_apply, one_mul, smul_sub, Quaternion.coe_mul_eq_smul] }

theorem firstSummand_re (c : ℂ) : (firstSummand c).re = c.re :=
  (spinorSMul_single_zero c 1).1.trans (by simp)

theorem firstSummand_imI (c : ℂ) : (firstSummand c).imI = -c.im :=
  (spinorSMul_single_zero c 1).2.1.trans (by simp)

theorem firstSummand_imJ (c : ℂ) : (firstSummand c).imJ = 0 :=
  (spinorSMul_single_zero c 1).2.2.1.trans (by simp)

theorem firstSummand_imK (c : ℂ) : (firstSummand c).imK = 0 :=
  (spinorSMul_single_zero c 1).2.2.2.trans (by simp)

variable {M : Type*} (α : M → ℂ) (x : M)

theorem vortexSpinor_eq : vortexSpinor α x = firstSummand (α x) := rfl

/-- The spinor is as long as the section. -/
theorem normSq_vortexSpinor : Quaternion.normSq (vortexSpinor α x) = ‖α x‖ ^ 2 := by
  rw [vortexSpinor_eq, Quaternion.normSq_def', firstSummand_re, firstSummand_imI, firstSummand_imJ,
    firstSummand_imK, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The spinor lies in the summand on which Clifford multiplication by the direction of the core
is `-i`. -/
theorem clifford_vortexSpinor :
    clifford (Pi.single 0 1) (vortexSpinor α x) =
      spinorSMul (Pi.single 0 1) (-Complex.I) (vortexSpinor α x) := by
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  obtain ⟨g0, g1, g2, g3⟩ := spinorSMul_single_zero (-Complex.I) (vortexSpinor α x)
  have h2 : (vortexSpinor α x).imJ = 0 := firstSummand_imJ _
  have h3 : (vortexSpinor α x).imK = 0 := firstSummand_imK _
  ext
  · simp [g0, clifford, q₀, q₁, q₂, q₃]
  · simp [g1, clifford, q₀, q₁, q₂, q₃]
  · simp [g2, clifford, q₀, q₁, q₂, q₃, h3]
  · simp [g3, clifford, q₀, q₁, q₂, q₃, h2]

/-- Multiplying the section by a complex function multiplies the spinor by it. -/
theorem vortexSpinor_mul (c : M → ℂ) :
    vortexSpinor (fun x => c x * α x) x =
      spinorSMul (Pi.single 0 1) (c x) (vortexSpinor α x) := by
  obtain ⟨g0, g1, g2, g3⟩ := spinorSMul_single_zero (c x) (vortexSpinor α x)
  have h : ∀ β : M → ℂ, (vortexSpinor β x).re = (β x).re ∧ (vortexSpinor β x).imI = -(β x).im ∧
      (vortexSpinor β x).imJ = 0 ∧ (vortexSpinor β x).imK = 0 := fun β =>
    ⟨firstSummand_re _, firstSummand_imI _, firstSummand_imJ _, firstSummand_imK _⟩
  obtain ⟨h0, h1, h2, h3⟩ := h α
  obtain ⟨k0, k1, k2, k3⟩ := h fun x => c x * α x
  ext
  · rw [g0, h0, h1, k0, Complex.mul_re]
    ring
  · rw [g1, h0, h1, k1, Complex.mul_im]
    ring
  · rw [g2, h2, h3, k2]
    ring
  · rw [g3, h2, h3, k3]
    ring

end Spinor

section SolidTorus

variable {q : ℝ → ℝ} (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {s : ℝ}

include hqs hq in
/-- The connection form of the planes orthogonal to the core. -/
theorem frameLeviCivitaCoeff_torusFrame (i : Fin 3) (y : Fin 3 → ℝ) :
    frameLeviCivitaCoeff (isLocalFrameOn_torusFrame (s := s) hqs hq) i 1 2 y =
      spinScalar q s y i :=
  congrArg QuaternionAlgebra.imI (spinCoeff_torusFrame (s := s) hqs hq i y)

/-- The covariant derivative of a spinor of the first summand. -/
theorem torusCovDeriv_firstSummand (a c : ℝ) (p d : ℂ) :
    torusCovDeriv a c (firstSummand p) (firstSummand d) =
      firstSummand (d + ((a - c) / 2 : ℝ) * Complex.I * p) := by
  ext <;> simp [firstSummand_re, firstSummand_imI, firstSummand_imJ, firstSummand_imK]
  ring

/-- On the first summand the Dirac equation asks for a section which is parallel along the core and
holomorphic across it. -/
theorem diracSum_firstSummand {A : Fin 3 → ℂ} :
    diracSum (fun i => firstSummand (A i)) = 0 ↔ A 0 = 0 ∧ A 1 + Complex.I * A 2 = 0 := by
  refine QuaternionAlgebra.ext_iff.trans ?_
  rw [Complex.ext_iff, Complex.ext_iff]
  simp [diracSum, firstSummand_re, firstSummand_imI, firstSummand_imJ, firstSummand_imK]
  rw [and_comm (a := (A 0).re = 0) (b := (A 0).im = 0), and_assoc]

/-- The derivative at `y` along `e i` of the section `α`, for the connection `d + i b`. -/
def sectionDeriv (q : ℝ → ℝ) (s : ℝ) (b : (Fin 3 → ℝ) → Fin 3 → ℝ) (α : (Fin 3 → ℝ) → ℂ)
    (y : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  fderiv ℝ α y (frameField q s i y) + b y i * Complex.I * α y

variable {b : (Fin 3 → ℝ) → Fin 3 → ℝ} {α : (Fin 3 → ℝ) → ℂ} {y : Fin 3 → ℝ}

include hqs hq in
/-- The sum of the three covariant derivatives of the spinor. -/
theorem diracSum_vortex (hα : DifferentiableAt ℝ α y) :
    let a := vortexGauge (isLocalFrameOn_torusFrame (s := s) hqs hq) b
    diracSum (fun i => torusCovDeriv (a y i) (spinScalar q s y i) (vortexSpinor α y)
      (frameDeriv (torusFrame q s) i (vortexSpinor α) y)) = 0 ↔
        sectionDeriv q s b α y 0 = 0 ∧
          sectionDeriv q s b α y 1 + Complex.I * sectionDeriv q s b α y 2 = 0 := by
  intro a
  have hψ : ∀ i, frameDeriv (torusFrame q s) i (vortexSpinor α) y =
      firstSummand (fderiv ℝ α y (frameField q s i y)) := fun i => by
    have h : HasFDerivAt (vortexSpinor α) (firstSummand.comp (fderiv ℝ α y)) y :=
      firstSummand.hasFDerivAt.comp y hα.hasFDerivAt
    rw [frameDeriv_torusFrame, h.fderiv]
    rfl
  rw [← diracSum_firstSummand]
  simp only [hψ, vortexSpinor_eq, torusCovDeriv_firstSummand, a, vortexGauge,
    frameLeviCivitaCoeff_torusFrame hqs hq, sectionDeriv]
  have e : ∀ i, (((spinScalar q s y i + 2 * b y i - spinScalar q s y i) / 2 : ℝ) : ℂ) = b y i :=
    fun i => by
      congr 1
      ring
  simp only [e]

/-- **The Dirac equation for the configuration of a pair `(B, α)`** says that `α` is parallel along
the core and holomorphic across it, for every rotationally symmetric metric on the disc and every
twist. -/
theorem dirac_vortex_eq_zero_iff (hα : DifferentiableAt ℝ α y) :
    dirac (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y
      (vortexGauge (isLocalFrameOn_torusFrame (s := s) hqs hq) b y) (vortexSpinor α y)
      (fun i => frameDeriv (torusFrame q s) i (vortexSpinor α) y) = 0 ↔
        sectionDeriv q s b α y 0 = 0 ∧
          sectionDeriv q s b α y 1 + Complex.I * sectionDeriv q s b α y 2 = 0 := by
  refine Iff.trans (iff_of_eq (congrArg (· = 0) ?_)) (diracSum_vortex (s := s) (b := b) hqs hq hα)
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  simp only [dirac, spinorDeriv_torusFrame hqs hq, Fin.sum_univ_three, diracSum]
  ext <;> simp [clifford, q₀, q₁, q₂, q₃] <;> ring

end SolidTorus

section Flat

variable {r s : ℝ} {k : ℕ} {φ : ℝ → ℝ}

/-- The flat frame of three-space which turns with speed `s` along the first axis. -/
abbrev turningFrame (s : ℝ) (i : Fin 3) (y : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  torusFrame (fun _ => 1) s i y

theorem isLocalFrameOn_turningFrame (s : ℝ) :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ (turningFrame s) univ :=
  isLocalFrameOn_torusFrame contDiff_const fun _ _ => one_pos

theorem scale_one (y : Fin 3 → ℝ) : scale (fun _ => 1) y = 1 := by
  simp [scale, radialScale]

theorem scaleDeriv_one (i : Fin 3) (y : Fin 3 → ℝ) : scaleDeriv (fun _ => 1) i y = 0 := by
  have : radialScale (fun _ => (1 : ℝ)) = fun _ => 1 := by funext σ; simp [radialScale]
  simp [scaleDeriv, this]

/-- The complex coordinate of the planes orthogonal to the first axis. -/
def planeCoordinate (y : Fin 3 → ℝ) : ℂ := ⟨y 1, y 2⟩

/-- The section `2 √r exp (φ / 2) z ^ k` of a vortex with all its zeros on the core, for a radial
profile `φ`. -/
def radialSection (r : ℝ) (k : ℕ) (φ : ℝ → ℝ) (y : Fin 3 → ℝ) : ℂ :=
  2 * √r * Real.exp (φ (coreDistSq y) / 2) * planeCoordinate y ^ k

/-- The connection for which this section is holomorphic, and parallel along the core. -/
def radialConnection (s : ℝ) (k : ℕ) (φ : ℝ → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![k * s, -(y 2 * deriv φ (coreDistSq y)), y 1 * deriv φ (coreDistSq y)]

/-- The differential of a radial profile. -/
theorem fderiv_profile (hφ : Differentiable ℝ φ) (y ξ : Fin 3 → ℝ) :
    fderiv ℝ (fun y => φ (coreDistSq y)) y ξ =
      deriv φ (coreDistSq y) * (2 * y 1 * ξ 1 + 2 * y 2 * ξ 2) := by
  have h : HasFDerivAt (fun y => φ (coreDistSq y)) _ y :=
    (hφ (coreDistSq y)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_coreDistSq y)
  rw [h.fderiv]
  simp
  ring

/-- The square of the length of the section is `4 r |τ|²` for `τ = exp (φ / 2) z ^ k`. -/
theorem norm_radialSection_sq (hr : 0 ≤ r) (y : Fin 3 → ℝ) : ‖radialSection r k φ y‖ ^ 2 =
    4 * r * (Real.exp (φ (coreDistSq y)) * coreDistSq y ^ k) := by
  have hw : ‖planeCoordinate y‖ ^ 2 = coreDistSq y := by
    rw [Complex.sq_norm, Complex.normSq_apply, coreDistSq, planeCoordinate]
    simp [pow_two]
  have h2 : Real.exp (φ (coreDistSq y) / 2) ^ 2 = Real.exp (φ (coreDistSq y)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [radialSection, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_ofNat, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr, h2, ← pow_mul, mul_comm k,
    pow_mul, hw]
  ring

/-- The differential of the section. -/
theorem hasFDerivAt_radialSection (hφ : Differentiable ℝ φ) (y : Fin 3 → ℝ) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] ℂ, HasFDerivAt (radialSection r k φ) L y ∧
      ∀ ξ, L ξ = 2 * √r * Real.exp (φ (coreDistSq y) / 2) *
        ((deriv φ (coreDistSq y) * (y 1 * ξ 1 + y 2 * ξ 2) : ℝ) * planeCoordinate y ^ k +
          k * planeCoordinate y ^ (k - 1) * planeCoordinate ξ) := by
  have h0 : HasFDerivAt planeCoordinate (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2))) y := by
    refine (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).prod
        (ContinuousLinearMap.proj 2))).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    apply Complex.ext <;> simp [planeCoordinate]
  have h1 : HasFDerivAt (fun y => ((Real.exp (φ (coreDistSq y) / 2) : ℝ) : ℂ)) _ y :=
    Complex.ofRealCLM.hasFDerivAt.comp y ((((hφ (coreDistSq y)).hasDerivAt.comp_hasFDerivAt y
      (hasFDerivAt_coreDistSq y)).mul_const (2⁻¹ : ℝ)).exp)
  have h3 := (h1.mul (h0.pow k)).const_mul (2 * √r : ℂ)
  refine ⟨_, h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_), fun ξ => ?_⟩
  · simp [radialSection, mul_assoc]
  · have e : (Complex.equivRealProdCLM.symm (ξ 1, ξ 2) : ℂ) = planeCoordinate ξ := by
      apply Complex.ext <;> simp [planeCoordinate]
    simp [e, div_eq_mul_inv]
    ring

/-- The section is parallel along the core and holomorphic across it. -/
theorem sectionDeriv_radial (hφ : Differentiable ℝ φ) (y : Fin 3 → ℝ) :
    let D := sectionDeriv (fun _ => 1) s (radialConnection s k φ) (radialSection r k φ) y
    D 0 = 0 ∧ D 1 + Complex.I * D 2 = 0 := by
  intro D
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_radialSection (r := r) (k := k) hφ y
  have hD : (k : ℂ) * planeCoordinate y ^ (k - 1) * planeCoordinate y =
      k * planeCoordinate y ^ k := by
    rcases k with _ | k
    · simp
    · simp [pow_succ, mul_assoc]
  have hz : planeCoordinate (frameField (fun _ => 1) s 0 y) =
      -(s * Complex.I * planeCoordinate y) := by
    apply Complex.ext <;> simp [planeCoordinate, frameField]
  have h1 : planeCoordinate (frameField (fun _ => 1) s 1 y) = 1 := by
    apply Complex.ext <;> simp [planeCoordinate, frameField, scale_one]
  have h2 : planeCoordinate (frameField (fun _ => 1) s 2 y) = Complex.I := by
    apply Complex.ext <;> simp [planeCoordinate, frameField, scale_one]
  constructor
  · simp only [D, sectionDeriv, hL.fderiv, hL', hz, radialConnection, radialSection]
    simp [frameField]
    linear_combination (-(2 * √r * Complex.exp (φ (coreDistSq y) / 2) * s * Complex.I)) * hD
  · simp only [D, sectionDeriv, hL.fderiv, hL', h1, h2, radialConnection, radialSection]
    simp [frameField, scale_one]
    ring_nf
    simp

/-- The connection on the determinant line bundle. -/
theorem vortexGauge_radial (y : Fin 3 → ℝ) :
    vortexGauge (isLocalFrameOn_turningFrame s) (radialConnection s k φ) y =
      ![s + 2 * (k * s), -(2 * y 2 * deriv φ (coreDistSq y)), 2 * y 1 * deriv φ (coreDistSq y)] := by
  funext i
  rw [vortexGauge, frameLeviCivitaCoeff_torusFrame contDiff_const fun _ _ => one_pos]
  fin_cases i <;> simp [radialConnection, spinScalar, scaleDeriv_one] <;> ring

/-- The derivatives of the gauge field of a radial profile. -/
theorem fderiv_vortexGauge (hφ : ContDiff ℝ 2 φ) (y ξ : Fin 3 → ℝ) :
    fderiv ℝ (vortexGauge (isLocalFrameOn_turningFrame s) (radialConnection s k φ)) y ξ =
      ![0, -(2 * ξ 2 * deriv φ (coreDistSq y) + 2 * y 2 * (deriv (deriv φ) (coreDistSq y) *
          (2 * y 1 * ξ 1 + 2 * y 2 * ξ 2))),
        2 * ξ 1 * deriv φ (coreDistSq y) + 2 * y 1 * (deriv (deriv φ) (coreDistSq y) *
          (2 * y 1 * ξ 1 + 2 * y 2 * ξ 2))] := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd : Differentiable ℝ (deriv φ) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ by
      rw [one_add_one_eq_two]; exact hφ)).2.2.differentiable (by norm_num)
  have h : vortexGauge (isLocalFrameOn_turningFrame s) (radialConnection s k φ) = _ :=
    funext vortexGauge_radial
  let g (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := (2 * y i) • deriv (deriv φ) (coreDistSq y) •
      ((2 * y 1) • ContinuousLinearMap.proj 1 + (2 * y 2) • ContinuousLinearMap.proj 2) +
    deriv φ (coreDistSq y) • (2 : ℝ) • ContinuousLinearMap.proj i
  have e (i : Fin 3) : HasFDerivAt (fun y => 2 * y i * deriv φ (coreDistSq y)) (g i) y :=
    ((hasFDerivAt_apply (𝕜 := ℝ) i y).const_mul (2 : ℝ)).mul
      ((hd (coreDistSq y)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_coreDistSq y))
  have h2 : HasFDerivAt (fun y => ![s + 2 * (k * s), -(2 * y 2 * deriv φ (coreDistSq y)),
      2 * y 1 * deriv φ (coreDistSq y)]) (ContinuousLinearMap.pi ![0, -g 2, g 1]) y := by
    refine hasFDerivAt_pi.2 fun j => ?_
    fin_cases j
    exacts [hasFDerivAt_const _ _, (e 2).neg, e 1]
  rw [h, h2.fderiv]
  funext j
  fin_cases j <;> simp [g] <;> ring

/-- The Seiberg-Witten map for the perturbation `r e¹ ∧ e²` at the configuration of the vortex of
degree `k` with the radial profile `φ`. -/
def vortexDefect (r s : ℝ) (k : ℕ) (φ : ℝ → ℝ) (y : Fin 3 → ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  let ψ := vortexSpinor (radialSection r k φ)
  let a := vortexGauge (isLocalFrameOn_turningFrame s) (radialConnection s k φ)
  seibergWittenAt (isLocalFrameOn_turningFrame s) (turningFrame s 0)
    (frameTwoForm (isLocalFrameOn_turningFrame s) fun _ => r • Pi.single 0 1) y
    ((ψ y, a y), fun i =>
      (frameDeriv (turningFrame s) i ψ y, frameDeriv (turningFrame s) i a y))

/-- **The configuration of a radial profile solves the Seiberg-Witten equations exactly when the
profile solves the vortex equation.** -/
theorem vortexDefect_eq_zero_iff (hr : 0 ≤ r) (hφ : ContDiff ℝ 2 φ) (y : Fin 3 → ℝ) :
    vortexDefect r s k φ y = 0 ↔
      4 * (deriv φ (coreDistSq y) + coreDistSq y * deriv (deriv φ) (coreDistSq y)) =
        r * (Real.exp (φ (coreDistSq y)) * coreDistSq y ^ k - 1) := by
  let ψ := vortexSpinor (radialSection r k φ)
  let a := vortexGauge (isLocalFrameOn_turningFrame s) (radialConnection s k φ)
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have ha : ∀ i, frameDeriv (turningFrame s) i a y = _ := fun i =>
    (frameDeriv_torusFrame i a y).trans (fderiv_vortexGauge hφ y _)
  have hn : Quaternion.normSq (ψ y) = 4 * r * (Real.exp (φ (coreDistSq y)) * coreDistSq y ^ k) :=
    (normSq_vortexSpinor _ y).trans (norm_radialSection_sq hr y)
  rw [Quaternion.normSq_def'] at hn
  have hJ : (ψ y).imJ = 0 := firstSummand_imJ _
  have hK : (ψ y).imK = 0 := firstSummand_imK _
  have hn' : (ψ y).re ^ 2 + (ψ y).imI ^ 2 =
      4 * r * (Real.exp (φ (coreDistSq y)) * coreDistSq y ^ k) := by
    have h : (ψ y).re ^ 2 + (ψ y).imI ^ 2 + (ψ y).imJ ^ 2 + (ψ y).imK ^ 2 = _ := hn
    rwa [hJ, hK, zero_pow two_ne_zero, add_zero, add_zero] at h
  have hσ : coreDistSq y = y 1 ^ 2 + y 2 ^ 2 := rfl
  refine (seibergWittenAt_torus_eq_zero_iff contDiff_const (fun _ _ => one_pos) y
    (fun j => frameTwoForm_apply_succ (isLocalFrameOn_turningFrame s) _ y j) (ψ y) (a y)
    (fun i => frameDeriv (turningFrame s) i ψ y)
    (fun i => frameDeriv (turningFrame s) i a y)).trans ?_
  obtain ⟨L, hL, -⟩ := hasFDerivAt_radialSection (r := r) (k := k) hφ1 y
  rw [and_iff_right ((diracSum_vortex contDiff_const (fun _ _ => one_pos)
    hL.differentiableAt).2 (sectionDeriv_radial hφ1 y))]
  simp only [ha, a, vortexGauge_radial]
  simp [frameField, scale_one, scaleDeriv_one, hJ, hK]
  rw [hn']
  constructor
  · rintro ⟨h, -, -⟩
    linear_combination h + 4 * deriv (deriv φ) (coreDistSq y) * hσ
  · intro h
    refine ⟨?_, by ring, by ring⟩
    linear_combination h - 4 * deriv (deriv φ) (coreDistSq y) * hσ

/-- The profile zero of degree zero gives a monopole, the constant spinor. -/
theorem vortexDefect_zero (hr : 0 ≤ r) (y : Fin 3 → ℝ) :
    vortexDefect r s 0 (fun _ => 0) y = 0 :=
  (vortexDefect_eq_zero_iff hr contDiff_const y).2 (by simp)

/-- The profile zero of positive degree gives no monopole: the equation fails on the core. -/
theorem vortexDefect_ne_zero (hr : 0 < r) (hk : k ≠ 0) :
    vortexDefect r s k (fun _ => 0) 0 ≠ 0 := fun h => by
  have h1 := (vortexDefect_eq_zero_iff hr.le contDiff_const 0).1 h
  simp [coreDistSq, hk, hr.ne'] at h1

end Flat

end Published5

end
