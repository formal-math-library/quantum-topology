/-
Tests for sections of a Hermitian line bundle with connection.
-/
import Canon.Published3.Gauge.LineBundle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for covariant derivatives of sections

* Gauge covariance: when `dχ` is added to the one-form and the section is multiplied by `exp (i χ)`,
  the derivative and the Laplacian are multiplied by `exp (i χ)`, and the energy density is kept.
* The derivative is compatible with the Hermitian metric, and derivatives in two directions commute
  up to the curvature `-i da`.
* Bochner's formula: half the Laplacian of `|u|²` is `Re ⟨Δ u, u⟩ + |∇ u|²`.
* For the one-form `0` the Laplacian is the ordinary one.
* Examples: a parallel plane wave, and the ground state of a constant magnetic field.
-/

namespace Published3.Gauge.LineBundleTest

open scoped ComplexConjugate ContDiff
open Complex (I exp)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → E →L[ℝ] ℝ}
  {χ : E → ℝ} {u w : E → ℂ} {x : E}

/-- A gauge transformation multiplies the covariant derivative by `exp (i χ)`. -/
theorem sectionDerivative_gauge (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x)
    (v : E) : sectionDerivative (fun y => a y + fderiv ℝ χ y) v (fun y => exp (χ y * I) * u y) x =
      exp (χ x * I) * sectionDerivative a v u x := by
  have h1 : HasFDerivAt (fun y => (χ y : ℂ) * I) (I • Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt).mul_const I
  have h2 := h1.cexp.mul hu.hasFDerivAt
  simp only [sectionDerivative]
  rw [show (fun y => exp (χ y * I) * u y) = (fun y => exp (χ y * I)) * u from rfl, h2.fderiv]
  simp
  ring

/-- The covariant derivative is compatible with the Hermitian scalar product. -/
theorem fderiv_conj_mul (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (v : E) :
    fderiv ℝ (fun y => conj (u y) * w y) x v =
      conj (sectionDerivative a v u x) * w x + conj (u x) * sectionDerivative a v w x := by
  have h : HasFDerivAt (fun y => conj (u y)) _ x :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp x hu.hasFDerivAt
  rw [show (fun y => conj (u y) * w y) = (fun y => conj (u y)) * w from rfl,
    (h.mul hw.hasFDerivAt).fderiv]
  simp [sectionDerivative]
  ring

/-- The derivative of a covariant derivative. -/
theorem hasFDerivAt_sectionDerivative (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 2 u x)
    (w : E) : HasFDerivAt (sectionDerivative a w u) ((fderiv ℝ (fderiv ℝ u) x).flip w -
      ((I * a x w) • fderiv ℝ u x +
        u x • I • Complex.ofRealCLM.comp ((fderiv ℝ a x).flip w))) x := by
  have h1 : HasFDerivAt (fun y => fderiv ℝ u y w) ((fderiv ℝ (fderiv ℝ u) x).flip w) x :=
    (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y => a y w) ((fderiv ℝ a x).flip w) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x ha.hasFDerivAt
  exact h1.sub (((Complex.ofRealCLM.hasFDerivAt.comp x h2).const_mul I).mul
    (hu.differentiableAt (by simp)).hasFDerivAt)

/-- Covariant derivatives in two directions commute up to the curvature `-i da`. -/
theorem sectionDerivative_comm (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    sectionDerivative a v (sectionDerivative a w u) x -
        sectionDerivative a w (sectionDerivative a v u) x =
      -I * (fderiv ℝ a x v w - fderiv ℝ a x w v) * u x := by
  have h := (hu.isSymmSndFDerivAt (by simp)).eq v w
  change fderiv ℝ (sectionDerivative a w u) x v - I * a x v * sectionDerivative a w u x -
    (fderiv ℝ (sectionDerivative a v u) x w - I * a x w * sectionDerivative a v u x) = _
  rw [(hasFDerivAt_sectionDerivative ha hu w).fderiv,
    (hasFDerivAt_sectionDerivative ha hu v).fderiv]
  simp [sectionDerivative, h]
  ring

end General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
  {χ : (ι → ℝ) → ℝ} {u : (ι → ℝ) → ℂ}

/-- A gauge transformation multiplies the covariant Laplacian by `exp (i χ)`. -/
theorem sectionLaplacian_gauge (ha : ContDiff ℝ 1 a) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u)
    (x : ι → ℝ) :
    sectionLaplacian (fun y => a y + fderiv ℝ χ y) (fun y => exp (χ y * I) * u y) x =
      exp (χ x * I) * sectionLaplacian a u x := by
  rw [sectionLaplacian, sectionLaplacian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := hasFDerivAt_sectionDerivative (ha.differentiable (by simp) x) hu.contDiffAt
    (Pi.single k 1)
  rw [← sectionDerivative_gauge (hχ.differentiable (by simp) x) h.differentiableAt]
  exact congrArg (fun f => sectionDerivative _ _ f x) (funext fun y =>
    sectionDerivative_gauge (hχ.differentiable (by simp) y) (hu.differentiable (by simp) y) _)

/-- A gauge transformation keeps the energy density. -/
theorem gradientEnergyDensity_gauge {x : ι → ℝ} (hχ : DifferentiableAt ℝ χ x)
    (hu : DifferentiableAt ℝ u x) :
    gradientEnergyDensity (fun y => a y + fderiv ℝ χ y) (fun y => exp (χ y * I) * u y) x =
      gradientEnergyDensity a u x := by
  simp only [gradientEnergyDensity, sectionDerivative_gauge hχ hu, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Bochner's formula** for the Laplacian of the squared length of a section. -/
theorem sum_fderiv_normSq (ha : ContDiff ℝ 1 a) (hu : ContDiff ℝ 2 u) (x : ι → ℝ) :
    ∑ k, fderiv ℝ (fun y => fderiv ℝ (fun z => Complex.normSq (u z)) y (Pi.single k 1)) x
        (Pi.single k 1) =
      2 * (conj (u x) * sectionLaplacian a u x).re + 2 * gradientEnergyDensity a u x := by
  have hre (c : ℝ) {f : (ι → ℝ) → ℂ} {y v : ι → ℝ} (hf : DifferentiableAt ℝ f y) :
      fderiv ℝ (fun z => c * (f z).re) y v = c * (fderiv ℝ f y v).re := by
    rw [show (fun z => c * (f z).re) = (c • Complex.reCLM) ∘ f from rfl,
      ((c • Complex.reCLM).hasFDerivAt.comp y hf.hasFDerivAt).fderiv]
    rfl
  have hdu := hu.differentiable (by simp)
  have hdu' (k : ι) : Differentiable ℝ (sectionDerivative a (Pi.single k 1) u) := fun y =>
    (hasFDerivAt_sectionDerivative (ha.differentiable (by simp) y) hu.contDiffAt _).differentiableAt
  have hd {f g : (ι → ℝ) → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
      Differentiable ℝ fun y => conj (f y) * g y :=
    (Complex.conjCLE.differentiable.comp hf).mul hg
  have h1 (k : ι) : (fun y => fderiv ℝ (fun z => Complex.normSq (u z)) y (Pi.single k 1)) =
      fun y => 2 * (conj (u y) * sectionDerivative a (Pi.single k 1) u y).re := by
    funext y
    have h : (fun z => Complex.normSq (u z)) = fun z => 1 * (conj (u z) * u z).re :=
      funext fun z => by simp [Complex.normSq_apply]
    rw [h, hre 1 (hd hdu hdu y), fderiv_conj_mul (a := a) (hdu y) (hdu y)]
    simp
    ring
  rw [sectionLaplacian, gradientEnergyDensity, Finset.mul_sum, Complex.re_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, hre 2 (hd hdu (hdu' k) x), fderiv_conj_mul (a := a) (hdu x) (hdu' k x), Complex.add_re,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

open Laplacian in
/-- For the trivial connection the covariant Laplacian is the Laplacian. -/
theorem sectionLaplacian_zero (hu : ContDiff ℝ 2 u) (x : ι → ℝ) :
    sectionLaplacian (fun _ => 0) u x =
      Δ (fun y : EuclideanSpace ℝ ι => u y.ofLp) (WithLp.toLp 2 x) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ := (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ ι => u y.ofLp) =
      fun y => (fderiv ℝ u (L y)).comp L := funext fun y =>
    ((hu.differentiable (by simp) (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have h2 (v w : EuclideanSpace ℝ ι) : fderiv ℝ (fun y => (fderiv ℝ u (L y)).comp L)
      (WithLp.toLp 2 x) v w = fderiv ℝ (fderiv ℝ u) x (L v) (L w) := by
    have h3 : HasFDerivAt (fun y => fderiv ℝ u (L y)) ((fderiv ℝ (fderiv ℝ u) x).comp L)
        (WithLp.toLp 2 x) :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x).hasFDerivAt.comp
        (WithLp.toLp 2 x) L.hasFDerivAt
    rw [(h3.clm_comp (hasFDerivAt_const L _)).fderiv]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : L (EuclideanSpace.basisFun ι ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [iteratedFDeriv_two_apply, h1, h2]
  change fderiv ℝ (sectionDerivative (fun _ => 0) (Pi.single k 1) u) x (Pi.single k 1) -
      I * ((0 : ℝ) : ℂ) * _ = fderiv ℝ (fderiv ℝ u) x (L (EuclideanSpace.basisFun ι ℝ k))
        (L (EuclideanSpace.basisFun ι ℝ k))
  rw [h3]
  rw [(hasFDerivAt_sectionDerivative (differentiableAt_const _) hu.contDiffAt _).fderiv]
  simp

/-! ### Examples -/

/-- The derivative of a function of the first coordinate. -/
theorem fderiv_coordinate {f : ℝ → ℂ} {f' : ℂ} {x : Fin 3 → ℝ} (hf : HasDerivAt f f' (x 0))
    (v : Fin 3 → ℝ) : fderiv ℝ (fun y : Fin 3 → ℝ => f (y 0)) x v = v 0 * f' := by
  rw [show (fun y : Fin 3 → ℝ => f (y 0)) = f ∘ fun y => y 0 from rfl,
    (hf.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x)).fderiv]
  simp

/-- The constant section `1`, for the constant one-form `dx₀`. -/
theorem sectionDerivative_one (v x : Fin 3 → ℝ) :
    sectionDerivative (fun _ => ContinuousLinearMap.proj 0) v (fun _ => 1) x = -(v 0 * I) := by
  simp [sectionDerivative, mul_comm]

/-- The covariant Laplacian of the constant section `1`, for the constant one-form `dx₀`. -/
theorem sectionLaplacian_one (x : Fin 3 → ℝ) :
    sectionLaplacian (fun _ => ContinuousLinearMap.proj 0) (fun _ => 1) x = -1 := by
  simp only [sectionLaplacian, Fin.sum_univ_three, funext (sectionDerivative_one _)]
  simp [sectionDerivative]

/-- The plane wave `exp (i x₀)` is parallel for the constant one-form `dx₀`. -/
theorem sectionDerivative_wave (v x : Fin 3 → ℝ) :
    sectionDerivative (fun _ => ContinuousLinearMap.proj 0) v (fun y => exp (y 0 * I)) x = 0 := by
  have h : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (x 0 * I) * (1 * I)) (x 0) :=
    ((Complex.ofRealCLM.hasDerivAt (x := x 0)).mul_const I).cexp
  rw [sectionDerivative, fderiv_coordinate h]
  simp
  ring

/-- The derivative of `exp (-t² / 2)`. -/
theorem hasDerivAt_ground (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-(t : ℂ) ^ 2 / 2))
    (exp (-(t : ℂ) ^ 2 / 2) * (-(2 * t) / 2)) t := by
  simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).pow 2).neg.div_const 2).cexp

/-- The section `exp (-x₀² / 2)` in the constant magnetic field `dx₀ ∧ dx₁`. -/
theorem sectionDerivative_ground (v x : Fin 3 → ℝ) :
    sectionDerivative (fun y => y 0 • ContinuousLinearMap.proj 1) v
      (fun y => exp (-(y 0 : ℂ) ^ 2 / 2)) x =
        -(x 0 * (v 0 + v 1 * I)) * exp (-(x 0 : ℂ) ^ 2 / 2) := by
  rw [sectionDerivative, fderiv_coordinate (hasDerivAt_ground _)]
  simp
  ring

/-- In the constant magnetic field `dx₀ ∧ dx₁` the section `exp (-x₀² / 2)` is an eigenfunction of
the covariant Laplacian with eigenvalue `-1`. -/
theorem sectionLaplacian_ground (x : Fin 3 → ℝ) :
    sectionLaplacian (fun y => y 0 • ContinuousLinearMap.proj 1)
      (fun y => exp (-(y 0 : ℂ) ^ 2 / 2)) x = -exp (-(x 0 : ℂ) ^ 2 / 2) := by
  have h (c : ℂ) : HasDerivAt (fun t : ℝ => -(t * c) * exp (-(t : ℂ) ^ 2 / 2))
      (-(1 * c) * exp (-(x 0 : ℂ) ^ 2 / 2) +
        -(x 0 * c) * (exp (-(x 0 : ℂ) ^ 2 / 2) * (-(2 * x 0) / 2))) (x 0) :=
    ((Complex.ofRealCLM.hasDerivAt (x := x 0)).mul_const c).neg.mul (hasDerivAt_ground _)
  simp only [sectionLaplacian, Fin.sum_univ_three, funext (sectionDerivative_ground _)]
  simp only [sectionDerivative, fderiv_coordinate (h _)]
  simp
  ring_nf
  simp

/-- The energy density of this section is `2 x₀² exp (-x₀²)`. -/
theorem gradientEnergyDensity_ground (x : Fin 3 → ℝ) :
    gradientEnergyDensity (fun y => y 0 • ContinuousLinearMap.proj 1)
      (fun y => exp (-(y 0 : ℂ) ^ 2 / 2)) x = 2 * x 0 ^ 2 * Real.exp (-x 0 ^ 2) := by
  have h : ‖exp (-(x 0 : ℂ) ^ 2 / 2)‖ ^ 2 = Real.exp (-x 0 ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    norm_cast
    ring_nf
  simp only [gradientEnergyDensity, Fin.sum_univ_three, sectionDerivative_ground, norm_mul,
    norm_neg, mul_pow, h]
  simp
  ring

end Published3.Gauge.LineBundleTest
