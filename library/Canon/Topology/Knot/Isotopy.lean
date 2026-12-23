import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Determinant

open Function Set Real
open scoped ContDiff Manifold

local notation "ℝ³" =>
  EuclideanSpace ℝ (Fin 3)

def IsSmoothCircleFamily
    (T : Set ℝ) (loop : ℝ → Circle → ℝ³) : Prop :=
  T.OrdConnected ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => loop q.1 (Circle.exp q.2)) (T ×ˢ univ)

structure ParametrizedKnot where
  toFun : Circle → ℝ³
  injective' : Injective toFun
  contDiff' : ContDiff ℝ ∞ fun s => toFun (Circle.exp s)
  deriv_ne_zero' : ∀ s, deriv (fun x => toFun (Circle.exp x)) s ≠ 0

structure ParametrizedLink (numComponents : ℕ) where
  toFun : Fin numComponents × Circle → ℝ³
  injective' : Injective toFun
  contDiff' : ∀ k, ContDiff ℝ ∞ fun s => toFun (k, Circle.exp s)
  deriv_ne_zero' : ∀ k s, deriv (fun x => toFun (k, Circle.exp x)) s ≠ 0

def Circle.IsDiffeoOfDegree
    (sgn : ℤˣ) (turn : Circle → Circle) : Prop :=
  ∃ lift : ℝ → ℝ, ContDiff ℝ ∞ lift ∧
    (∀ s, 0 < ((sgn : ℤ) : ℝ) * deriv lift s) ∧
    (∀ s, lift (s + 2 * π) = lift s + (sgn : ℤ) * (2 * π)) ∧
    ∀ s, turn (Circle.exp s) = Circle.exp (lift s)

namespace ParametrizedKnot

instance :
    FunLike ParametrizedKnot Circle ℝ³ where
  coe := toFun
  coe_injective k l h := by
    obtain ⟨a, _, _, _⟩ := k
    obtain ⟨b, _, _, _⟩ := l
    have same : a = b := h
    subst same
    rfl

noncomputable def standardCircle :
    ParametrizedKnot where
  toFun ζ :=
    !₂[Complex.re ζ, Complex.im ζ, 0]
  injective' u v h := by
    have first := congrArg (fun p : ℝ³ => p 0) h
    have second := congrArg (fun p : ℝ³ => p 1) h
    exact Circle.ext (Complex.ext first second)
  contDiff' := by
    simp only [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Circle.coe_exp]
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · change ContDiff ℝ ∞ fun s : ℝ => cos s
      fun_prop
    · change ContDiff ℝ ∞ fun s : ℝ => sin s
      fun_prop
    · change ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ)
      fun_prop
  deriv_ne_zero' a := by
    simp only [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Circle.coe_exp]
    intro stall
    have coords : HasDerivAt (fun s : ℝ => ![cos s, sin s, 0]) ![-sin a, cos a, 0] a := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hasDerivAt_cos a
      · exact hasDerivAt_sin a
      · exact hasDerivAt_const a (0 : ℝ)
    have motion : HasDerivAt (fun s : ℝ => !₂[cos s, sin s, 0]) !₂[-sin a, cos a, 0] a :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
        a coords
    have still := motion.deriv.symm.trans stall
    have sin_zero' : -sin a = 0 := congrArg (fun p : ℝ³ => p 0) still
    have cos_zero' : cos a = 0 := congrArg (fun p : ℝ³ => p 1) still
    have unit := sin_sq_add_cos_sq a
    rw [neg_eq_zero.1 sin_zero', cos_zero'] at unit
    norm_num at unit

noncomputable def trefoil :
    ParametrizedKnot where
  toFun ζ :=
    !₂[(2 + Complex.re (ζ ^ 3 : Circle)) * Complex.re (ζ ^ 2 : Circle),
      (2 + Complex.re (ζ ^ 3 : Circle)) * Complex.im (ζ ^ 2 : Circle),
      Complex.im (ζ ^ 3 : Circle)]
  injective' u v h := by
    have first := congrArg (fun p : ℝ³ => p 0) h
    have second := congrArg (fun p : ℝ³ => p 1) h
    have third := congrArg (fun p : ℝ³ => p 2) h
    have gap : ∀ c : Circle, 0 < 2 + (c : ℂ).re := fun c => by
      have bound := (abs_le.1 ((Complex.abs_re_le_norm c).trans_eq (Circle.norm_coe c))).1
      linarith
    have flat : ((2 + ((u ^ 3 : Circle) : ℂ).re : ℝ) : ℂ) * ((u ^ 2 : Circle) : ℂ) =
        ((2 + ((v ^ 3 : Circle) : ℂ).re : ℝ) : ℂ) * ((v ^ 2 : Circle) : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp only [Complex.re_ofReal_mul]
        exact first
      · simp only [Complex.im_ofReal_mul]
        exact second
    have dist_eq' : 2 + ((u ^ 3 : Circle) : ℂ).re = 2 + ((v ^ 3 : Circle) : ℂ).re := by
      have norms := congrArg norm flat
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gap _), norm_mul,
        Circle.norm_coe, mul_one] using norms
    have cubes : u ^ 3 = v ^ 3 :=
      Circle.ext (Complex.ext (add_left_cancel dist_eq') third)
    rw [dist_eq'] at flat
    have squares : u ^ 2 = v ^ 2 := by
      refine Circle.coe_injective (mul_left_cancel₀ ?_ flat)
      exact Complex.ofReal_ne_zero.2 (gap (v ^ 3)).ne'
    have products : u ^ 2 * u = u ^ 2 * v :=
      calc
        u ^ 2 * u = u ^ 3 := (pow_succ u 2).symm
        _ = v ^ 3 := cubes
        _ = v ^ 2 * v := pow_succ v 2
        _ = u ^ 2 * v := by rw [squares]
    exact mul_left_cancel products
  contDiff' := by
    simp only [Nat.cast_ofNat, nsmul_eq_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Circle.coe_exp, ← Circle.exp_nsmul]
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · change ContDiff ℝ ∞ fun s : ℝ => (2 + cos (3 * s)) * cos (2 * s)
      fun_prop
    · change ContDiff ℝ ∞ fun s : ℝ => (2 + cos (3 * s)) * sin (2 * s)
      fun_prop
    · change ContDiff ℝ ∞ fun s : ℝ => sin (3 * s)
      fun_prop
  deriv_ne_zero' a := by
    simp only [Nat.cast_ofNat, nsmul_eq_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Circle.coe_exp, ← Circle.exp_nsmul]
    intro stall
    have scale (c : ℝ) : HasDerivAt (fun s => c * s) c a :=
      ((hasDerivAt_id' (x := a)).const_mul c).congr_deriv (mul_one c)
    have radial := (scale 3).cos.const_add 2
    have coords : HasDerivAt
        (fun s : ℝ => ![(2 + cos (3 * s)) * cos (2 * s), (2 + cos (3 * s)) * sin (2 * s),
          sin (3 * s)])
        ![-sin (3 * a) * 3 * cos (2 * a) + (2 + cos (3 * a)) * (-sin (2 * a) * 2),
          -sin (3 * a) * 3 * sin (2 * a) + (2 + cos (3 * a)) * (cos (2 * a) * 2),
          cos (3 * a) * 3] a := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact radial.mul (scale 2).cos
      · exact radial.mul (scale 2).sin
      · exact (scale 3).sin
    have motion : HasDerivAt
        (fun s : ℝ => !₂[(2 + cos (3 * s)) * cos (2 * s), (2 + cos (3 * s)) * sin (2 * s),
          sin (3 * s)])
        !₂[-sin (3 * a) * 3 * cos (2 * a) + (2 + cos (3 * a)) * (-sin (2 * a) * 2),
          -sin (3 * a) * 3 * sin (2 * a) + (2 + cos (3 * a)) * (cos (2 * a) * 2),
          cos (3 * a) * 3] a :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
        a coords
    have still := motion.deriv.symm.trans stall
    have first : -sin (3 * a) * 3 * cos (2 * a) +
        (2 + cos (3 * a)) * (-sin (2 * a) * 2) = 0 := congrArg (fun p : ℝ³ => p 0) still
    have second : -sin (3 * a) * 3 * sin (2 * a) +
        (2 + cos (3 * a)) * (cos (2 * a) * 2) = 0 := congrArg (fun p : ℝ³ => p 1) still
    have collapse : 2 + cos (3 * a) = 0 := by
      linear_combination (cos (2 * a) / 2) * second - (sin (2 * a) / 2) * first
        - (2 + cos (3 * a)) * sin_sq_add_cos_sq (2 * a)
    linarith [Real.neg_one_le_cos (3 * a)]

structure Isotopy
    (f : ParametrizedKnot) where
  interval : Set ℝ
  knot : ℝ → ParametrizedKnot
  isSmoothFamily : IsSmoothCircleFamily interval fun s => ⇑(knot s)
  base : ℝ
  base_mem : base ∈ interval
  knot_base : knot base = f

def Isotopic (k₀ k₁ : ParametrizedKnot) : Prop :=
  ∃ H : k₀.Isotopy, ∃ s ∈ H.interval, H.knot s = k₁

def Reparam (sgn : ℤˣ) (k₀ k₁ : ParametrizedKnot) : Prop :=
  ∃ turn, Circle.IsDiffeoOfDegree sgn turn ∧ ⇑k₁ = ⇑k₀ ∘ turn

def IsOrientationPreservingDiffeo
    (Θ : Diffeomorph 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ℝ³ ℝ³ ∞) : Prop :=
  ∀ y, 0 < LinearMap.det (fderiv ℝ Θ y : ℝ³ →ₗ[ℝ] ℝ³)

def AmbientEquivalent (k₀ k₁ : ParametrizedKnot) : Prop :=
  ∃ Θ : Diffeomorph 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ℝ³ ℝ³ ∞,
    IsOrientationPreservingDiffeo Θ ∧
      ∃ turn, Circle.IsDiffeoOfDegree 1 turn ∧ ∀ x, Θ (k₀ x) = k₁ (turn x)

def IsSmoothDiffeoFamilyFromId
    (Θ : ℝ → Diffeomorph 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ℝ³ ℝ³ ∞) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × ℝ³ => Θ q.1 q.2) (Icc 0 1 ×ˢ univ) ∧
    ⇑(Θ 0) = id

def AmbientIsotopic (k₀ k₁ : ParametrizedKnot) : Prop :=
  ∃ Θ : ℝ → Diffeomorph 𝓘(ℝ, ℝ³) 𝓘(ℝ, ℝ³) ℝ³ ℝ³ ∞,
    IsSmoothDiffeoFamilyFromId Θ ∧ ∀ x, Θ 1 (k₀ x) = k₁ x

def IsUnknot (k₀ : ParametrizedKnot) : Prop :=
  k₀.Isotopic standardCircle

end ParametrizedKnot

def OrientedKnot : Type :=
  Quot (ParametrizedKnot.Reparam 1)

def UnorientedKnot : Type :=
  Quot fun k l => ∃ ε, ParametrizedKnot.Reparam ε k l

def OrientedKnot.Isotopic (κ₀ κ₁ : OrientedKnot) : Prop :=
  ∃ k l, Quot.mk _ k = κ₀ ∧ Quot.mk _ l = κ₁ ∧ k.Isotopic l

def UnorientedKnot.Isotopic (κ₀ κ₁ : UnorientedKnot) : Prop :=
  ∃ k l, Quot.mk _ k = κ₀ ∧ Quot.mk _ l = κ₁ ∧ k.Isotopic l

def ParametrizedLink.Isotopic {n : ℕ}
    (ℓ₀ ℓ₁ : ParametrizedLink n) : Prop :=
  ∃ (T : Set ℝ) (H : ℝ → ParametrizedLink n),
    (∀ k, IsSmoothCircleFamily T fun s x => (H s).toFun (k, x)) ∧
      ∃ s₀ ∈ T, ∃ s₁ ∈ T, H s₀ = ℓ₀ ∧ H s₁ = ℓ₁
