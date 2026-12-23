/-
The pullback of the volume form of the three-sphere to hyperbolic space.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FormBridge
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The pullback of the volume form of the sphere

For a map `u` of the coordinates `(x, y, t)` to the unit sphere of `ℝ⁴` the coefficient of the
pullback of the volume form is `det (u, u_x, u_y, u_t)`.  For a unit vector `v` and a function
`h` of one variable the 2-form `h ⟪v, u⟫ det (v, u, du, du)` has as differential the product of
this density with `3 s h s - (1 - s²) h' s`, `s = ⟪v, u⟫`.

## Main definitions

* `VolumeConjecture.Expansion.wedgeFour`: the determinant of four vectors of `ℝ⁴`.
* `VolumeConjecture.Expansion.sphereDensity`: the density of the pullback of the volume form.
* `VolumeConjecture.Expansion.sphereBracket`: the factor `3 s h s - (1 - s²) h' s`.
* `VolumeConjecture.Expansion.spherePrimitive`: the 2-form.

## Main results

* `VolumeConjecture.Expansion.extDeriv_spherePrimitive`
* `VolumeConjecture.Expansion.hyperbolicDensity_sphereDensity_moebius`
-/

noncomputable section

open Filter Topology ContinuousAlternatingMap
open scoped RealInnerProductSpace MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (tangentBasis)

/-- A coordinate `x ∧ y` of the exterior product of two vectors of `ℝ⁴`. -/
def wedgePlucker (a b : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) : ℝ :=
  a i * b j - a j * b i

/-- The determinant of four vectors of `ℝ⁴`. -/
def wedgeFour (a b c d : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  wedgePlucker a b 0 1 * wedgePlucker c d 2 3 - wedgePlucker a b 0 2 * wedgePlucker c d 1 3 +
    wedgePlucker a b 0 3 * wedgePlucker c d 1 2 + wedgePlucker a b 1 2 * wedgePlucker c d 0 3 -
    wedgePlucker a b 1 3 * wedgePlucker c d 0 2 + wedgePlucker a b 2 3 * wedgePlucker c d 0 1

/-- Cramer's rule paired with a vector. -/
theorem inner_mul_wedgeFour (w v u a b c : EuclideanSpace ℝ (Fin 4)) :
    ⟪w, v⟫ * wedgeFour u a b c =
      ⟪w, u⟫ * wedgeFour v a b c + ⟪w, a⟫ * wedgeFour u v b c +
        ⟪w, b⟫ * wedgeFour u a v c + ⟪w, c⟫ * wedgeFour u a b v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial, wedgeFour,
    wedgePlucker]
  ring

/-- The inner product with a linear combination, as used for the tangent vectors of the sphere. -/
theorem sum_inner_wedgeFour {v u a b c : EuclideanSpace ℝ (Fin 4)} (hv : ⟪v, v⟫ = 1)
    (hu : ⟪u, u⟫ = 1) (ha : ⟪u, a⟫ = 0) (hb : ⟪u, b⟫ = 0) (hc : ⟪u, c⟫ = 0) :
    ⟪v, a⟫ * wedgeFour v u b c - ⟪v, b⟫ * wedgeFour v u a c + ⟪v, c⟫ * wedgeFour v u a b =
        -((1 - ⟪v, u⟫ ^ 2) * wedgeFour u a b c) ∧
      wedgeFour v a b c = ⟪v, u⟫ * wedgeFour u a b c := by
  have h1 := inner_mul_wedgeFour u v u a b c
  rw [hu, ha, hb, hc, real_inner_comm] at h1
  have h2 : wedgeFour v a b c = ⟪v, u⟫ * wedgeFour u a b c := by linarith
  refine ⟨?_, h2⟩
  have h3 := inner_mul_wedgeFour v v u a b c
  rw [hv, h2] at h3
  have e1 : wedgeFour u v b c = -wedgeFour v u b c := by simp only [wedgeFour, wedgePlucker]; ring
  have e2 : wedgeFour u a v c = wedgeFour v u a c := by simp only [wedgeFour, wedgePlucker]; ring
  have e3 : wedgeFour u a b v = -wedgeFour v u a b := by simp only [wedgeFour, wedgePlucker]; ring
  rw [e1, e2, e3] at h3
  linear_combination h3

section Curves

variable {a b c d : ℝ → EuclideanSpace ℝ (Fin 4)} {a' b' c' d' : EuclideanSpace ℝ (Fin 4)}

/-- The product rule for the exterior product of two curves. -/
theorem hasDerivAt_wedgePlucker (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (i j : Fin 4) :
    HasDerivAt (fun s => wedgePlucker (a s) (b s) i j)
      (wedgePlucker a' (b 0) i j + wedgePlucker (a 0) b' i j) 0 := by
  have ha' := fun k : Fin 4 =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha
  have hb' := fun k : Fin 4 =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
  refine (((ha' i).mul (hb' j)).sub ((ha' j).mul (hb' i))).congr_deriv ?_
  simp [wedgePlucker]
  ring

/-- The product rule for the determinant of four curves. -/
theorem hasDerivAt_wedgeFour (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
    (hc : HasDerivAt c c' 0) (hd : HasDerivAt d d' 0) :
    HasDerivAt (fun s => wedgeFour (a s) (b s) (c s) (d s))
      (wedgeFour a' (b 0) (c 0) (d 0) + wedgeFour (a 0) b' (c 0) (d 0) +
        wedgeFour (a 0) (b 0) c' (d 0) + wedgeFour (a 0) (b 0) (c 0) d') 0 := by
  have hp := hasDerivAt_wedgePlucker ha hb
  have hq := hasDerivAt_wedgePlucker hc hd
  refine (((((((hp 0 1).mul (hq 2 3)).sub ((hp 0 2).mul (hq 1 3))).add
    ((hp 0 3).mul (hq 1 2))).add ((hp 1 2).mul (hq 0 3))).sub ((hp 1 3).mul (hq 0 2))).add
    ((hp 2 3).mul (hq 0 1))).congr_deriv ?_
  simp only [wedgeFour, wedgePlucker]
  ring

end Curves

/-- The coefficient of `dx dy dt` of the pullback of the volume form of the sphere. -/
def sphereDensity (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℂ × ℝ) : ℝ :=
  wedgeFour (u x) (fderiv ℝ u x (1, 0)) (fderiv ℝ u x (Complex.I, 0)) (fderiv ℝ u x (0, 1))

/-- The factor `3 s h s - (1 - s²) h' s`. -/
def sphereBracket (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  3 * s * h s - (1 - s ^ 2) * deriv h s

/-- For an odd function the bracket is even. -/
theorem sphereBracket_neg {h : ℝ → ℝ} (hodd : ∀ s, h (-s) = -h s) (s : ℝ) :
    sphereBracket h (-s) = sphereBracket h s := by
  have hd := deriv_comp_neg (f := h) s
  simp only [hodd, deriv.fun_neg] at hd
  simp only [sphereBracket, hodd]
  linear_combination -(1 - s ^ 2) * hd

/-- The bracket of a function of class one is continuous. -/
theorem continuous_sphereBracket {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (sphereBracket h) := by
  have := hh.continuous
  have := hh.continuous_deriv le_rfl
  unfold sphereBracket
  fun_prop

/-- The exterior product of two covectors, with complex values. -/
def covectorPair (l m : ℂ × ℝ →L[ℝ] ℝ) : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  pairForm (l.smulRight (Complex.ofRealCLM.comp m))

/-- The exterior product of two covectors on two vectors. -/
theorem covectorPair_apply (l m : ℂ × ℝ →L[ℝ] ℝ) (w : Fin 2 → ℂ × ℝ) :
    covectorPair l m w = ((l (w 0) * m (w 1) - l (w 1) * m (w 0) : ℝ) : ℂ) := by
  simp [covectorPair, pairForm_apply]

/-- The coefficient `h ⟪v, u⟫ det (v, u, du a, du b)` on two vectors. -/
def primitiveCoeff (h : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4))
    (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) (a b : ℂ × ℝ) (x : ℂ × ℝ) : ℝ :=
  h ⟪v, u x⟫ * wedgeFour v (u x) (fderiv ℝ u x a) (fderiv ℝ u x b)

/-- The 2-form `h ⟪v, u⟫ det (v, u, du, du)`. -/
def spherePrimitive (h : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4))
    (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℂ × ℝ) : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  let X : ℂ × ℝ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let Y : ℂ × ℝ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let T : ℂ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℂ ℝ
  primitiveCoeff h v u (1, 0) (Complex.I, 0) x • covectorPair X Y +
    primitiveCoeff h v u (1, 0) (0, 1) x • covectorPair X T +
    primitiveCoeff h v u (Complex.I, 0) (0, 1) x • covectorPair Y T

/-- A tangent vector in the coordinates `(x, y, t)`. -/
theorem tangentDecomposition (a : ℂ × ℝ) :
    a = a.1.re • ((1 : ℂ), (0 : ℝ)) + a.1.im • (Complex.I, (0 : ℝ)) + a.2 • ((0 : ℂ), (1 : ℝ)) := by
  ext <;> simp

/-- The 2-form on two vectors. -/
theorem spherePrimitive_apply (h : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4))
    (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℂ × ℝ) (w : Fin 2 → ℂ × ℝ) :
    spherePrimitive h v u x w = (primitiveCoeff h v u (w 0) (w 1) x : ℂ) := by
  have e := fun a => congrArg (fderiv ℝ u x) (tangentDecomposition a)
  simp only [map_add, map_smul] at e
  simp only [spherePrimitive, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, covectorPair_apply, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj, primitiveCoeff, e (w 0),
    e (w 1)]
  simp [wedgeFour, wedgePlucker]
  ring

variable {u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)} {x : ℂ × ℝ}

/-- Near a point where it is differentiable a map to the sphere moves orthogonally to itself. -/
theorem inner_fderiv_eq_zero (hu : DifferentiableAt ℝ u x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (a : ℂ × ℝ) : ⟪u x, fderiv ℝ u x a⟫ = 0 := by
  have hl := hasDerivAt_line hu a
  have h2 := HasDerivAt.inner ℝ hl hl
  have hc : Tendsto (fun s : ℝ => x + s • a) (𝓝 0) (𝓝 x) := by
    simpa using (Continuous.tendsto (f := fun s : ℝ => x + s • a) (by fun_prop) 0)
  have e := h2.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    ((hc.eventually h1).mono fun s hs => by
      simp only [real_inner_self_eq_norm_sq, hs, one_pow]))
  simp only [zero_smul, add_zero, real_inner_comm (fderiv ℝ u x a)] at e
  rw [real_inner_comm]
  linarith

/-- The derivative of a coefficient of the 2-form. -/
theorem fderiv_primitiveCoeff (hu : ContDiffAt ℝ 2 u x) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (v : EuclideanSpace ℝ (Fin 4)) (a b w : ℂ × ℝ) :
    DifferentiableAt ℝ (primitiveCoeff h v u a b) x ∧
    fderiv ℝ (primitiveCoeff h v u a b) x w =
      deriv h ⟪v, u x⟫ * ⟪v, fderiv ℝ u x w⟫ *
          wedgeFour v (u x) (fderiv ℝ u x a) (fderiv ℝ u x b) +
        h ⟪v, u x⟫ * (wedgeFour v (fderiv ℝ u x w) (fderiv ℝ u x a) (fderiv ℝ u x b) +
          wedgeFour v (u x) (fderiv ℝ (fderiv ℝ u) x w a) (fderiv ℝ u x b) +
          wedgeFour v (u x) (fderiv ℝ u x a) (fderiv ℝ (fderiv ℝ u) x w b)) := by
  have du := hu.differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have da : ∀ a, DifferentiableAt ℝ (fun y => fderiv ℝ u y a) x ∧
      fderiv ℝ (fun y => fderiv ℝ u y a) x w = fderiv ℝ (fderiv ℝ u) x w a := fun a =>
    ⟨d2.clm_apply (differentiableAt_const a), by
      rw [fderiv_clm_apply d2 (differentiableAt_const a)]; simp⟩
  have hd : DifferentiableAt ℝ (primitiveCoeff h v u a b) x := by
    have e1 := differentiableAt_euclidean.1 du
    have e2 := differentiableAt_euclidean.1 (da a).1
    have e3 := differentiableAt_euclidean.1 (da b).1
    refine ((hh.differentiable one_ne_zero _).comp x
      ((differentiableAt_const v).inner ℝ du)).mul ?_
    simp only [wedgeFour, wedgePlucker]
    fun_prop
  refine ⟨hd, ?_⟩
  have hl := hasDerivAt_line du w
  have hs : HasDerivAt (fun s : ℝ => ⟪v, u (x + s • w)⟫) ⟪v, fderiv ℝ u x w⟫ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) v).inner ℝ hl
  have hp := ((hh.differentiable one_ne_zero _).hasDerivAt.comp (0 : ℝ) hs).mul
    (hasDerivAt_wedgeFour (hasDerivAt_const (0 : ℝ) v) hl (hasDerivAt_line (da a).1 w)
      (hasDerivAt_line (da b).1 w))
  rw [(hasDerivAt_line hd w).unique hp]
  simp only [zero_smul, add_zero, (da a).2, (da b).2, Function.comp_apply]
  simp [wedgeFour, wedgePlucker]

/-- **The primitive**: `d (h ⟪v, u⟫ det (v, u, du, du))` is `3 s h s - (1 - s²) h' s` times the
density of the pullback. -/
theorem extDeriv_spherePrimitive (hu : ContDiffAt ℝ 2 u x) (h1 : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    extDeriv (spherePrimitive h v u) x tangentBasis =
      ((sphereBracket h ⟪v, u x⟫ * sphereDensity u x : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (spherePrimitive h v u) x := by
    have e := fun a b => (fderiv_primitiveCoeff hu hh v a b 0).1
    exact (((e _ _).smul_const _).add ((e _ _).smul_const _)).add ((e _ _).smul_const _)
  have hf : ∀ a b w, fderiv ℝ (fun y => spherePrimitive h v u y ![a, b]) x w =
      ((fderiv ℝ (primitiveCoeff h v u a b) x w : ℝ) : ℂ) := fun a b w => by
    simp only [spherePrimitive_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact DFunLike.congr_fun
      (Complex.ofRealCLM.hasFDerivAt.comp x (fderiv_primitiveCoeff hu hh v a b 0).1.hasFDerivAt
        ).fderiv w
  rw [extDeriv_tangentBasis hd, coordinateCurl, hf, hf, hf,
    (fderiv_primitiveCoeff hu hh v _ _ _).2, (fderiv_primitiveCoeff hu hh v _ _ _).2,
    (fderiv_primitiveCoeff hu hh v _ _ _).2]
  have hs := hu.isSymmSndFDerivAt (by simp)
  simp only [hs.eq (Complex.I, 0) (1, 0), hs.eq (0, 1) (1, 0), hs.eq (0, 1) (Complex.I, 0)]
  set A := fderiv ℝ u x (1, 0) with hA
  set B := fderiv ℝ u x (Complex.I, 0) with hB
  set C := fderiv ℝ u x (0, 1) with hC
  have du := hu.differentiableAt (by norm_num)
  obtain ⟨e1, e2⟩ := sum_inner_wedgeFour (a := A) (b := B) (c := C)
    (by rw [real_inner_self_eq_norm_sq, hv, one_pow])
    (by rw [real_inner_self_eq_norm_sq, h1.self_of_nhds, one_pow])
    (inner_fderiv_eq_zero du h1 _) (inner_fderiv_eq_zero du h1 _)
    (inner_fderiv_eq_zero du h1 _)
  have e3 : wedgeFour v B C A = wedgeFour v A B C := by simp only [wedgeFour, wedgePlucker]; ring
  have e4 : wedgeFour v C A B = wedgeFour v A B C := by simp only [wedgeFour, wedgePlucker]; ring
  have e5 : ∀ p q, wedgeFour v (u x) p q = -wedgeFour v (u x) q p := fun p q => by
    simp only [wedgeFour, wedgePlucker]; ring
  simp only [sphereBracket, sphereDensity, ← hA, ← hB, ← hC, e3, e4]
  norm_num
  have f1 := congrArg Complex.ofReal e1
  have f2 := congrArg Complex.ofReal e2
  have f5 := congrArg Complex.ofReal (e5 B (fderiv ℝ (fderiv ℝ u) x (1, 0) (0, 1)))
  have f6 := congrArg Complex.ofReal (e5 C (fderiv ℝ (fderiv ℝ u) x (1, 0) (Complex.I, 0)))
  have f7 := congrArg Complex.ofReal (e5 A (fderiv ℝ (fderiv ℝ u) x (Complex.I, 0) (0, 1)))
  have f8 := congrArg Complex.ofReal (e5 C A)
  push_cast at f1 f2 f5 f6 f7 f8
  linear_combination Complex.ofReal (deriv h ⟪v, u x⟫) * f1 +
    3 * Complex.ofReal (h ⟪v, u x⟫) * f2 +
    Complex.ofReal (h ⟪v, u x⟫) * (f5 + f6 + f7) +
    Complex.ofReal (deriv h ⟪v, u x⟫) * Complex.ofReal ⟪v, B⟫ * f8

/-- The density of a map moved by a Möbius transformation and a sign. -/
theorem hyperbolicDensity_sphereDensity_moebius (a : SL(2, ℂ)) {p : UpperHalfSpace}
    (hd : DifferentiableAt ℝ u (coords (moebius a p))) {σ : ℝ} (hσ : σ ^ 4 = 1)
    (heq : ∀ᶠ y in 𝓝 (coords p), u (coordinateMap (moebius a) y) = σ • u y) :
    hyperbolicDensity (sphereDensity u) (moebius a p) = hyperbolicDensity (sphereDensity u) p := by
  set D := fderiv ℝ (coordinateMap (moebius a)) (coords p) with hD
  have hcomp : HasFDerivAt (fun y => u (coordinateMap (moebius a) y))
      ((fderiv ℝ u (coords (moebius a p))).comp D) (coords p) := by
    rw [← coordinateMap_coords] at hd ⊢
    exact hd.hasFDerivAt.comp (coords p) (differentiableAt_coordinateMap _ p).hasFDerivAt
  have hne : σ ≠ 0 := fun h => by simp [h] at hσ
  have hu : HasFDerivAt u (σ⁻¹ • (fderiv ℝ u (coords (moebius a p))).comp D) (coords p) := by
    refine (hcomp.const_smul σ⁻¹).congr_of_eventuallyEq (heq.mono fun y hy => ?_)
    simp only [Pi.smul_apply, hy, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hx : u (coords p) = σ⁻¹ • u (coords (moebius a p)) := by
    rw [← coordinateMap_coords, heq.self_of_nhds, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hdet : LinearMap.det (D : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) = ((moebius a p).t / p.t) ^ 3 :=
    det_fderiv_moebius a p
  rw [← LinearMap.det_toMatrix coordinateBasis, Matrix.det_fin_three] at hdet
  simp only [LinearMap.toMatrix_apply, coordinateBasis_repr, coe_coordinateBasis, tangentBasis,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hdet
  have e := fun w => congrArg (fderiv ℝ u (coords (moebius a p))) (tangentDecomposition (D w))
  simp only [map_add, map_smul] at e
  have ht : p.t ≠ 0 := p.t_pos.ne'
  simp only [hyperbolicDensity, smul_eq_mul, sphereDensity, hu.fderiv, hx,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, e]
  rw [show (moebius a p).t ^ 3 = p.t ^ 3 * ((moebius a p).t / p.t) ^ 3 by field_simp, ← hdet,
    show σ⁻¹ = σ ^ 3 by field_simp; linear_combination -hσ]
  simp only [wedgeFour, wedgePlucker, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring_nf
  simp only [show σ ^ 12 = 1 by rw [show (12 : ℕ) = 4 * 3 by rfl, pow_mul, hσ, one_pow]]
  ring

end VolumeConjecture.Expansion

end
