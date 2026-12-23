import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.RingTheory.Coprime.Lemmas
import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Skein.Curves

/-!
# Curves on the torus and on the once-punctured torus

The torus is `Circle × Circle`, the first factor being the longitude. A coprime pair `(p, q)` gives
the curve that runs `p` times along the longitude and `q` times along the meridian. The
once-punctured torus is the complement of one point; it carries three standard curves meeting
pairwise once and a loop around the puncture.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Canon.Skein.Torus

/-- The straight parametrised line of slope `(p, q)` through the point `a` of the torus. -/
def line (a : Torus) (p q : ℤ) (t : ℝ) : Torus :=
  (a.1 * Circle.exp (2 * π * p * t), a.2 * Circle.exp (2 * π * q * t))

lemma contMDiff_line (a : Torus) (p q : ℤ) : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (line a p q) :=
    by
  have h : ∀ (z : Circle) (c : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => z * Circle.exp (c * t) := fun z c =>
    (contMDiff_mul_left.comp (contMDiff_circleExp.comp
      (contDiff_const.mul contDiff_id).contMDiff))
  exact (h a.1 _).prodMk (h a.2 _)

lemma periodic_line (a : Torus) (p q : ℤ) : Function.Periodic (line a p q) 1 := fun t => by
  simp [line, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int]

lemma exp_intCast_mul_eq {p : ℤ} {s t : ℝ}
    (h : Circle.exp (2 * π * p * s) = Circle.exp (2 * π * p * t)) :
    ∃ m : ℤ, (p : ℝ) * (t - s) = m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨-m, mul_right_cancel₀ (b := 2 * π) (by positivity) (by push_cast; linarith)⟩

lemma line_injective_mod (a : Torus) {p q : ℤ} (h : IsCoprime p q) (s t : ℝ)
    (hst : line a p q s = line a p q t) : ∃ n : ℤ, t = s + n := by
  simp only [line, Prod.mk.injEq, mul_right_inj] at hst
  obtain ⟨m, hm⟩ := exp_intCast_mul_eq hst.1
  obtain ⟨n, hn⟩ := exp_intCast_mul_eq hst.2
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * m + v * n, ?_⟩
  have huv' : (u : ℝ) * p + v * q = 1 := mod_cast huv
  push_cast
  rw [← hm, ← hn]
  linear_combination (s - t) * huv'

/-- A map into a product of two circles has nonzero velocity wherever one of its two complex
coordinates has nonzero derivative. -/
lemma mfderiv_ne_zero_of_deriv {γ : ℝ → Torus} (hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ γ)
    {t : ℝ}
    (h : deriv (fun s => ((γ s).1 : ℂ)) t ≠ 0 ∨ deriv (fun s => ((γ s).2 : ℂ)) t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) γ t (1 : ℝ) ≠ 0 := by
  intro h0
  have key : ∀ f : Torus → ℂ, ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ f →
      deriv (fun s => f (γ s)) t = 0 := fun f hf => by
    have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (f ∘ γ) t (1 : ℝ) = 0 := by
      rw [mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))]
      exact (congrArg (fun v => mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) f (γ t) v) h0).trans
        (ContinuousLinearMap.map_zero _)
    rw [mfderiv_eq_fderiv] at hc
    rw [← fderiv_apply_one_eq_deriv]
    exact hc
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun z : Torus => (z.1 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun z : Torus => (z.2 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  exact h.elim (fun h => h (key _ h1)) fun h => h (key _ h2)

lemma hasDerivAt_coe_circleExp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (Circle.exp (f s) : ℂ))
      ((Circle.exp (f t) : ℂ) * ((f' : ℂ) * Complex.I)) t := by
  simpa [Circle.coe_exp] using (hf.ofReal_comp.mul_const Complex.I).cexp

lemma mfderiv_line_ne_zero (a : Torus) {p q : ℤ} (h : IsCoprime p q) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (line a p q) t (1 : ℝ) ≠ 0 := by
  refine mfderiv_ne_zero_of_deriv (contMDiff_line a p q) ?_
  have key : ∀ (z : Circle) (r : ℤ), r ≠ 0 →
      deriv (fun s => ((z * Circle.exp (2 * π * r * s) : Circle) : ℂ)) t ≠ 0 := fun z r hr => by
    have hd := ((hasDerivAt_coe_circleExp ((hasDerivAt_id t).const_mul (2 * π * r))).const_mul
      (z : ℂ)).deriv
    simp only [id, mul_one] at hd
    simp only [Circle.coe_mul]
    rw [hd]
    simp [hr, pi_ne_zero]
  by_cases hp : p = 0
  · subst hp
    refine .inr (key a.2 q ?_)
    rintro rfl
    exact not_isCoprime_zero_zero h
  · exact .inl (key a.1 p hp)

/-- The `(p, q)`-curve on the torus, for coprime `p` and `q`, drawn as the straight line through
the point `a`: `p` turns along the longitude, the first factor, and `q` along the meridian. Moving
`a` changes it by an isotopy only, so the line through `1` is the standard representative.


-/
def curve (a : Torus) (p q : ℤ) (h : IsCoprime p q) : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus
    where
  toFun := line a p q
  contMDiff_toFun := contMDiff_line a p q
  periodic := periodic_line a p q
  injective_mod := line_injective_mod a h
  immersion := mfderiv_line_ne_zero a h

/-- The removed point of the once-punctured torus. -/
def puncture : Torus := (Circle.exp π, Circle.exp π)

/-- The once-punctured torus: the torus without the point both of whose coordinates are `-1`.


-/
def punctured : TopologicalSpace.Opens Torus := ⟨{puncture}ᶜ, isOpen_compl_singleton⟩

/-- A simple closed curve of the torus that avoids the puncture, as a curve of the punctured
torus. -/
def restrictToPunctured (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus) (h : ∀ t, γ t ≠ puncture) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured where
  toFun t := ⟨γ t, h t⟩
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff punctured _).1 γ.contMDiff_toFun
  periodic t := Subtype.ext (γ.periodic t)
  injective_mod s t hst := γ.injective_mod s t (congrArg Subtype.val hst)
  immersion t h0 := γ.immersion t <| by
    have hd : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun u => (⟨γ u, h u⟩ : punctured) :=
      (ContMDiff.subtypeVal_comp_iff punctured _).1 γ.contMDiff_toFun
    change mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (Subtype.val ∘ fun u => (⟨γ u, h u⟩ : punctured)) t
        (1 : ℝ) = 0
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (n := ∞) (by simp))]
    exact (congrArg
        (fun v => mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Subtype.val : punctured → Torus)
      ⟨γ t, h t⟩ v) h0).trans (ContinuousLinearMap.map_zero _)

lemma longitude_ne_puncture (t : ℝ) : curve 1 1 0 isCoprime_one_left t ≠ puncture :=
  fun h => Circle.exp_pi_ne_one <| by
    have h2 := congrArg Prod.snd h
    simpa [curve, line, puncture] using h2.symm

lemma meridian_ne_puncture (t : ℝ) : curve 1 0 1 isCoprime_one_right t ≠ puncture :=
  fun h => Circle.exp_pi_ne_one <| by
    have h1 := congrArg Prod.fst h
    simpa [curve, line, puncture] using h1.symm

lemma diagonal_ne_puncture (t : ℝ) :
    curve (1, Circle.exp π) 1 1 isCoprime_one_left t ≠ puncture :=
  fun h => Circle.exp_pi_ne_one <| by
    simp only [curve, line, puncture, Prod.mk.injEq, Int.cast_one, one_mul] at h
    rw [h.1] at h
    simpa using h.2

/-- The curve `X₁` of the punctured torus: slope `(1, 0)`, along the longitude.


-/
def x₁ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured (curve 1 1 0 isCoprime_one_left) longitude_ne_puncture

/-- The curve `X₂` of the punctured torus: slope `(0, 1)`, along the meridian.


-/
def x₂ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured (curve 1 0 1 isCoprime_one_right) meridian_ne_puncture

/-- The curve `X₃` of the punctured torus: slope `(1, 1)`, through `(1, -1)`.


-/
def x₃ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured (curve (1, Circle.exp π) 1 1 isCoprime_one_left) diagonal_ne_puncture

/-- The round loop of radius one around the puncture, in the angle coordinates. -/
def loopAroundPuncture (t : ℝ) : Torus :=
  (Circle.exp (π + Real.cos (2 * π * t)), Circle.exp (π + Real.sin (2 * π * t)))

lemma contMDiff_loopAroundPuncture : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ loopAroundPuncture :=
  (contMDiff_circleExp.comp (contDiff_const.add (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.add (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id))).contMDiff)

lemma eq_of_exp_pi_add_eq {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : Circle.exp (π + a) = Circle.exp (π + b)) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.two_le_pi
  rw [abs_le] at ha hb
  have h1 : (-1 : ℝ) < m := by nlinarith
  have h2 : (m : ℝ) < 1 := by nlinarith
  have h1' : -1 < m := mod_cast h1
  have h2' : m < 1 := mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm

lemma loopAroundPuncture_injective_mod (s t : ℝ)
    (h : loopAroundPuncture s = loopAroundPuncture t) : ∃ n : ℤ, t = s + n := by
  simp only [loopAroundPuncture, Prod.mk.injEq] at h
  have hc := eq_of_exp_pi_add_eq (abs_cos_le_one _) (abs_cos_le_one _) h.1
  have hs := eq_of_exp_pi_add_eq (abs_sin_le_one _) (abs_sin_le_one _) h.2
  have he : Circle.exp (2 * π * s) = Circle.exp (2 * π * t) := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hc, hs]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  refine ⟨-m, mul_left_cancel₀ (a := 2 * π) (by positivity) ?_⟩
  push_cast
  linarith

lemma mfderiv_loopAroundPuncture_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) loopAroundPuncture t (1 : ℝ) ≠ 0 := by
  refine mfderiv_ne_zero_of_deriv contMDiff_loopAroundPuncture ?_
  have h₁ := (hasDerivAt_coe_circleExp
    (((hasDerivAt_id t).const_mul (2 * π)).cos.const_add π)).deriv
  have h₂ := (hasDerivAt_coe_circleExp
    (((hasDerivAt_id t).const_mul (2 * π)).sin.const_add π)).deriv
  simp only [id] at h₁ h₂
  simp only [loopAroundPuncture]
  rw [h₁, h₂]
  by_cases hs : Real.sin (2 * π * t) = 0
  · refine .inr ?_
    have hc : Real.cos (2 * π * t) ≠ 0 := fun hc => by
      simpa [hs, hc] using Real.sin_sq_add_cos_sq (2 * π * t)
    exact mul_ne_zero (Circle.coe_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.2
      (mul_ne_zero hc (by positivity))) Complex.I_ne_zero)
  · refine .inl ?_
    exact mul_ne_zero (Circle.coe_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.2
      (mul_ne_zero (neg_ne_zero.2 hs) (by positivity))) Complex.I_ne_zero)

lemma loopAroundPuncture_ne (t : ℝ) : loopAroundPuncture t ≠ puncture := fun h => by
  simp only [loopAroundPuncture, puncture, Prod.mk.injEq] at h
  have hc := eq_of_exp_pi_add_eq (a := Real.cos (2 * π * t)) (b := 0) (abs_cos_le_one _)
    (by simp) (by simpa using h.1)
  have hs := eq_of_exp_pi_add_eq (a := Real.sin (2 * π * t)) (b := 0) (abs_sin_le_one _)
    (by simp) (by simpa using h.2)
  simpa [hc, hs] using Real.sin_sq_add_cos_sq (2 * π * t)

/-- The peripheral loop `∂` of the punctured torus, running once around the puncture.

-/
def boundaryLoop : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured
    { toFun := loopAroundPuncture
      contMDiff_toFun := contMDiff_loopAroundPuncture
      periodic := fun t => by simp [loopAroundPuncture, mul_add]
      injective_mod := loopAroundPuncture_injective_mod
      immersion := mfderiv_loopAroundPuncture_ne_zero }
    loopAroundPuncture_ne

end Canon.Skein.Torus
