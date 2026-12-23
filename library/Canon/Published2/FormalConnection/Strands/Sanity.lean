/-
Tests for the formal connection form on the complement of strands.
-/
import Canon.Published2.FormalConnection.Fuchsian
import Canon.Published2.FormalConnection.Strands
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the formal connection form on the complement of strands

At each height the form is the connection form of the plane punctured by the strands. It vanishes on
the direction of a single strand. If the coefficient of every strand is parallel along the strand
for the form of the other strands, the equation `dI = ω I` is integrable.
-/

namespace Published2.FormalConnection.StrandsSanity

/-- The value of the form on a tangent vector. -/
theorem strandForm_apply {F A : Type*} [Fintype F] [AddCommGroup A] [Module ℂ A] (ε : F → ℤˣ)
    (z : F → ℝ → ℂ) (Θ : F → ℝ → A) (w v : ℂ) (t s : ℝ) :
    strandForm ε z Θ (w, t) (v, s) = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ f, ((ε f : ℤ) : ℂ) •
      ((v - s * deriv (z f) t) / (w - z f t)) • Θ f t := by
  simp only [strandForm, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_smul, Complex.real_smul,
    div_eq_inv_mul, mul_assoc]

/-- On horizontal vectors the form is that of the plane punctured at the points of the strands. -/
theorem strandForm_horizontal {F A : Type*} [Fintype F] [AddCommGroup A] [Module ℂ A] (ε : F → ℤˣ)
    (z : F → ℝ → ℂ) (Θ : F → ℝ → A) (w v : ℂ) (t : ℝ) :
    strandForm ε z Θ (w, t) (v, 0) =
      fuchsianForm (fun f => z f t) (fun f => ((ε f : ℤ) : ℂ) • Θ f t) w v := by
  rw [strandForm_apply, fuchsianForm, LinearMap.toSpanSingleton_apply, smul_comm v]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_comm _ (((ε f : ℤ) : ℂ)), smul_comm v, smul_smul, smul_smul, smul_smul, Complex.ofReal_zero, zero_mul, sub_zero, div_eq_mul_inv,
    mul_assoc]

/-- The form of a single strand vanishes on the direction of the strand. -/
theorem strandForm_direction {A : Type*} [AddCommGroup A] [Module ℂ A] (ε : ℤˣ) (z : ℝ → ℂ)
    (Θ : ℝ → A) (w : ℂ) (t : ℝ) :
    strandForm (fun _ : Unit => ε) (fun _ => z) (fun _ => Θ) (w, t) (deriv z t, 1) = 0 := by
  simp [strandForm_apply]

/-- If the coefficient of every strand is parallel along the strand, that is
`Θ' = ω(γ') Θ - Θ ω(γ')` for the form on the velocity `γ'` of the strand, to which the strand itself
contributes nothing, then the equation `dI = ω I` is integrable: the derivative of the form is
`ω ∧ ω`. -/
theorem isIntegrable_strandForm {F A : Type*} [Fintype F] [NormedRing A] [NormedAlgebra ℂ A]
    (ε : F → ℤˣ) (z : F → ℝ → ℂ) (Θ : F → ℝ → A) (w : ℂ) (t : ℝ)
    (hz : ∀ f, DifferentiableAt ℝ (z f) t) (hinj : ∀ f g, z f t = z g t → f = g)
    (hw : ∀ f, w ≠ z f t)
    (hΘ : ∀ f, HasDerivAt (Θ f) (strandForm ε z Θ (z f t, t) (deriv (z f) t, 1) * Θ f t -
      Θ f t * strandForm ε z Θ (z f t, t) (deriv (z f) t, 1)) t) :
    deriv (fun w' => strandForm ε z Θ (w', t) (0, 1)) w -
        deriv (fun t' => strandForm ε z Θ (w, t') (1, 0)) t =
      strandForm ε z Θ (w, t) (1, 0) * strandForm ε z Θ (w, t) (0, 1) -
        strandForm ε z Θ (w, t) (0, 1) * strandForm ε z Θ (w, t) (1, 0) := by
  have hw' : ∀ f, w - z f t ≠ 0 := fun f => sub_ne_zero.2 (hw f)
  have h1 : ∀ f, HasDerivAt (fun w' : ℂ => ((0 - (1 : ℝ) * deriv (z f) t) / (w' - z f t)) • Θ f t)
      ((deriv (z f) t / (w - z f t) ^ 2) • Θ f t) w := by
    intro f
    have h0 : HasDerivAt (fun w' => w' - z f t) 1 w := HasDerivAt.sub_const _ (hasDerivAt_id w)
    have h := ((h0.fun_inv (hw' f)).const_mul (0 - (1 : ℝ) * deriv (z f) t)).smul_const (Θ f t)
    refine h.congr_deriv ?_
    congr 1
    push_cast
    ring
  have h2 : ∀ f, HasDerivAt (fun t' : ℝ => ((1 - (0 : ℝ) * deriv (z f) t') / (w - z f t')) • Θ f t')
      ((w - z f t)⁻¹ • (strandForm ε z Θ (z f t, t) (deriv (z f) t, 1) * Θ f t -
          Θ f t * strandForm ε z Θ (z f t, t) (deriv (z f) t, 1)) +
        (deriv (z f) t / (w - z f t) ^ 2) • Θ f t) t := by
    intro f
    have h0 : HasDerivAt (fun t' => w - z f t') (-deriv (z f) t) t :=
      HasDerivAt.const_sub w (hz f).hasDerivAt
    have h := (h0.fun_inv (hw' f)).fun_smul (hΘ f)
    simpa using h
  let c : ℂ := (2 * Real.pi * Complex.I)⁻¹
  let e : F → ℂ := fun f => ((ε f : ℤ) : ℂ)
  let u : F → ℂ := fun f => (w - z f t)⁻¹
  let κ : F → F → ℂ := fun f g => (deriv (z f) t - deriv (z g) t) / (z f t - z g t)
  let B : F → F → A := fun f g => Θ f t * Θ g t - Θ g t * Θ f t
  have h3 : deriv (fun w' => strandForm ε z Θ (w', t) (0, 1)) w =
      ∑ f, (c * e f) • (deriv (z f) t / (w - z f t) ^ 2) • Θ f t := by
    simp only [strandForm_apply]
    refine ((HasDerivAt.fun_sum fun f _ =>
      (h1 f).const_smul ((ε f : ℤ) : ℂ)).const_smul _).deriv.trans ?_
    simp only [Finset.smul_sum, smul_smul, c, e, mul_assoc]
  have h4 : deriv (fun t' => strandForm ε z Θ (w, t') (1, 0)) t =
      ∑ f, (c * e f) • (u f • (strandForm ε z Θ (z f t, t) (deriv (z f) t, 1) * Θ f t -
          Θ f t * strandForm ε z Θ (z f t, t) (deriv (z f) t, 1)) +
        (deriv (z f) t / (w - z f t) ^ 2) • Θ f t) := by
    rw [show (fun t' => strandForm ε z Θ (w, t') (1, 0)) = _ from
      funext fun t' => strandForm_apply ε z Θ w 1 t' 0]
    refine ((HasDerivAt.fun_sum fun f _ =>
      (h2 f).const_smul ((ε f : ℤ) : ℂ)).const_smul _).deriv.trans ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun f _ => smul_smul _ _ _
  have hS : ∀ (x v : ℂ) (s : ℝ), strandForm ε z Θ (x, t) (v, s) =
      ∑ f, (c * e f * ((v - s * deriv (z f) t) / (x - z f t))) • Θ f t := by
    intro x v s
    simp only [strandForm_apply, Finset.smul_sum, smul_smul, c, e, mul_assoc]
  have hcomm : ∀ a b : F → ℂ, (∑ f, a f • Θ f t) * (∑ g, b g • Θ g t) -
      (∑ g, b g • Θ g t) * (∑ f, a f • Θ f t) = ∑ f, ∑ g, (a f * b g) • B f g := by
    intro a b
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => b i • Θ i t * _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b g), ← smul_sub]
  have hW : ∀ f, strandForm ε z Θ (z f t, t) (deriv (z f) t, 1) * Θ f t -
      Θ f t * strandForm ε z Θ (z f t, t) (deriv (z f) t, 1) =
      -∑ g, (c * e g * κ f g) • B f g := by
    intro f
    rw [hS, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_neg, neg_sub, Complex.ofReal_one, one_mul]
  have h0 : ∑ f, ∑ g, (c * e f * (c * e g) * (u f * κ f g + u f * u g * deriv (z g) t)) • B f g
      = 0 := by
    have h : ∀ f g, (c * e g * (c * e f) * (u g * κ g f + u g * u f * deriv (z f) t)) • B g f =
        -((c * e f * (c * e g) * (u f * κ f g + u f * u g * deriv (z g) t)) • B f g) := by
      intro f g
      rcases eq_or_ne f g with rfl | hfg
      · simp [B]
      · have hB : B g f = -B f g := (neg_sub _ _).symm
        have hz' : z f t - z g t ≠ 0 := sub_ne_zero.2 fun h => hfg (hinj f g h)
        have hz'' : z g t - z f t ≠ 0 := sub_ne_zero.2 fun h => hfg (hinj g f h).symm
        have hf := hw' f
        have hg := hw' g
        rw [hB, smul_neg]
        congr 2
        simp only [u, κ]
        field_simp
        ring
    have h' : ∑ f, ∑ g, (c * e f * (c * e g) * (u f * κ f g + u f * u g * deriv (z g) t)) • B f g =
        -∑ f, ∑ g, (c * e f * (c * e g) * (u f * κ f g + u f * u g * deriv (z g) t)) • B f g := by
      refine Finset.sum_comm.trans ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun g _ => h f g
    have h'' := add_eq_zero_iff_eq_neg.2 h'
    rw [← two_smul ℂ] at h''
    exact (smul_eq_zero.1 h'').resolve_left two_ne_zero
  rw [h3, h4, hS, hS, hcomm, ← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h0]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hW, smul_add, sub_add_cancel_right, smul_neg, smul_neg, neg_neg, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  simp only [u]
  push_cast
  ring

end Published2.FormalConnection.StrandsSanity
