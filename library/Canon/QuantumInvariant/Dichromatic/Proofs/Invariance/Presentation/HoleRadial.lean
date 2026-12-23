/-
Radial changes of coordinate about a hole of a hollow ball.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The radial coordinate of a hole

A profile `g` of a hole vanishes from the squared radius `ν` on and is one exactly at the squared
radius `q` of the inner boundary.  A change `A` of the squared radius sends zero to `q` and fixes
everything from `ν` on; then `1 - g ∘ A` is the squared radius times a positive smooth function.

## Main definitions and results

* `HandleCalculus.IsHoleProfile`: the profile of a hole.
* `HandleCalculus.IsRadialChange`: a change of the squared radius with its inverse and the positive
  factor.
* `HandleCalculus.IsHoleProfile.exists_isRadialChange`: every profile has such a change.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace HandleCalculus

/-- The function `g` of the squared distance from the centre is the profile of a hole: zero from
`ν` on, equal to one at `q` only, with negative derivative there, and greater than one inside. -/
structure IsHoleProfile (g : ℝ → ℝ) (ν q : ℝ) : Prop where
  /-- The profile is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- The inner boundary has a positive radius. -/
  pos : 0 < q
  /-- The inner boundary lies inside the hole. -/
  lt : q < ν
  /-- The profile vanishes off the hole. -/
  eq_zero : ∀ x, ν ≤ x → g x = 0
  /-- The inner boundary. -/
  eq_one : g q = 1
  /-- Inside the inner boundary the profile exceeds one. -/
  one_lt : ∀ x, 0 ≤ x → x < q → 1 < g x
  /-- Outside the inner boundary the profile is less than one. -/
  lt_one : ∀ x, q < x → g x < 1
  /-- The inner boundary is regular. -/
  deriv_neg : deriv g q < 0

/-- `A` with the inverse `B` changes the squared radius, zero going to `q` and everything from `ν`
on staying, and `m` is the positive factor by which `1 - g ∘ A` is the squared radius. -/
structure IsRadialChange (g : ℝ → ℝ) (ν q : ℝ) (A B m : ℝ → ℝ) : Prop where
  /-- The change is smooth. -/
  contDiff : ContDiff ℝ ∞ A
  /-- The inverse is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ B
  /-- The change increases. -/
  strictMono : StrictMono A
  /-- The inverse is a left inverse. -/
  leftInverse : LeftInverse B A
  /-- The inverse is a right inverse. -/
  rightInverse : RightInverse B A
  /-- Zero goes to the inner boundary. -/
  map_zero : A 0 = q
  /-- Off the hole the change is the identity. -/
  eq_self : ∀ x, ν ≤ x → A x = x
  /-- The factor is smooth. -/
  contDiff_factor : ContDiff ℝ ∞ m
  /-- The factor is positive. -/
  factor_pos : ∀ x, 0 ≤ x → 0 < m x
  /-- The factor is that of `1 - g ∘ A`. -/
  one_sub_eq : ∀ x, 1 - g (A x) = x * m x

namespace IsRadialChange

variable {g A B m : ℝ → ℝ} {ν q : ℝ}

/-- The inverse increases. -/
theorem strictMono_inv (h : IsRadialChange g ν q A B m) : StrictMono B := fun x y hxy =>
  h.strictMono.lt_iff_lt.1 (by rwa [h.rightInverse x, h.rightInverse y])

/-- The inverse fixes the outside of the hole. -/
theorem inv_eq_self (h : IsRadialChange g ν q A B m) {x : ℝ} (hx : ν ≤ x) : B x = x :=
  (congrArg B (h.eq_self x hx).symm).trans (h.leftInverse x)

/-- The inverse sends the inner boundary to zero. -/
theorem inv_map (h : IsRadialChange g ν q A B m) : B q = 0 := h.map_zero ▸ h.leftInverse 0

end IsRadialChange

/-- Every profile has a change of the squared radius. -/
theorem IsHoleProfile.exists_isRadialChange {g : ℝ → ℝ} {ν q : ℝ} (hg : IsHoleProfile g ν q) :
    ∃ A B m, IsRadialChange g ν q A B m := by
  have hq := hg.pos
  have hqν := hg.lt
  set b := (q + ν) / 2 with hb
  have hb0 : 0 < b := by simp only [hb]; linarith
  have hbν : 0 < ν - b := by simp only [hb]; linarith
  have hqb : q / b < 1 := (div_lt_one hb0).2 (by simp only [hb]; linarith)
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((x - b) / (ν - b)) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχm : Monotone χ := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy b) hbν.le)
  have hχ1 : ∀ x, ν ≤ x → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hbν).2 (by linarith))
  have hχ0 : ∀ x, x ≤ b → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hbν.le)
  set A : ℝ → ℝ := fun x => x + (1 - χ x) * (q * (1 - x / b)) with hA
  have hAs : ContDiff ℝ ∞ A := contDiff_id.add ((contDiff_const.sub hχs).mul
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const _))))
  have hder : ∀ x, HasDerivAt A (1 + (-(deriv χ x) * (q * (1 - x / b)) +
      (1 - χ x) * (q * (-(1 / b))))) x := fun x => by
    simpa using (hasDerivAt_id x).fun_add
      ((((hχs.differentiable (by simp) x).hasDerivAt).const_sub 1).fun_mul
        ((((hasDerivAt_id x).div_const b).const_sub 1).const_mul q))
  have hAd : ∀ x, 0 < deriv A x := fun x => by
    rw [(hder x).deriv]
    have h1 : (1 - χ x) * (q / b) ≤ q / b := mul_le_of_le_one_left (by positivity)
      (by linarith [Real.smoothTransition.nonneg ((x - b) / (ν - b))])
    have h2 : 0 ≤ -(deriv χ x) * (q * (1 - x / b)) := by
      rcases lt_or_ge x b with hx | hx
      · have hev : χ =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hx] with y hy using hχ0 y hy.le
        simp [hev.deriv_eq]
      · have hx' : q * (1 - x / b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith [(one_le_div hb0).2 hx])
        nlinarith [hχm.deriv_nonneg (x := x)]
    have h3 : (1 - χ x) * (q * (-(1 / b))) = -((1 - χ x) * (q / b)) := by ring
    linarith
  have hmono : StrictMono A := strictMono_of_deriv_pos hAd
  have hsurj : Surjective A := fun y => by
    set x₀ := min b ((y - q) / (1 - q / b))
    have hlo : A x₀ ≤ y := by
      have h : x₀ * (1 - q / b) ≤ y - q :=
        (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
      have : A x₀ = x₀ * (1 - q / b) + q := by
        simp only [hA, hχ0 _ (min_le_left b _), x₀]
        ring
      linarith
    have hhi : y ≤ A (max ν y) := by
      rw [show A (max ν y) = max ν y by simp [hA, hχ1 _ (le_max_left ν y)]]
      exact le_max_right _ _
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      ((min_le_left _ _).trans ((by linarith : b ≤ ν).trans (le_max_left ν y)))
      hAs.continuous.continuousOn (show y ∈ Icc (A x₀) (A (max ν y)) from ⟨hlo, hhi⟩)
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective A hsurj
  have hBs : ContDiff ℝ ∞ e.symm := e.toHomeomorph.contDiff_symm_deriv (f' := deriv A)
    (fun t => (hAd t).ne') (fun t => (hAs.differentiable (by simp) t).hasDerivAt) hAs
  have hA0 : A 0 = q := by simp [hA, hχ0 0 hb0.le]
  set f : ℝ → ℝ := fun x => 1 - g (A x) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_const.sub (hg.contDiff.comp hAs)
  have hf0 : f 0 = 0 := by simp [hf, hA0, hg.eq_one]
  refine ⟨A, e.symm, fun x => Hadamard.meanFDeriv f x 1, hAs, hBs, hmono, e.symm_apply_apply,
    e.apply_symm_apply, hA0, fun x hx => by simp [hA, hχ1 x hx],
    (Hadamard.contDiff_meanFDeriv hfs).clm_apply contDiff_const, ?_, fun x => ?_⟩
  · intro x hx
    rcases hx.eq_or_lt with rfl | hx'
    · show 0 < Hadamard.meanFDeriv f 0 1
      rw [Hadamard.meanFDeriv_zero, fderiv_apply_one_eq_deriv]
      have h1 : HasDerivAt f (-(deriv g q * deriv A 0)) 0 := by
        have hc := (hg.contDiff.differentiable (by simp) (A 0)).hasDerivAt.comp 0
          (hAs.differentiable (by simp) 0).hasDerivAt
        rw [hA0] at hc
        exact hc.const_sub 1
      rw [h1.deriv]
      nlinarith [mul_neg_of_neg_of_pos hg.deriv_neg (hAd 0)]
    · have h := Hadamard.meanFDeriv_apply hfs x
      rw [hf0, sub_zero, show Hadamard.meanFDeriv f x x = x * Hadamard.meanFDeriv f x 1 by
        conv_lhs => arg 2; rw [← mul_one x, ← smul_eq_mul]
        rw [map_smul, smul_eq_mul]] at h
      have hpos : 0 < f x := by
        simp only [hf, sub_pos]
        exact hg.lt_one _ (hA0 ▸ hmono hx')
      exact pos_of_mul_pos_right (h ▸ hpos) hx
  · have h := Hadamard.meanFDeriv_apply hfs x
    rw [hf0, sub_zero, show Hadamard.meanFDeriv f x x = x * Hadamard.meanFDeriv f x 1 by
      conv_lhs => arg 2; rw [← mul_one x, ← smul_eq_mul]
      rw [map_smul, smul_eq_mul]] at h
    exact h.symm

end HandleCalculus

end
