import Canon.Other.Proofs.Lemmas.Topology.Plane.StarPush.Rays
import Mathlib.Data.Real.Sign

/-!
# Turning along the rays of a star function

The star function is constant along rays, so along each of its zero rays it rises or falls only
by turning, at a speed that does not depend on the point of the ray. A smooth function on the
plane has, inside the unit disc, prescribed signs on finitely many rays from the origin.

## Main results

* `Canon.StarPush.exists_contDiff_sign_rays`
* `Canon.StarPush.fderiv_starFunction_radial`, `Canon.StarPush.fderiv_starFunction_turn`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.StarPush

open SlitPush

variable {points : Finset ℂ} {m : ℝ} {p w : ℂ}

/-- Along a ray the derivative of the star function shrinks with the radius. -/
theorem fderiv_starFunction_mul (h0 : ∀ p ∈ points, p ≠ 0) (hw : w ≠ 0) {t : ℝ} (ht : 0 < t)
    (v : ℂ) : fderiv ℝ (starFunction m points) (t • w) (t • v) =
      fderiv ℝ (starFunction m points) w v := by
  have hd : HasFDerivAt (starFunction m points)
      (fderiv ℝ (starFunction m points) (t • w)) (t • w) :=
    ((contDiffAt_starFunction m h0 (smul_ne_zero ht.ne' hw)).differentiableAt
      (by simp)).hasFDerivAt
  have hc := hd.comp w ((hasFDerivAt_id w).const_smul t)
  have he : (fun z : ℂ => starFunction m points (t • z)) = starFunction m points :=
    funext fun z => by rw [Complex.real_smul, starFunction_mul m points ht]
  have hc' : HasFDerivAt (starFunction m points)
      ((fderiv ℝ (starFunction m points) (t • w)).comp (t • ContinuousLinearMap.id ℝ ℂ)) w :=
    hc.congr_of_eventuallyEq (Eventually.of_forall fun z => (congrFun he z).symm)
  rw [hc'.fderiv]
  rfl

/-- The derivative of the star function along the radius is zero. -/
theorem fderiv_starFunction_radial (h0 : ∀ p ∈ points, p ≠ 0) (hw : w ≠ 0) :
    fderiv ℝ (starFunction m points) w w = 0 := by
  have hd : HasFDerivAt (starFunction m points) (fderiv ℝ (starFunction m points) w) w :=
    ((contDiffAt_starFunction m h0 hw).differentiableAt (by simp)).hasFDerivAt
  have h1 := hd.comp_hasDerivAt_of_eq (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const w) (by simp)
  have h2 : (starFunction m points ∘ fun t : ℝ => t • w) =ᶠ[𝓝 1]
      fun _ => starFunction m points w := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    rw [comp_apply, Complex.real_smul, starFunction_mul m points ht]
  simpa using h1.unique ((hasDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq h2)

/-- At a zero where the star function rises along some vector, it rises or falls by turning, and
another function that is zero along the ray and rises along the same vector does alike. -/
theorem fderiv_starFunction_turn (h0 : ∀ p ∈ points, p ≠ 0) (hw : w ≠ 0) {k : ℂ → ℝ}
    (hk : fderiv ℝ k w w = 0) {v : ℂ} (hv : 0 < fderiv ℝ (starFunction m points) w v)
    (hkv : 0 < fderiv ℝ k w v) :
    0 < fderiv ℝ (starFunction m points) w (Complex.I * w) *
      fderiv ℝ k w (Complex.I * w) := by
  set a := (v / w).re
  set b := (v / w).im
  have hsplit : v = a • w + b • (Complex.I * w) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ hw]
  rw [hsplit, map_add, map_smul, map_smul, fderiv_starFunction_radial h0 hw, smul_zero, zero_add,
    smul_eq_mul] at hv
  rw [hsplit, map_add, map_smul, map_smul, hk, smul_zero, zero_add, smul_eq_mul] at hkv
  have hb : 0 < b ^ 2 := pow_two_pos_of_ne_zero fun h => by simp [h] at hv
  nlinarith [mul_pos hv hkv]

/-- **Signs on rays.** Inside the unit disc a smooth function has the signs of given nonzero
numbers on finitely many rays. -/
theorem exists_contDiff_sign_rays (R : Finset Circle) (f : Circle → ℝ) :
    ∃ β : ℂ → ℝ, ContDiff ℝ ∞ β ∧
      ∀ u ∈ R, f u ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f u * β ((t : ℂ) * u) := by
  classical
  -- the sign at a unit, zero off the rays, and the factor killing the other lines
  set a : ℂ → ℝ := fun z => ∑ x ∈ R.filter fun x : Circle => (x : ℂ) = z, Real.sign (f x)
  set Q : Circle → ℂ → ℝ := fun u w =>
    ∏ x ∈ R.filter fun x : Circle => (x : ℂ) ≠ u ∧ (x : ℂ) ≠ -u, ((w * (starRingEnd ℂ) x).im) ^ 2
  set term : Circle → ℂ → ℝ := fun u w =>
    Q u w * (a u + a (-u) + (w * (starRingEnd ℂ) u).re * (a u - a (-u)))
  refine ⟨fun w => ∑ u ∈ R, term u w, ?_, fun u hu hf t ht => ?_⟩
  · refine ContDiff.sum fun u _ => (ContDiff.mul (contDiff_prod fun x _ => ?_) ?_)
    · exact ((Complex.imCLM.contDiff.comp (contDiff_id.mul contDiff_const)).pow 2)
    · exact contDiff_const.add
        ((Complex.reCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const)
  have hau : a u = Real.sign (f u) := by
    have h : (R.filter fun x : Circle => (x : ℂ) = u) = {u} := by
      ext x
      simp only [Finset.mem_filter, Circle.coe_inj, Finset.mem_singleton]
      exact ⟨And.right, fun h => ⟨h ▸ hu, h⟩⟩
    show ∑ x ∈ R.filter (fun x : Circle => (x : ℂ) = u), _ = _
    rw [h, Finset.sum_singleton]
  have habs : ∀ z, |a z| ≤ 1 := fun z => by
    rcases (R.filter fun x : Circle => (x : ℂ) = z).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [a, h]
    · simp only [a]
      rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => absurd
        (Circle.ext ((Finset.mem_filter.1 hy).2.trans (Finset.mem_filter.1 hx).2.symm)) hne]
      rcases Real.sign_apply_eq (f x) with h | h | h <;> rw [h] <;> norm_num
  have hunit : ∀ x : Circle, (x : ℂ) * (starRingEnd ℂ) x = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  have hQpos : 0 < Q u ((t : ℂ) * u) := Finset.prod_pos fun x hx => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    refine pow_two_pos_of_ne_zero fun h => ?_
    have him : ((u : ℂ) * (starRingEnd ℂ) x).im = 0 := by
      rw [mul_assoc, Complex.im_ofReal_mul] at h
      exact (mul_eq_zero.1 h).resolve_left ht.1.ne'
    have hn : ‖(u : ℂ) * (starRingEnd ℂ) x‖ = 1 := by simp [Circle.norm_coe]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = (u : ℂ) * (starRingEnd ℂ) x :=
      ⟨_, Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)⟩
    rw [← hr, Complex.norm_real, Real.norm_eq_abs] at hn
    have hu' : (u : ℂ) = r * x := by
      rw [hr, mul_assoc, mul_comm ((starRingEnd ℂ) x), hunit, mul_one]
    rcases (abs_eq zero_le_one).1 hn with h' | h' <;> subst h'
    · exact h1 (by simpa using hu'.symm)
    · exact h2 (by rw [hu']; simp)
  -- the value of a term on the ray
  have hterm : ∀ x ∈ R, term x ((t : ℂ) * u) = 0 ∨
      term x ((t : ℂ) * u) = Q u ((t : ℂ) * u) * (a u * (1 + t) + a (-u) * (1 - t)) := by
    intro x _
    by_cases hx : (x : ℂ) = u
    · right
      obtain rfl : x = u := Circle.ext hx
      simp only [term, mul_assoc, hunit, mul_one, Complex.ofReal_re]
      ring
    by_cases hx' : (x : ℂ) = -u
    · right
      have hQ : Q x = Q u := by
        funext w
        simp only [Q]
        rw [show (R.filter fun y : Circle => (y : ℂ) ≠ x ∧ (y : ℂ) ≠ -x) =
          R.filter fun y : Circle => (y : ℂ) ≠ u ∧ (y : ℂ) ≠ -u from
            Finset.filter_congr fun y _ => by rw [hx', neg_neg]; exact and_comm]
      have hre : ((t : ℂ) * u * (starRingEnd ℂ) x).re = -t := by
        rw [hx', map_neg, mul_neg, mul_assoc, hunit, mul_one]; simp
      simp only [term, hQ, hre]
      rw [hx', neg_neg]
      ring
    · left
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hu,
        fun h => hx h.symm, fun h => hx' (by rw [h, neg_neg])⟩) ?_) _
      rw [mul_assoc, hunit]
      simp
  have hsign : 0 < f u * (a u * (1 + t) + a (-u) * (1 - t)) := by
    rw [hau]
    have h := habs (-u)
    rw [abs_le] at h
    rcases hf.lt_or_gt with h' | h'
    · rw [Real.sign_of_neg h']
      nlinarith [mul_le_mul_of_nonneg_right h.2 (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t), ht.1]
    · rw [Real.sign_of_pos h']
      nlinarith [mul_le_mul_of_nonneg_right h.1 (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t), ht.1]
  rw [Finset.mul_sum]
  refine Finset.sum_pos' (fun x hx => ?_) ⟨u, hu, ?_⟩
  · rcases hterm x hx with h | h <;> rw [h]
    · rw [mul_zero]
    · rw [mul_left_comm]; exact (mul_pos hQpos hsign).le
  · simp only [term, mul_assoc, hunit, mul_one, Complex.ofReal_re]
    rw [show Q u ((t : ℂ) * u) * (a u + a (-u) + t * (a u - a (-u))) =
      Q u ((t : ℂ) * u) * (a u * (1 + t) + a (-u) * (1 - t)) by ring, mul_left_comm]
    exact mul_pos hQpos hsign

end Canon.StarPush

end
