import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The velocity of a simple closed plane curve turns an odd number of times

For a closed curve `c` of period one without double points the secant map
`(s, t) ↦ (c t - c s) / ((t - s) (1 - (t - s)))` extends without zeros to `0 ≤ t - s ≤ 1`. It
deforms the velocity to a loop that changes sign after half a period, whose winding is odd.
-/

noncomputable section

open Complex MeasureTheory
open scoped Real Topology

namespace Canon

variable {c c' : ℝ → ℂ}

/-- The mean of `c'` from `s` to `t`. -/
def meanSlope (c' : ℝ → ℂ) (s t : ℝ) : ℂ := ∫ r in (0 : ℝ)..1, c' (s + r * (t - s))

lemma continuous_meanSlope (hc' : Continuous c') :
    Continuous fun p : ℝ × ℝ => meanSlope c' p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) r => c' (p.1 + r * (p.2 - p.1))) (by fun_prop) 0 1

lemma sub_mul_meanSlope (hd : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c') (s t : ℝ) :
    ((t - s : ℝ) : ℂ) * meanSlope c' s t = c t - c s := by
  have h : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r => c (s + r * (t - s))) (((t - s : ℝ) : ℂ) * c' (s + r * (t - s))) r :=
    fun r _ => by
      have := (hd (s + r * (t - s))).scomp r (((hasDerivAt_id r).mul_const (t - s)).const_add s)
      rw [one_mul, Complex.real_smul] at this
      exact this
  rw [meanSlope, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

lemma meanSlope_self (t : ℝ) : meanSlope c' t t = c' t := by simp [meanSlope]

/-- The secant of a closed curve, finite at both ends of a period. -/
def periodSecant (c' : ℝ → ℂ) (s t : ℝ) : ℂ := meanSlope c' s t - meanSlope c' t (s + 1)

/-- The velocity of a closed curve of period one without double points has odd winding. -/
theorem exists_odd_hasLogShift_deriv (hd : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c')
    (hp : Function.Periodic c 1) (hne : ∀ t, c' t ≠ 0)
    (hinj : ∀ s t, c s = c t → ∃ n : ℤ, t = s + n) : ∃ m : ℤ, HasLogShift c' (2 * m + 1) := by
  have hp' : Function.Periodic c' 1 := fun t => by
    have h := (hd (t + 1)).comp_add_const t 1
    rw [show (fun x => c (x + 1)) = c from funext hp] at h
    exact h.unique (hd t)
  have hshift : ∀ s t, meanSlope c' (s + 1) (t + 1) = meanSlope c' s t := fun s t => by
    refine intervalIntegral.integral_congr fun r _ => ?_
    show c' (s + 1 + r * (t + 1 - (s + 1))) = c' (s + r * (t - s))
    rw [show s + 1 + r * (t + 1 - (s + 1)) = s + r * (t - s) + 1 by ring, hp']
  have hzero : ∀ t, meanSlope c' t (t + 1) = 0 := fun t => by
    simpa [hp t] using sub_mul_meanSlope hd hc' t (t + 1)
  have hformula : ∀ s t, ((t - s : ℝ) : ℂ) * (1 - ((t - s : ℝ) : ℂ)) * periodSecant c' s t =
      c t - c s := fun s t => by
    have e1 := sub_mul_meanSlope hd hc' s t
    have e2 := sub_mul_meanSlope hd hc' t (s + 1)
    rw [hp s] at e2
    push_cast at e1 e2 ⊢
    rw [periodSecant]
    linear_combination (1 - ((t : ℂ) - s)) * e1 - ((t : ℂ) - s) * e2
  have hdiag : ∀ t, periodSecant c' t t = c' t := fun t => by
    rw [periodSecant, meanSlope_self, hzero, sub_zero]
  have hnz : ∀ s t, 0 ≤ t - s → t - s ≤ 1 → periodSecant c' s t ≠ 0 := fun s t h0 h1 h => by
    rcases eq_or_lt_of_le h0 with e | h0'
    · obtain rfl : t = s := by linarith
      exact hne t (by rw [← hdiag t, h])
    rcases eq_or_lt_of_le h1 with e | h1'
    · obtain rfl : t = s + 1 := by linarith
      rw [periodSecant, hzero, meanSlope_self, hp', zero_sub, neg_eq_zero] at h
      exact hne s h
    have hcs := hformula s t
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hcs
    obtain ⟨n, hn⟩ := hinj _ _ hcs
    have ha : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    have hb : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
    omega
  -- the two parameters run round the triangle `0 ≤ s ≤ t ≤ 1`
  let w : ℝ → ℝ := fun u => min (Int.fract u) (1 - Int.fract u)
  let lam : ℝ → ℝ := fun l => max 0 (min 1 l)
  have hw : Continuous w :=
    ContinuousOn.comp_fract'' (β := ℝ) (f := fun x => min x (1 - x)) (by fun_prop) (by norm_num)
  have hwp : Function.Periodic w 1 := fun u => by simp [w]
  have hw0 : ∀ u, 0 ≤ w u ∧ w u ≤ 1 / 2 := fun u => by
    have h1 := Int.fract_nonneg u
    have h2 := Int.fract_lt_one u
    refine ⟨le_min h1 (by linarith), ?_⟩
    rcases le_total (Int.fract u) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  let F : ℝ → ℝ → ℂ := fun l u => periodSecant c' (u - lam l * w u) (u + lam l * w u)
  have hFc : Continuous (Function.uncurry F) := by
    have h : Continuous fun p : ℝ × ℝ => periodSecant c' p.1 p.2 :=
      (continuous_meanSlope hc').sub ((continuous_meanSlope hc').comp
        (continuous_snd.prodMk (continuous_fst.add continuous_const)))
    exact h.comp (f := fun p : ℝ × ℝ => (p.2 - lam p.1 * w p.2, p.2 + lam p.1 * w p.2))
      (by fun_prop)
  have hFp : ∀ l, Function.Periodic (F l) 1 := fun l u => by
    show periodSecant c' _ _ = periodSecant c' _ _
    simp only [hwp u, periodSecant]
    rw [show u + 1 - lam l * w u = u - lam l * w u + 1 by ring,
      show u + 1 + lam l * w u = u + lam l * w u + 1 by ring, hshift, hshift]
  have hF0 : ∀ l u, F l u ≠ 0 := fun l u => hnz _ _ (by
    nlinarith [(hw0 u).1, le_max_left (0 : ℝ) (min 1 l)]) (by
    nlinarith [(hw0 u).1, (hw0 u).2, le_max_left (0 : ℝ) (min 1 l),
      max_le (zero_le_one (α := ℝ)) (min_le_left 1 l)])
  -- at the far end the loop changes sign after half a period
  have hanti : ∀ u, F 1 (u + 1 / 2) = -F 1 u := fun u => by
    have key : ∀ v ∈ Set.Ico (0 : ℝ) (1 / 2), F 1 (v + 1 / 2) = -F 1 v := fun v hv => by
      have h1 : w v = v := by
        simp only [w, Int.fract_eq_self.2 ⟨hv.1, by linarith [hv.2]⟩]
        exact min_eq_left (by linarith [hv.2])
      have h2 : w (v + 1 / 2) = 1 / 2 - v := by
        simp only [w, Int.fract_eq_self.2
          (⟨by linarith [hv.1], by linarith [hv.2]⟩ : 0 ≤ v + 1 / 2 ∧ v + 1 / 2 < 1)]
        rw [min_eq_right (by linarith [hv.1])]
        ring
      show periodSecant c' _ _ = -periodSecant c' _ _
      simp only [lam, min_self, max_eq_right zero_le_one, one_mul, h1, h2, periodSecant]
      have e := hshift 0 (v + v)
      rw [zero_add] at e
      rw [show v + 1 / 2 + (1 / 2 - v) = (1 : ℝ) by ring,
        show v + 1 / 2 - (1 / 2 - v) = v + v by ring, sub_self, zero_add, e, neg_sub]
    have hfr := Int.fract_nonneg u
    have hper : ∀ x : ℝ, F 1 (x + ⌊u⌋) = F 1 x := fun x => by simpa using (hFp 1).int_mul ⌊u⌋ x
    conv_lhs => rw [← Int.fract_add_floor u, add_right_comm, hper]
    conv_rhs => rw [← Int.fract_add_floor u, hper]
    rcases lt_or_ge (Int.fract u) (1 / 2) with h | h
    · exact key _ ⟨hfr, h⟩
    · have := key (Int.fract u - 1 / 2) ⟨by linarith, by linarith [Int.fract_lt_one u]⟩
      rw [sub_add_cancel] at this
      rw [show Int.fract u + 1 / 2 = Int.fract u - 1 / 2 + 1 by ring, hFp, this, neg_neg]
  obtain ⟨θ, hθ, eθ⟩ := exists_continuous_log (hFc.comp (continuous_const.prodMk continuous_id))
    fun u => hF0 1 u
  have hkey : ∀ u, ∃ n : ℤ, θ (u + 1 / 2) - θ u = (2 * n + 1) * (π * I) := fun u => by
    have h : exp (θ (u + 1 / 2)) = exp (θ u + π * I) := by
      rw [Complex.exp_add, exp_pi_mul_I, eθ, eθ]
      simpa using hanti u
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    exact ⟨n, by rw [hn]; ring⟩
  choose n hn using hkey
  have hcn : Continuous fun u => (n u : ℝ) := by
    have : (fun u => (n u : ℝ)) = fun u => ((((θ (u + 1 / 2) - θ u) / (π * I)).re - 1) / 2) := by
      funext u
      rw [hn, mul_div_cancel_right₀ _ (by simp [Real.pi_ne_zero, I_ne_zero])]
      simp
    rw [this]
    fun_prop
  have hconst : ∀ u, n u = n 0 := fun u => PreconnectedSpace.constant (α := ℝ) inferInstance
    (Int.isClosedEmbedding_coe_real.continuous_iff.2 hcn)
  refine ⟨n 0, ?_⟩
  have h1 : HasLogShift (F 1) (2 * n 0 + 1) := ⟨θ, hθ, eθ, fun u => by
    have a := hn u
    have b := hn (u + 1 / 2)
    rw [hconst] at a b
    rw [show u + 1 / 2 + 1 / 2 = u + 1 by ring] at b
    push_cast
    linear_combination a + b⟩
  have h0 := hasLogShift_of_homotopy hFc hFp hF0 h1 0
  rwa [show F 0 = c' from funext fun u => by simp [F, lam, hdiag]] at h0

end Canon

end
