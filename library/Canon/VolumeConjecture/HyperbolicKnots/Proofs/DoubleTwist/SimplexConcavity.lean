import Canon.Lemmas.Hyperbolic.Lobachevsky.AngleConcavity
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.RealRate
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Concavity of Lobachevsky's function on a simplex

The sum of the values of Lobachevsky's function at the angles of a polygon with angle sum `π` is a
concave function of the angles.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.sum_lobachevsky_le`: the tangent hyperplanes are above the
  graph.
* `KashaevVolumeConjecture.DoubleTwist.sum_lobachevsky_le_card_mul`: the maximum.
* `KashaevVolumeConjecture.DoubleTwist.concaveOn_sum_lobachevsky`: the concavity for quadrilaterals.
-/

noncomputable section

open Real Set Finset Hyperbolic

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

variable {ι : Type*} {a p ξ : ι → ℝ}

/-- The cotangents of angles with a sum below `π` against the cotangent of the sum. -/
theorem cot_mul_sq_le_sum {s : Finset ι} (hs : s.Nonempty) (ha : ∀ i, 0 < a i)
    (ha₁ : ∑ i ∈ s, a i < 1) :
    cos (π * ∑ i ∈ s, a i) / sin (π * ∑ i ∈ s, a i) * (∑ i ∈ s, ξ i) ^ 2 ≤
      ∑ i ∈ s, cos (π * a i) / sin (π * a i) * ξ i ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    have h0 : ∀ t, 0 < t → t < 1 → 0 < sin (π * t) := fun t h0 h1 =>
      sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (by nlinarith [pi_pos])
    have h1 := sum_pos (fun j _ => ha j) hs
    have h2 := ha i
    rw [sum_cons] at ha₁
    rw [sum_cons, sum_cons, sum_cons]
    have h3 := ih (by linarith)
    have h4 := cot_form_nonneg (h0 _ h2 (by linarith)) (h0 _ h1 (by linarith))
      (c := π - π * (a i + ∑ j ∈ s, a j)) (by rw [sin_pi_sub]; exact h0 _ (by linarith) ha₁)
      (by ring) (show ξ i + ∑ j ∈ s, ξ j + -(ξ i + ∑ j ∈ s, ξ j) = 0 by ring)
    rw [sin_pi_sub, cos_pi_sub, neg_div, neg_mul, neg_sq] at h4
    linarith

variable [Fintype ι]

/-- The cotangents of the angles of a polygon with angle sum `π` are a positive form on the vectors
with sum `0`. -/
theorem sum_cot_mul_sq_nonneg (ha : ∀ i, 0 < a i) (ha₁ : ∑ i, a i = 1) (hξ : ∑ i, ξ i = 0) :
    0 ≤ ∑ i, cos (π * a i) / sin (π * a i) * ξ i ^ 2 := by
  classical
  cases isEmpty_or_nonempty ι
  · simp
  inhabit ι
  rw [← add_sum_erase univ _ (mem_univ default)] at ha₁ hξ ⊢
  rcases (univ.erase (default : ι)).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, add_zero] at hξ ⊢
    simp [hξ]
  · have h1 := cot_mul_sq_le_sum (ξ := ξ) h ha (by linarith [ha default])
    rw [show π * ∑ i ∈ univ.erase default, a i = π - π * a default by linear_combination π * ha₁,
      sin_pi_sub, cos_pi_sub, neg_div, neg_mul,
      show ∑ i ∈ univ.erase default, ξ i = -ξ default by linarith, neg_sq] at h1
    linarith

/-- **Tangent hyperplanes** of the sum of the values of Lobachevsky's function on the simplex. -/
theorem sum_lobachevsky_le [Nontrivial ι] (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (ha : a ∈ stdSimplex ℝ ι) :
    ∑ i, lobachevsky (π * a i) ≤
      ∑ i, (lobachevsky (π * p i) - π * (a i - p i) * log (2 * sin (π * p i))) := by
  classical
  have hq : ∀ t ∈ Ico (0 : ℝ) 1, ∀ i, 0 < p i + t * (a i - p i) := fun t ht i => by
    nlinarith [hp i, ha.1 i, ht.1, ht.2, mul_nonneg ht.1 (ha.1 i), mul_pos (sub_pos.2 ht.2) (hp i)]
  have hq₁ : ∀ t, ∑ i, (p i + t * (a i - p i)) = 1 := fun t => by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hp₁, ha.2]
    ring
  have hs : ∀ t ∈ Ico (0 : ℝ) 1, ∀ i, 0 < sin (π * p i + t * (π * (a i - p i))) := fun t ht i => by
    have h1 : p i + t * (a i - p i) < 1 := by
      have h := hq₁ t
      rw [← add_sum_erase univ _ (mem_univ i)] at h
      have h2 : 0 < ∑ j ∈ univ.erase i, (p j + t * (a j - p j)) :=
        sum_pos (fun j _ => hq t ht j) ((exists_ne i).imp fun j hj => by simp [hj])
      linarith
    rw [show π * p i + t * (π * (a i - p i)) = π * (p i + t * (a i - p i)) by ring]
    exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hq t ht i)) (by nlinarith [pi_pos])
  have h := le_parabola_of_deriv2_le
    (f := fun t => ∑ i, lobachevsky (π * p i + t * (π * (a i - p i))))
    (f' := fun t => ∑ i, -(π * (a i - p i) * log (2 * sin (π * p i + t * (π * (a i - p i))))))
    (f'' := fun t => ∑ i, -(π * (a i - p i) * (π * (a i - p i) *
      (cos (π * p i + t * (π * (a i - p i))) / sin (π * p i + t * (π * (a i - p i)))))))
    (K := 0) zero_le_one ?_ ?_ ?_ ?_
  · simp only [zero_mul, add_zero, one_mul, mul_one, zero_div] at h
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · exact sum_congr rfl fun i _ => by ring_nf
    · rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
  · exact (continuous_finsetSum _ fun i _ =>
      lobachevsky_continuous.comp (by fun_prop)).continuousOn
  · exact fun t ht => HasDerivAt.fun_sum fun i _ => hasDerivAt_lobachevsky_line (hs t ht i).ne'
  · exact fun t ht => HasDerivAt.fun_sum fun i _ =>
      ((hasDerivAt_log_two_mul_sin_line (hs t ht i).ne').const_mul _).neg
  · intro t ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h1 := sum_cot_mul_sq_nonneg (ξ := fun i => π * (a i - p i)) (hq t ht') (hq₁ t) (by
      rw [← mul_sum, sum_sub_distrib, hp₁, ha.2, sub_self, mul_zero])
    rw [← neg_nonneg, ← sum_neg_distrib]
    refine h1.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [show π * p i + t * (π * (a i - p i)) = π * (p i + t * (a i - p i)) by ring]
    ring

/-- **The sum of the values of Lobachevsky's function** on the simplex is largest at the centre. -/
theorem sum_lobachevsky_le_card_mul (ha : a ∈ stdSimplex ℝ ι) :
    ∑ i, lobachevsky (π * a i) ≤ Fintype.card ι * lobachevsky (π / Fintype.card ι) := by
  have h0 : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using ha.2
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rcases subsingleton_or_nontrivial ι with h | h
  · inhabit ι
    have h1 := ha.2
    rw [Fintype.sum_subsingleton _ default] at h1 ⊢
    rw [h1, Fintype.card_eq_one_iff_nonempty_unique.2 ⟨Unique.mk' ι⟩]
    simp
  · refine (sum_lobachevsky_le (p := fun _ => 1 / Fintype.card ι) (fun _ => by positivity) ?_
      ha).trans (le_of_eq ?_)
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hc.ne']
    · rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ha.2, sum_const, sum_const,
        card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one_div_cancel hc.ne', sub_self, mul_zero,
        zero_mul, sub_zero, mul_one_div]

/-- **Concavity** of the sum of the values of Lobachevsky's function on the simplex. -/
theorem concaveOn_sum_lobachevsky :
    ConcaveOn ℝ (stdSimplex ℝ (Fin 4)) fun a => ∑ i, lobachevsky (π * a i) := by
  refine ⟨convex_stdSimplex ℝ _, fun x hx y hy s t hs ht hst => ?_⟩
  -- the points moved towards the centre
  let q (z : Fin 4 → ℝ) (ε : ℝ) (i : Fin 4) : ℝ := z i + ε * (1 / 4 - z i)
  have hq : ∀ z ∈ stdSimplex ℝ (Fin 4), ∀ ε ∈ Ioo (0 : ℝ) 1,
      (∀ i, 0 < q z ε i) ∧ ∑ i, q z ε i = 1 := fun z hz ε hε => by
    refine ⟨fun i => ?_, ?_⟩
    · have h := mul_nonneg (sub_pos.2 hε.2).le (hz.1 i)
      simp only [q]
      linarith [hε.1]
    · simp only [q]
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hz.2]
      norm_num
  have hc : ∀ z, Continuous fun ε => ∑ i, lobachevsky (π * q z ε i) := fun z =>
    continuous_finsetSum _ fun i _ => lobachevsky_continuous.comp (by fun_prop)
  have hz := convex_stdSimplex ℝ (Fin 4) hx hy hs ht hst
  have h : Icc (0 : ℝ) 1 ⊆ {ε | s * ∑ i, lobachevsky (π * q x ε i) +
      t * ∑ i, lobachevsky (π * q y ε i) ≤ ∑ i, lobachevsky (π * q (s • x + t • y) ε i)} := by
    rw [← closure_Ioo zero_ne_one]
    refine closure_minimal (fun ε hε => ?_) (isClosed_le (by fun_prop) (by fun_prop))
    obtain ⟨h1, h2⟩ := hq _ hz ε hε
    have h3 := hq _ hx ε hε
    have h4 := hq _ hy ε hε
    have h5 := mul_le_mul_of_nonneg_left
      (sum_lobachevsky_le h1 h2 ⟨fun i => (h3.1 i).le, h3.2⟩) hs
    have h6 := mul_le_mul_of_nonneg_left
      (sum_lobachevsky_le h1 h2 ⟨fun i => (h4.1 i).le, h4.2⟩) ht
    refine (add_le_add h5 h6).trans (le_of_eq ?_)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain rfl : t = 1 - s := by linarith
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simpa [q] using h (left_mem_Icc.2 zero_le_one)

end KashaevVolumeConjecture.DoubleTwist
