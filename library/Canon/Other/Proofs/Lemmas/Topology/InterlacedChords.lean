import Canon.Other.Proofs.Lemmas.Skein.Positivity.ChordParity

/-!
# Interlaced chords of a disc meet

Two paths in the unit disc whose ends on the circle alternate have a common inner point. Nothing
is asked of their meetings: if there are none, the parity of their number is given by the turn of
the ends, which is a whole turn.

## Main results

* `Canon.ChordParity.meetings_nonempty_of_interlaced`
-/

noncomputable section

open Set
open scoped ComplexConjugate Real

namespace Canon.ChordParity

/-- Three points in turn round the unit circle turn anticlockwise. -/
lemma im_conj_exp_sub_pos {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c < a + 2 * π) :
    0 < (conj (Complex.exp (b * Complex.I) - Complex.exp (a * Complex.I)) *
      (Complex.exp (c * Complex.I) - Complex.exp (a * Complex.I))).im := by
  obtain ⟨x, rfl⟩ : ∃ x, b = a + 2 * x := ⟨(b - a) / 2, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, c = a + 2 * x + 2 * y := ⟨(c - a - 2 * x) / 2, by ring⟩
  suffices h : (conj (Complex.exp ((a + 2 * x : ℝ) * Complex.I) - Complex.exp (a * Complex.I)) *
      (Complex.exp ((a + 2 * x + 2 * y : ℝ) * Complex.I) - Complex.exp (a * Complex.I))).im =
      4 * Real.sin x * Real.sin y * Real.sin (x + y) by
    rw [h]
    have hx := Real.sin_pos_of_pos_of_lt_pi (x := x) (by linarith) (by linarith)
    have hy := Real.sin_pos_of_pos_of_lt_pi (x := y) (by linarith) (by linarith)
    have hxy := Real.sin_pos_of_pos_of_lt_pi (x := x + y) (by linarith) (by linarith)
    positivity
  simp only [Complex.mul_im, map_sub, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_add,
    Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
  grind [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

/-- **Interlaced chords meet.** Two paths inside the disc from the angle `a` to `c` and from `b` to
`d`, with `a < b < c < d` in one turn, have a common inner point. -/
theorem meetings_nonempty_of_interlaced {u v : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hu' : ∀ s ∈ Ioo (0 : ℝ) 1, ‖u s‖ < 1)
    (hv' : ∀ t ∈ Ioo (0 : ℝ) 1, ‖v t‖ < 1) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + 2 * π) (hu₀ : u 0 = Complex.exp (a * Complex.I))
    (hu₁ : u 1 = Complex.exp (c * Complex.I)) (hv₀ : v 0 = Complex.exp (b * Complex.I))
    (hv₁ : v 1 = Complex.exp (d * Complex.I)) : (meetings u v).Nonempty := by
  refine nonempty_iff_ne_empty.2 fun hemp => ?_
  have hper : ∀ x : ℝ, Complex.exp (((x + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp (x * Complex.I) := fun x => by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hanti : ∀ {p q : ℂ}, 0 < (conj q * p).im → (conj p * q).im < 0 := fun {p q} hh => by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hh ⊢
    linarith
  -- the four differences of the ends all turn clockwise
  let z : Fin 4 → ℂ := ![u 0 - v 0, u 1 - v 0, u 1 - v 1, u 0 - v 1]
  have hz : ∀ k, (conj (z k) * z (k + 1)).im < 0 := by
    simp only [z, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (conj (u 0 - v 0) * (u 1 - v 0)).im < 0
      rw [hu₀, hu₁, hv₀, ← hper a]
      exact hanti (im_conj_exp_sub_pos hbc (by linarith) (by linarith))
    · show (conj (u 1 - v 0) * (u 1 - v 1)).im < 0
      rw [hu₁, hv₀, hv₁, ← neg_sub (Complex.exp (b * Complex.I)),
        ← neg_sub (Complex.exp (d * Complex.I)), map_neg, neg_mul_neg, ← hper b]
      exact hanti (im_conj_exp_sub_pos hcd (by linarith) (by linarith))
    · show (conj (u 1 - v 1) * (u 0 - v 1)).im < 0
      rw [hu₀, hu₁, hv₁, ← hper a, ← hper c]
      exact hanti (im_conj_exp_sub_pos hda (by linarith) (by linarith))
    · show (conj (u 0 - v 1) * (u 0 - v 0)).im < 0
      rw [hu₀, hv₀, hv₁, ← neg_sub (Complex.exp (b * Complex.I)),
        ← neg_sub (Complex.exp (d * Complex.I)), map_neg, neg_mul_neg]
      exact hanti (im_conj_exp_sub_pos hab (by linarith) (by linarith))
  have hz0 : ∀ k, z k ≠ 0 := fun k e => by simpa [e] using hz k
  have hends : u 0 ≠ v 0 ∧ u 0 ≠ v 1 ∧ u 1 ≠ v 0 ∧ u 1 ≠ v 1 :=
    ⟨sub_ne_zero.1 (hz0 0), sub_ne_zero.1 (hz0 3), sub_ne_zero.1 (hz0 1), sub_ne_zero.1 (hz0 2)⟩
  have hnorm : ∀ x : ℝ, ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hpair : IsChordPair u v :=
    ⟨hu, hv, hu', hv', ⟨hu₀ ▸ hnorm a, hu₁ ▸ hnorm c⟩, ⟨hv₀ ▸ hnorm b, hv₁ ▸ hnorm d⟩, hends,
      fun x hx y hy e => absurd (show (x, y) ∈ meetings u v from ⟨hx, hy, e⟩) (by simp [hemp])⟩
  have hcard := hpair.neg_one_pow_card
  rw [hemp, ncard_empty, pow_zero, show endsTurn (u 0) (u 1) (v 0) (v 1) =
    ∑ k, Complex.log (z (k + 1) / z k) by simp [endsTurn, z, Fin.sum_univ_four],
    exp_half_turn (.inr hz)] at hcard
  norm_num at hcard

end Canon.ChordParity

end
