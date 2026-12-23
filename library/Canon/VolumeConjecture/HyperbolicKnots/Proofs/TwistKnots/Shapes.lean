import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Landscape

/-!
# The shapes of the twist knots

The complement of the twist knot with `q` full twists is an octahedron of four tetrahedra with the
shapes `s`, `-1/s`, `-1/s`, `s`, where `s ^ (-4 q) = -s (s - 1) / (s + 1)`.  With
`s = i exp (π i u)` this equation says that the derivative of the potential at `u` is an integral
multiple of `2 π i`.  Its root `s = i` belongs to the Whitehead link.  Among the other roots in the
upper half-plane the saddle has the largest sum of Bloch–Wigner values.

## Main results

* `KashaevVolumeConjecture.TwistKnots.IsSaddle.exists_shape`: the root of the saddle.
* `KashaevVolumeConjecture.TwistKnots.IsSaddle.blochWigner_shape_le`: it has the largest value.
-/

noncomputable section

open Complex Set
open WRT.FigureEightAsymptotics (lobDeriv)
open scoped Real ComplexConjugate

namespace KashaevVolumeConjecture.TwistKnots

variable {B : ℝ} {u v : ℂ}

/-- The sum of the Bloch–Wigner values of the shapes `i w` and `i / w`, `w = exp (π i u)`. -/
def shapeValue (u : ℂ) : ℝ :=
  blochWigner (I * cexp (π * I * u)) + blochWigner (I * cexp (-(π * I * u)))

/-- The two shapes are exchanged by `u ↦ -u`. -/
theorem shapeValue_neg (u : ℂ) : shapeValue (-u) = shapeValue u := by
  rw [shapeValue, shapeValue, mul_neg, neg_neg, add_comm]

/-- Complex conjugation of the strip. -/
theorem conj_mem_strip (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    (conj u).re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by simpa using hu

/-- The first derivatives at the conjugate point. -/
theorem lobDeriv_angle_conj (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    lobDeriv (π / 4 + π * conj u / 2) = conj (lobDeriv (π / 4 + π * u / 2)) ∧
      lobDeriv (π / 4 - π * conj u / 2) = conj (lobDeriv (π / 4 - π * u / 2)) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hu
  have e1 : (π : ℂ) / 4 + π * conj u / 2 = conj ((π : ℂ) / 4 + π * u / 2) := by
    simp [map_ofNat]
  have e2 : (π : ℂ) / 4 - π * conj u / 2 = conj ((π : ℂ) / 4 - π * u / 2) := by
    simp [map_ofNat]
  rw [e1, e2]
  exact ⟨WRT.FigureEightAsymptotics.lobDeriv_conj h1.1 (by linarith [h1.2]),
    WRT.FigureEightAsymptotics.lobDeriv_conj h2.1 (by linarith [h2.2])⟩

/-- The derivative at the conjugate point. -/
theorem potentialDeriv_conj (B : ℝ) (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    potentialDeriv (-B) (conj u) = conj (potentialDeriv B u) - 4 * π * I := by
  obtain ⟨h1, h2⟩ := lobDeriv_angle_conj hu
  rw [potentialDeriv, potentialDeriv, h1, h2]
  simp only [map_add, map_sub, map_mul, map_div₀, conj_ofReal, map_ofNat, conj_I, ofReal_neg]
  ring

/-- The value is invariant under conjugation. -/
theorem shapeValue_conj (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    shapeValue (conj u) = shapeValue u := by
  obtain ⟨h1, h2⟩ := lobDeriv_angle_conj hu
  obtain ⟨h3, h4⟩ := re_angle_mem hu
  rw [re_angle_add] at h3
  rw [re_angle_sub] at h4
  have hπ := Real.pi_pos
  rw [shapeValue, shapeValue, blochWigner_add_blochWigner 0 hu,
    blochWigner_add_blochWigner 0 (conj_mem_strip hu), re_potential hu,
    re_potential (conj_mem_strip hu), potentialDeriv, potentialDeriv, h1, h2, level, level,
    conj_re, conj_im, show π * -u.im / 2 = -(π * u.im / 2) by ring,
    WRT.FigureEightAsymptotics.height_neg ⟨h3.1.le, by linarith [h3.2]⟩,
    WRT.FigureEightAsymptotics.height_neg ⟨h4.1.le, by linarith [h4.2]⟩]
  simp
  ring

/-- The exponential of the derivative in terms of the shape. -/
theorem exp_potentialDeriv (n : ℤ) (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    cexp (potentialDeriv n u) = I * (I * cexp (π * I * u) + 1) / (I * cexp (π * I * u) - 1) *
      cexp (π * I * u) ^ n := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hu
  have hs1 := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h1.1 (by linarith [h1.2])
  have hs2 := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h2.1 (by linarith [h2.2])
  have hn1 : 2 * Complex.sin (π / 4 + π * u / 2) ≠ 0 := fun h => by simp [h] at hs1
  have hn2 : 2 * Complex.sin (π / 4 - π * u / 2) ≠ 0 := fun h => by simp [h] at hs2
  have hq : 2 * Complex.sin (π / 4 - π * u / 2) / (2 * Complex.sin (π / 4 + π * u / 2)) =
      I * (I * cexp (π * I * u) + 1) / (I * cexp (π * I * u) - 1) := by
    have e : I * cexp (π * I * u) =
        cexp ((π / 4 + π * u / 2) * I) * cexp ((π / 4 + π * u / 2) * I) := by
      rw [← exp_add, ← exp_pi_div_two_mul_I, ← exp_add, exp_pi_div_two_mul_I]
      ring_nf
    rw [show (π : ℂ) / 4 - π * u / 2 = π / 2 - (π / 4 + π * u / 2) by ring,
      Complex.sin_pi_div_two_sub, e]
    have h := exp_ne_zero ((π / 4 + π * u / 2) * I)
    rw [Complex.sin, Complex.cos, neg_mul, exp_neg] at *
    generalize cexp ((π / 4 + π * u / 2) * I) = E at *
    have h4 : E * E - 1 ≠ 0 := fun h5 => hn1 (by
      field_simp
      linear_combination (-I) * h5)
    field_simp
    rw [I_sq, ← neg_sub (E ^ 2) 1, div_neg]
    ring
  rw [potentialDeriv, WRT.FigureEightAsymptotics.lobDeriv_eq h1.1 (by linarith [h1.2]),
    WRT.FigureEightAsymptotics.lobDeriv_eq h2.1 (by linarith [h2.2]), ← exp_int_mul, ← hq,
    ← exp_log hn1, ← exp_log hn2, ← exp_sub, ← exp_add, exp_log hn1, exp_log hn2,
    exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

/-- On a vertical line the level with the linear term of another mode is least at a critical
point. -/
theorem level_add_le (hv : v.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {c : ℝ}
    (he : (potentialDeriv B v).im = c) (y : ℝ) :
    level B v.re v.im + c * v.im ≤ level B v.re y + c * y := by
  have hd : HasDerivAt (fun y => level B v.re y) (-c) v.im := by
    have hl : HasDerivAt (fun z : ℂ => potential B (v.re + z * I)) (potentialDeriv B v * I)
        ((v.im : ℝ) : ℂ) := by
      have hu := hasDerivAt_potential (B := B) hv
      rw [← re_add_im v] at hu
      have hc := hu.comp (h := fun z : ℂ => (v.re : ℂ) + z * I) ((v.im : ℝ) : ℂ)
        (by simpa using ((hasDerivAt_id ((v.im : ℝ) : ℂ)).mul_const I).const_add (v.re : ℂ))
      rwa [re_add_im] at hc
    refine (hl.real_of_complex.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv
      (by rw [mul_I_re, he])
    have := re_potential (B := B) (u := v.re + y * I) (by simpa using hv)
    simpa using this.symm
  have hc := convexOn_level B (Ioo_subset_Icc_self hv)
  rcases lt_trichotomy y v.im with hlt | rfl | hgt
  · have := hc.slope_le_of_hasDerivAt (mem_univ y) (mem_univ v.im) hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at this
    linarith
  · exact le_rfl
  · have := hc.le_slope_of_hasDerivAt (mem_univ v.im) (mem_univ y) hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at this
    linarith

/-- A point of the strip at which the derivative of the potential is a multiple of `2 π i` has a
value at most that of the saddle. -/
theorem IsSaddle.shapeValue_le (h : IsSaddle B u) (hv : v.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (he : cexp (potentialDeriv B v) = 1) (h0 : v ≠ 0) :
    shapeValue v ≤ π * (potential B u).re := by
  have hπ := Real.pi_pos
  have key : ∀ (n : ℕ) (v : ℂ), v.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      potentialDeriv B v = n * (2 * π * I) → shapeValue v ≤ π * (potential B u).re := by
    intro n v hv hn
    have hi : (potentialDeriv B v).im = 2 * π * n := by rw [hn]; simp; ring
    have h1 := level_add_le hv hi u.im
    have h2 : level B v.re u.im ≤ (potential B u).re := by
      rcases eq_or_ne v.re u.re with e | e
      · rw [e, re_potential h.re_mem_strip]
      · exact (h.level_lt (Ioo_subset_Icc_self hv) e).le
    have h3 : 2 * π * n * u.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h.im_neg.le
    rw [shapeValue, blochWigner_add_blochWigner B hv, hi, re_potential hv]
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) hπ.le]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 he
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key m v hv (by exact_mod_cast hn)
  have e1 : (π : ℂ) / 4 + π * -v / 2 = π / 4 - π * v / 2 := by ring
  have e2 : (π : ℂ) / 4 - π * -v / 2 = π / 4 + π * v / 2 := by ring
  rcases m with _ | _ | m
  · exact key 0 v hv (by simpa using hn)
  · refine absurd ?_ h0
    by_contra hne
    obtain ⟨ha, hb⟩ := re_angle_mem hv
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have hlt := WRT.FigureEightAsymptotics.re_lobDeriv_sub_mul_conj_neg hb ha fun e => hne (by
      have e : (π : ℂ) * v = 0 := by linear_combination -e
      exact (mul_eq_zero.1 e).resolve_left hπc)
    rw [show (π : ℂ) / 4 + π * v / 2 - (π / 4 - π * v / 2) = π * v by ring,
      show lobDeriv (π / 4 + π * v / 2) - lobDeriv (π / 4 - π * v / 2) = -2 * I * π * B * v by
        rw [potentialDeriv] at hn
        push_cast at hn
        linear_combination 2 * hn,
      show -2 * I * π * B * v * conj (π * v) = (-2 * π ^ 2 * B * normSq v : ℝ) * I by
        rw [map_mul, conj_ofReal]
        push_cast
        rw [← mul_conj]
        ring, re_ofReal_mul, I_re, mul_zero] at hlt
    exact lt_irrefl _ hlt
  · rw [← shapeValue_neg]
    refine key m (-v) (by simpa using ⟨by linarith [hv.2], by linarith [hv.1]⟩) ?_
    rw [potentialDeriv] at hn ⊢
    rw [e1, e2]
    push_cast at hn
    linear_combination -hn

/-- The coordinate of a shape in the upper half-plane. -/
theorem exists_coordinate {s : ℂ} (hs : 0 < s.im) :
    ∃ v : ℂ, v.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ I * cexp (π * I * v) = s := by
  have hπ := Real.pi_pos
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  refine ⟨-I * log s / π - 1 / 2, ?_, ?_⟩
  · have : (-I * log s / π - 1 / 2).re = arg s / π - 1 / 2 := by
      rw [sub_re, div_ofReal_re]
      simp [log_im]
    rw [this]
    have h1 := arg_lt_pi_iff.2 (.inr hs.ne')
    have h2 : 0 < arg s := (arg_nonneg_iff.2 hs.le).lt_of_ne fun h =>
      hs.ne' (arg_eq_zero_iff.1 h.symm).2
    have h3 : 0 < arg s / π := div_pos h2 hπ
    have h4 : arg s / π < 1 := (div_lt_one hπ).2 h1
    constructor <;> linarith
  · rw [show π * I * (-I * log s / π - 1 / 2) = log s - π / 2 * I by
      field_simp; linear_combination (-2 * log s) * I_sq, exp_sub, exp_log h0, exp_pi_div_two_mul_I]
    field_simp

/-- The shape of a point of the strip lies in the upper half-plane. -/
theorem im_shape_pos (hv : v.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : 0 < (I * cexp (π * I * v)).im := by
  have hπ := Real.pi_pos
  rw [I_mul_im, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  simp only [mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im]
  constructor <;> nlinarith [hv.1, hv.2]

/-- The equation of the shape in the coordinate. -/
theorem exp_potentialDeriv_eq_one_iff (q : ℤ) (hv : v.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {s : ℂ}
    (hs : I * cexp (π * I * v) = s) :
    cexp (potentialDeriv (-(4 * q + 1) : ℤ) v) = 1 ↔ s ^ (-4 * q) = -s * (s - 1) / (s + 1) := by
  have him := hs ▸ im_shape_pos hv
  have h0 : s ≠ 0 := fun h => by simp [h] at him
  have h1 : s - 1 ≠ 0 := fun h => by simp [sub_eq_zero.1 h] at him
  have h2 : s + 1 ≠ 0 := fun h => by simp [eq_neg_of_add_eq_zero_left h] at him
  have hw : cexp (π * I * v) = -I * s := by rw [← hs]; linear_combination cexp (π * I * v) * I_sq
  have h4 : (-I) ^ (4 * q) = 1 := by
    rw [zpow_mul, show (-I : ℂ) ^ (4 : ℤ) = (-I) ^ 4 from zpow_natCast _ 4,
      Even.neg_pow (by decide), I_pow_four, one_zpow]
  have h5 : s ^ (4 * q) ≠ 0 := zpow_ne_zero _ h0
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  rw [exp_potentialDeriv _ hv, hs, hw, zpow_neg, mul_zpow, zpow_add₀ hI, h4, one_mul, zpow_one,
    zpow_add₀ h0, zpow_one, neg_mul 4 q, zpow_neg]
  generalize s ^ (4 * q) = r at *
  field_simp
  exact neg_eq_iff_eq_neg

/-- **The shape of the saddle**: a root of the equation of the twist knot with `q` full twists. -/
theorem IsSaddle.exists_shape {q : ℤ} (h : IsSaddle |4 * (q : ℝ) + 1| u) :
    ∃ s : ℂ, 0 < s.im ∧ s ≠ I ∧ s ^ (-4 * q) = -s * (s - 1) / (s + 1) ∧
      blochWigner s + blochWigner (-s⁻¹) = π * (potential |4 * (q : ℝ) + 1| u).re := by
  obtain ⟨v, hv, he, h0, hval⟩ : ∃ v : ℂ, v.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      cexp (potentialDeriv (-(4 * q + 1) : ℤ) v) = 1 ∧ v ≠ 0 ∧
      shapeValue v = π * (potential |4 * (q : ℝ) + 1| u).re := by
    have hu0 : u ≠ 0 := fun e => by simpa [e] using h.im_neg
    rcases le_total 0 (4 * (q : ℝ) + 1) with hq | hq
    · refine ⟨conj u, conj_mem_strip h.re_mem_strip, ?_, by simpa using hu0, ?_⟩
      · have := potentialDeriv_conj (4 * (q : ℝ) + 1) h.re_mem_strip
        rw [abs_of_nonneg hq] at h
        rw [h.deriv_eq] at this
        push_cast
        rw [this, exp_eq_one_iff]
        exact ⟨-2, by push_cast; simp; ring⟩
      · rw [shapeValue_conj h.re_mem_strip, h.re_potential_eq_blochWigner, shapeValue]
    · refine ⟨u, h.re_mem_strip, ?_, hu0, ?_⟩
      · rw [abs_of_nonpos hq] at h
        push_cast
        rw [h.deriv_eq, exp_zero]
      · rw [h.re_potential_eq_blochWigner, shapeValue]
  refine ⟨_, im_shape_pos hv, ?_, (exp_potentialDeriv_eq_one_iff q hv rfl).1 he, ?_⟩
  · intro e
    have h1 : cexp (π * I * v) = 1 := mul_left_cancel₀ I_ne_zero (by rw [e, mul_one])
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1
    have h2 : v = (2 * n : ℝ) := by
      refine mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) ?_
      rw [hn]
      push_cast
      ring
    rw [h2, ofReal_re] at hv
    have h3 : n = 0 := by
      have h4 : (-1 : ℝ) < n := by linarith [hv.1]
      have h5 : (n : ℝ) < 1 := by linarith [hv.2]
      have h4 : -1 < n := by exact_mod_cast h4
      have h5 : n < 1 := by exact_mod_cast h5
      omega
    exact h0 (by rw [h2, h3]; simp)
  · rw [← hval, shapeValue, exp_neg, mul_inv, inv_I]
    ring_nf

/-- **The shape of the saddle has the largest value** among the roots of the equation in the upper
half-plane other than `i`. -/
theorem IsSaddle.blochWigner_shape_le {q : ℤ} (h : IsSaddle |4 * (q : ℝ) + 1| u) {s : ℂ}
    (hs : 0 < s.im) (hI : s ≠ I) (he : s ^ (-4 * q) = -s * (s - 1) / (s + 1)) :
    blochWigner s + blochWigner (-s⁻¹) ≤ π * (potential |4 * (q : ℝ) + 1| u).re := by
  obtain ⟨v, hv, hvs⟩ := exists_coordinate hs
  have h0 : v ≠ 0 := fun e => hI (by simp [← hvs, e])
  have h1 := (exp_potentialDeriv_eq_one_iff q hv hvs).2 he
  have h2 : blochWigner s + blochWigner (-s⁻¹) = shapeValue v := by
    rw [← hvs, shapeValue, exp_neg, mul_inv, inv_I]
    ring_nf
  rw [h2]
  rcases le_total 0 (4 * (q : ℝ) + 1) with hq | hq
  · rw [← shapeValue_conj hv]
    refine h.shapeValue_le (conj_mem_strip hv) ?_ (by simpa using h0)
    have := potentialDeriv_conj (-(4 * (q : ℝ) + 1)) hv
    rw [neg_neg] at this
    rw [abs_of_nonneg hq, this, exp_sub, exp_conj]
    push_cast at h1
    rw [h1, map_one, show 4 * (π : ℂ) * I = ((2 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, div_one]
  · refine h.shapeValue_le hv ?_ h0
    rw [abs_of_nonpos hq, ← h1]
    push_cast
    rfl

end KashaevVolumeConjecture.TwistKnots

end
