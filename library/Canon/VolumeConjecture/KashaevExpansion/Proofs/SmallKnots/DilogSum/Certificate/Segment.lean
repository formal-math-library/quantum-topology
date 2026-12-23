import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound

/-!
# Bounds along imaginary segments from step bounds of the curvature form

On a segment `x + i s v`, `0 ≤ s ≤ 1`, the real part of the potential starts with the slope and
has the curvature form as second derivative.  Upper bounds of the form on the `M` equal pieces of
the segment bound the real part at the end and, when they are not negative, on the whole segment
by an affine function of `s`.

## Main results

* `VolumeConjecture.Expansion.DilogData.re_potential_segment_le`
* `VolumeConjecture.Expansion.DilogData.le_re_potential_end`
* `VolumeConjecture.Expansion.DilogData.realValue_le_of_critical`
-/

noncomputable section

open Finset Set
open Canon.FiveTwo (le_add_of_deriv2_le)

namespace VolumeConjecture.Expansion

variable {F F' F'' : ℝ → ℝ} {M : ℕ} {U : ℕ → ℝ}

/-- Twice `M²` times the excess over the tangent line after `k` pieces. -/
def stepExcess (U : ℕ → ℝ) (k : ℕ) : ℝ := ∑ m ∈ range k, U m * (2 * ((k : ℝ) - m) - 1)

theorem stepExcess_succ (U : ℕ → ℝ) (k : ℕ) :
    stepExcess U (k + 1) = stepExcess U k + 2 * ∑ m ∈ range k, U m + U k := by
  rw [stepExcess, stepExcess, sum_range_succ, mul_sum, ← sum_add_distrib]
  push_cast
  rw [sum_congr rfl fun m (_ : m ∈ range k) =>
    show U m * (2 * ((k : ℝ) + 1 - m) - 1) = U m * (2 * ((k : ℝ) - m) - 1) + 2 * U m by ring]
  ring

/-- The first derivative and the function inside a piece. -/
theorem le_of_deriv2_le_piece (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' s) s)
    (hd' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F' (F'' s) s) {k : ℕ} (hk : k < M) {B : ℝ}
    (hB : ∀ s ∈ Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M), F'' s ≤ B) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    F ((k + t) / M) ≤ F (k / M) + t * F' (k / M) / M + t ^ 2 * B / (2 * M ^ 2) ∧
      F' ((k + t) / M) ≤ F' (k / M) + t * B / M := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  set a : ℝ := (k : ℝ) / M with ha
  have e : ((k : ℝ) + t) / M = a + t / M := by rw [ha, add_div]
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (t / M) ∈ Icc a (((k : ℝ) + 1) / M) := fun u hu => by
    have h1 : u * (t / M) ≤ 1 * (1 / M) :=
      mul_le_mul hu.2 (div_le_div_of_nonneg_right ht.2 hM.le) (div_nonneg ht.1 hM.le) zero_le_one
    have h2 : 0 ≤ u * (t / M) := mul_nonneg hu.1 (div_nonneg ht.1 hM.le)
    rw [add_div, ← ha]
    constructor <;> linarith
  have hsub : Icc a (((k : ℝ) + 1) / M) ⊆ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_trans (by positivity) hs.1, hs.2.trans ((div_le_one hM).2 (by exact_mod_cast hk))⟩
  have hl : ∀ u : ℝ, HasDerivAt (fun u => a + u * (t / M)) (t / M) u := fun u => by
    simpa using ((hasDerivAt_id u).mul_const (t / M)).const_add a
  rw [e]
  constructor
  · have h := le_add_of_deriv2_le (f := fun u => F (a + u * (t / M)))
      (f' := fun u => F' (a + u * (t / M)) * (t / M))
      (f'' := fun u => F'' (a + u * (t / M)) * (t / M) * (t / M)) (K := B * (t / M) * (t / M))
      (fun u hu => (hd _ (hsub (hmem u hu))).comp u (hl u))
      (fun u hu => ((hd' _ (hsub (hmem u hu))).comp u (hl u)).mul_const _) fun u hu =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB _ (hmem u hu))
          (div_nonneg ht.1 hM.le)) (div_nonneg ht.1 hM.le)
    simp only [zero_mul, add_zero, one_mul] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  · rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a (a + t / M))
      (f := F') (fun s hs => (hd' s (hsub ?_)).continuousAt.continuousWithinAt)
      (fun s hs => (hd' s (hsub ?_)).differentiableAt.differentiableWithinAt) (C := B)
      (fun s hs => ?_) a (left_mem_Icc.2 (by linarith [div_pos ht0 hM])) (a + t / M)
      (right_mem_Icc.2 (by linarith [div_pos ht0 hM])) (by linarith [div_pos ht0 hM])
    · rw [add_sub_cancel_left] at h
      rw [show t * B / M = t / M * B by ring]
      linarith
    · refine ⟨hs.1, hs.2.trans ?_⟩
      simpa using (hmem 1 ⟨zero_le_one, le_rfl⟩).2
    · rw [interior_Icc] at hs
      refine ⟨hs.1.le, hs.2.le.trans ?_⟩
      simpa using (hmem 1 ⟨zero_le_one, le_rfl⟩).2
    · rw [interior_Icc] at hs
      have hs' : s ∈ Icc a (((k : ℝ) + 1) / M) :=
        ⟨hs.1.le, hs.2.le.trans (by simpa using (hmem 1 ⟨zero_le_one, le_rfl⟩).2)⟩
      rw [(hd' s (hsub hs')).deriv]
      exact hB s hs'

/-- The values at the ends of the pieces. -/
theorem le_stepExcess (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' s) s)
    (hd' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F' (F'' s) s)
    (hB : ∀ m < M, ∀ s ∈ Icc ((m : ℝ) / M) (((m : ℝ) + 1) / M), F'' s ≤ U m) :
    ∀ k ≤ M, F (k / M) ≤ F 0 + k / M * F' 0 + stepExcess U k / (2 * M ^ 2) ∧
      F' (k / M) ≤ F' 0 + (∑ m ∈ range k, U m) / M := by
  intro k hk
  induction k with
  | zero => simp [stepExcess]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hkM : k < M := by omega
    have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
    obtain ⟨p1, p2⟩ := le_of_deriv2_le_piece hd hd' hkM (hB k hkM) (right_mem_Icc.2 zero_le_one)
    rw [one_mul] at p2
    rw [one_pow, one_mul, one_mul] at p1
    rw [Nat.cast_succ]
    constructor
    · refine p1.trans ?_
      refine (add_le_add (add_le_add h1 (div_le_div_of_nonneg_right h2 hM.le)) le_rfl).trans
        (le_of_eq ?_)
      rw [stepExcess_succ]
      field_simp
      ring
    · rw [sum_range_succ, add_div (∑ m ∈ range k, U m)]
      linarith

/-- With step bounds that are not negative the function is below an affine one. -/
theorem le_affine_of_deriv2_le (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' s) s)
    (hd' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F' (F'' s) s)
    (hB : ∀ m < M, ∀ s ∈ Icc ((m : ℝ) / M) (((m : ℝ) + 1) / M), F'' s ≤ U m)
    (hU : ∀ m < M, 0 ≤ U m) {T : ℝ} (hT : ∀ k ≤ M, stepExcess U k ≤ 2 * M * k * T)
    (hM : 0 < M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : F s ≤ F 0 + s * (F' 0 + T) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨k, hk, t, ht, rfl⟩ : ∃ k < M, ∃ t ∈ Icc (0 : ℝ) 1, s = (k + t) / M := by
    rcases hs.2.eq_or_lt with rfl | h1
    · refine ⟨M - 1, by omega, 1, right_mem_Icc.2 zero_le_one, ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      field_simp
      ring
    · have h0 : 0 ≤ s * M := mul_nonneg hs.1 hM'.le
      refine ⟨⌊s * M⌋₊, (Nat.floor_lt h0).2 (by nlinarith), s * M - ⌊s * M⌋₊,
        ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (s * M)]⟩, ?_⟩
      field_simp
      ring
  obtain ⟨p, -⟩ := le_of_deriv2_le_piece hd hd' hk (hB k hk) ht
  obtain ⟨h1, h2⟩ := le_stepExcess hd hd' hB k hk.le
  have hq : t ^ 2 * U k ≤ t * U k :=
    mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (hU k hk)
  have e0 : (1 - t) * stepExcess U k ≤ (1 - t) * (2 * M * k * T) :=
    mul_le_mul_of_nonneg_left (hT k hk.le) (sub_nonneg.2 ht.2)
  have e1 : t * stepExcess U (k + 1) ≤ t * (2 * M * (k + 1) * T) := by
    have := mul_le_mul_of_nonneg_left (hT (k + 1) hk) ht.1
    push_cast at this
    exact this
  rw [stepExcess_succ] at e1
  have key : stepExcess U k / (2 * M ^ 2) + t * ((∑ m ∈ range k, U m) / M) / M +
      t ^ 2 * U k / (2 * M ^ 2) ≤ (k + t) / M * T := by
    rw [show stepExcess U k / (2 * (M : ℝ) ^ 2) + t * ((∑ m ∈ range k, U m) / M) / M +
        t ^ 2 * U k / (2 * M ^ 2) = (stepExcess U k + 2 * t * ∑ m ∈ range k, U m + t ^ 2 * U k) /
          (2 * M ^ 2) by field_simp,
      show ((k : ℝ) + t) / M * T = (2 * M * (k + t) * T) / (2 * M ^ 2) by field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have h2' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 ht.1) hM'.le
  have e : ((k : ℝ) + t) / M * F' 0 = k / M * F' 0 + t * F' 0 / M := by ring
  rw [show t * (F' 0 + (∑ m ∈ range k, U m) / M) / M =
    t * F' 0 / M + t * ((∑ m ∈ range k, U m) / M) / M by ring] at h2'
  rw [mul_add, e]
  linarith

namespace DilogData

variable {n : ℕ} (D : DilogData n) {x v : Fin n → ℝ}

/-- The derivatives along an imaginary segment. -/
theorem hasDerivAt_segment (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (D.potential (complexPoint x (s • v))).re)
        (D.lineDeriv (complexPoint x (s • v)) (complexPoint 0 v)).re s ∧
      HasDerivAt (fun s : ℝ => (D.lineDeriv (complexPoint x (s • v)) (complexPoint 0 v)).re)
        (D.form x (s • v) v) s := by
  have e : ∀ s : ℝ, complexPoint x 0 + (s : ℂ) • complexPoint 0 v = complexPoint x (s • v) :=
    fun s => by
      funext i
      simp [mul_assoc]
  have hd := D.hasDerivAt_re_line (z := complexPoint x 0) (q := complexPoint 0 v) (s := s)
    (by rw [e]; exact D.complexPoint_mem_domain hx _)
  simp only [e] at hd
  exact ⟨hd.1, hd.2.congr_deriv (D.re_lineDeriv2_imag hx _)⟩

/-- With step bounds of the form that are not negative, the real part along a segment is below an
affine function. -/
theorem re_potential_segment_le (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1)
    (hB : ∀ m < M, ∀ s ∈ Set.Icc ((m : ℝ) / M) (((m : ℝ) + 1) / M),
      D.form x (s • v) v ≤ U m)
    (hU : ∀ m < M, 0 ≤ U m) {T : ℝ} (hT : ∀ k ≤ M, stepExcess U k ≤ 2 * M * k * T)
    (hM : 0 < M) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (D.potential (complexPoint x (s • v))).re ≤
      (1 - s) * D.realValue x + s * (D.realValue x + D.slope x v + T) := by
  have h := le_affine_of_deriv2_le (fun s _ => (D.hasDerivAt_segment hx s).1)
    (fun s _ => (D.hasDerivAt_segment hx s).2) hB hU hT hM hs
  simp only [zero_smul, D.re_potential_real hx, D.re_lineDeriv_real hx] at h
  linarith

/-- Step bounds of the form bound the end of the segment below. -/
theorem le_re_potential_end (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) (hM : 0 < M)
    (hB : ∀ m < M, ∀ s ∈ Set.Icc ((m : ℝ) / M) (((m : ℝ) + 1) / M),
      -U m ≤ D.form x (s • v) v) :
    D.realValue x + D.slope x v - stepExcess U M / (2 * M ^ 2) ≤
      (D.potential (complexPoint x v)).re := by
  have h := (le_stepExcess (fun s _ => (D.hasDerivAt_segment hx s).1.neg)
    (fun s _ => (D.hasDerivAt_segment hx s).2.neg) (U := U) (M := M)
    (fun m hm s hs => by linarith [hB m hm s hs]) M le_rfl).1
  rw [div_self (Nat.cast_ne_zero.2 hM.ne')] at h
  simp only [Pi.neg_apply, one_smul, zero_smul, D.re_potential_real hx,
    D.re_lineDeriv_real hx] at h
  linarith

/-- Below a critical point the real value exceeds the saddle value by at most half a bound of the
form. -/
theorem realValue_le_of_critical (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) {κ : ℝ}
    (hcrit : ∀ q, D.lineDeriv (complexPoint x v) q = 0)
    (hκ : ∀ s ∈ Set.Icc (0 : ℝ) 1, D.form x (s • v) v ≤ κ) :
    D.realValue x ≤ (D.potential (complexPoint x v)).re + κ / 2 := by
  have hc : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 1 - s) (-1) s := fun s => by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have h := le_add_of_deriv2_le
    (f := fun s : ℝ => (D.potential (complexPoint x ((1 - s) • v))).re)
    (f' := fun s : ℝ =>
      (D.lineDeriv (complexPoint x ((1 - s) • v)) (complexPoint 0 v)).re * -1)
    (f'' := fun s : ℝ => D.form x ((1 - s) • v) v * -1 * -1) (K := κ)
    (fun s _ => (D.hasDerivAt_segment hx (1 - s)).1.comp s (hc s))
    (fun s _ => ((D.hasDerivAt_segment hx (1 - s)).2.comp s (hc s)).mul_const _) fun s hs => by
      simpa using hκ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simp only [sub_self, zero_smul, sub_zero, one_smul, hcrit, Complex.zero_re, zero_mul, add_zero,
    D.re_potential_real hx] at h
  exact h

end DilogData

end VolumeConjecture.Expansion

end
