import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Curvature
import Mathlib.Analysis.Convex.Deriv

/-!
# Affine bounds of Lobachevsky's function on intervals of the grid

The second derivative of `t ↦ c Λ (π t / 256) / π` is `- c / 256²` times a curvature at height
`0`.  So on an interval of steps it lies below its chord raised by the curvature bound, and on
the half where it is concave also below a secant of the next step outside, prolonged.

## Main definitions

* `VolumeConjecture.Expansion.GridTable.lobLine`: an affine bound.

## Main results

* `VolumeConjecture.Expansion.GridTable.lobLine_spec`
-/

open Set
open scoped Real
open Canon.FiveTwo (curvature)

namespace VolumeConjecture.Expansion.GridTable

/-- An upper bound of `c Λ (π i / 256) / π`. -/
def lobUpper (c : ℤ) (i : ℕ) : ℤ := max (c * (lobValue i).1) (c * (lobValue i).2)

/-- A lower bound of `c Λ (π i / 256) / π`. -/
def lobLower (c : ℤ) (i : ℕ) : ℤ := min (c * (lobValue i).1) (c * (lobValue i).2)

/-- The chord on `[p, q]`, raised by the bound of the second derivative. -/
def chordLine (c : ℤ) (p q : ℕ) : Option (ℤ × ℤ) :=
  (curvatureBound c p q (0, 0)).map fun B =>
    let m := (lobUpper c q - lobUpper c p) / ((q : ℤ) - p)
    (max (lobUpper c p - m * p) (lobUpper c q - m * q) -
      -(max 0 B * ((q : ℤ) - p) ^ 2) / 524288, m)

/-- On a concave half, the line through the values at the end and at the next point outside. -/
def secantLine (c : ℤ) (p q : ℕ) : Option (ℤ × ℤ) :=
  if q < 128 ∧ 0 ≤ c then
    let m := lobLower c (q + 1) - lobUpper c q
    some (lobUpper c q - m * q, m)
  else if 128 < p ∧ c ≤ 0 then
    let m := lobUpper c p - lobLower c (p - 1)
    some (lobUpper c p - m * p, m)
  else none

/-- An affine function `a ↦ g + m a` bounding `c Λ (π a / 256) / π` above on `[p, q]`: of the two
lines found the one that is lower in the middle. -/
def lobLine (c : ℤ) (p q : ℕ) : Option (ℤ × ℤ) :=
  match chordLine c p q, secantLine c p q with
  | some A, some B =>
    if 2 * A.1 + A.2 * (p + q) ≤ 2 * B.1 + B.2 * (p + q) then some A else some B
  | some A, none => some A
  | none, L => L

/-- A scaled value of Lobachevsky's function. -/
noncomputable def lobFun (c : ℤ) (t : ℝ) : ℝ :=
  c * (Canon.lobachevsky (π * t / 256) / π) * (unit : ℕ)

theorem lobFun_mem {c : ℤ} {i : ℕ} (hi : i ≤ 256) :
    (lobLower c i : ℝ) ≤ lobFun c i ∧ lobFun c i ≤ lobUpper c i := by
  obtain ⟨h1, h2⟩ := lobValue_mem hi
  simp only [lobUpper, lobLower, lobFun, Int.cast_max, Int.cast_min, Int.cast_mul, mul_assoc]
  rcases le_total 0 c with hc | hc
  · have hc' : (0 : ℝ) ≤ c := Int.cast_nonneg hc
    exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc'),
      (mul_le_mul_of_nonneg_left h2 hc').trans (le_max_right _ _)⟩
  · have hc' : (c : ℝ) ≤ 0 := Int.cast_nonpos.2 hc
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc'),
      (mul_le_mul_of_nonpos_left h1 hc').trans (le_max_left _ _)⟩

theorem continuous_lobFun (c : ℤ) : Continuous (lobFun c) := by
  unfold lobFun
  exact ((continuous_const.mul ((Canon.continuous_lobachevsky.comp
    ((continuous_const.mul continuous_id).div_const _)).div_const _)).mul continuous_const)

/-- The curvature at height `0` is the cotangent term. -/
theorem curvature_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    curvature x 0 = π * Real.cos (π * x) / Real.sin (π * x) := by
  have hs : Real.sin (π * x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  rw [curvature, mul_zero, Real.cosh_zero, show 2 * π * x = 2 * (π * x) by ring,
    Real.sin_two_mul, Real.cos_two_mul',
    show 1 - (Real.cos (π * x) ^ 2 - Real.sin (π * x) ^ 2) = 2 * Real.sin (π * x) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (π * x)]]
  field_simp

/-- The derivative of the scaled function. -/
noncomputable def lobDeriv (c : ℤ) (t : ℝ) : ℝ :=
  -(c : ℝ) * Real.log (2 * Real.sin (π * t / 256)) / 256 * (unit : ℕ)

theorem hasDerivAt_lobFun (c : ℤ) {t : ℝ} (h0 : 0 < t) (h1 : t < 256) :
    HasDerivAt (lobFun c) (lobDeriv c t) t ∧
      HasDerivAt (lobDeriv c) (-(c : ℝ) * curvature (t / 256) 0 * (unit : ℕ) / 65536) t := by
  have hs : 0 < Real.sin (π * t / 256) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hl : HasDerivAt (fun s : ℝ => π * s / 256) (π / 256) t := by
    simpa using ((hasDerivAt_id t).const_mul π).div_const 256
  constructor
  · have h := (((Canon.hasDerivAt_lobachevsky_of_sin_ne_zero hs.ne').comp t hl).div_const π
      |>.const_mul (c : ℝ)).mul_const ((unit : ℕ) : ℝ)
    refine h.congr_deriv ?_
    rw [lobDeriv, abs_of_pos (by positivity)]
    field_simp
  · have h := ((((hl.sin.const_mul 2).log (by positivity)).const_mul (-(c : ℝ))).div_const
      256).mul_const ((unit : ℕ) : ℝ)
    refine h.congr_deriv ?_
    rw [curvature_zero (by positivity) (by linarith), show π * (t / 256) = π * t / 256 by ring]
    field_simp
    ring

/-- Below the chord raised by the bound of the second derivative. -/
theorem lobFun_le_chord {c : ℤ} {p q a L : ℝ} (hp : 0 ≤ p) (hq : q ≤ 256) (hpq : p < q)
    (hL : ∀ t ∈ Ioo p q, -L ≤ -(c : ℝ) * curvature (t / 256) 0 * (unit : ℕ) / 65536)
    (ha : a ∈ Icc p q) :
    lobFun c a ≤ ((q - a) * lobFun c p + (a - p) * lobFun c q) / (q - p) +
      L / 2 * ((a - p) * (q - a)) := by
  have hsq : ∀ t, HasDerivAt (fun t : ℝ => L / 2 * t ^ 2) (L * t) t := fun t => by
    refine ((hasDerivAt_pow 2 t).const_mul (L / 2)).congr_deriv ?_
    norm_num
    ring
  have hconv : ConvexOn ℝ (Icc p q) fun t => lobFun c t + L / 2 * t ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc p q)
      ((continuous_lobFun c).add (by fun_prop)).continuousOn
      (f' := fun t => lobDeriv c t + L * t)
      (f'' := fun t => -(c : ℝ) * curvature (t / 256) 0 * (unit : ℕ) / 65536 + L)
      (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Icc] at ht
    · exact (((hasDerivAt_lobFun c (hp.trans_lt ht.1) (ht.2.trans_le hq)).1).add
        (hsq t)).hasDerivWithinAt
    · refine ((((hasDerivAt_lobFun c (hp.trans_lt ht.1) (ht.2.trans_le hq)).2).add
        (((hasDerivAt_id t).const_mul L))).congr_deriv ?_).hasDerivWithinAt
      simp
    · linarith [hL t ht]
  have hne : q - p ≠ 0 := (sub_pos.2 hpq).ne'
  have h := hconv.2 (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le)
    (show 0 ≤ (q - a) / (q - p) from div_nonneg (by linarith [ha.2]) (by linarith))
    (show 0 ≤ (a - p) / (q - p) from div_nonneg (by linarith [ha.1]) (by linarith))
    (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show (q - a) / (q - p) * p + (a - p) / (q - p) * q = a by field_simp; ring] at h
  refine le_trans (le_sub_iff_add_le.2 h) (le_of_eq ?_)
  field_simp
  ring

theorem encloses_zero : Encloses (0, 0) (heightTerm 0) := by
  simp [Encloses, heightTerm]

theorem chordLine_spec {c : ℤ} {p q : ℕ} {gm : ℤ × ℤ} (h : chordLine c p q = some gm)
    (hq : q ≤ 256) {a : ℝ} (hpa : (p : ℝ) ≤ a) (haq : a ≤ q) :
    lobFun c a ≤ gm.1 + gm.2 * a := by
  have hpq : p ≤ q := by exact_mod_cast hpa.trans haq
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h
  dsimp only
  set m := (lobUpper c q - lobUpper c p) / ((q : ℤ) - p)
  set g := max (lobUpper c p - m * p) (lobUpper c q - m * q)
  have hfl : ((-(max 0 B * ((q : ℤ) - p) ^ 2) / 524288 : ℤ) : ℝ) * 524288 ≤
      -((max 0 B : ℤ) * ((q : ℝ) - p) ^ 2) := by
    have := Int.ediv_mul_le (-(max 0 B * ((q : ℤ) - p) ^ 2)) (show (524288 : ℤ) ≠ 0 by norm_num)
    exact_mod_cast this
  have hB0 : (0 : ℝ) ≤ (max 0 B : ℤ) := Int.cast_nonneg (le_max_left _ _)
  have hgp : ((lobUpper c p : ℤ) : ℝ) ≤ (g : ℝ) + m * p := by
    have : lobUpper c p ≤ g + m * p := by simp only [g]; omega
    exact_mod_cast this
  have hgq : ((lobUpper c q : ℤ) : ℝ) ≤ (g : ℝ) + m * q := by
    have : lobUpper c q ≤ g + m * q := by simp only [g]; omega
    exact_mod_cast this
  push_cast
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · obtain rfl := le_antisymm haq hpa
    have := (lobFun_mem (c := c) hq).2
    nlinarith [sq_nonneg (((p : ℝ)) - p)]
  · have hlt' : (p : ℝ) < q := by exact_mod_cast hlt
    refine (lobFun_le_chord (Nat.cast_nonneg p) (by exact_mod_cast hq) hlt'
      (L := ((max 0 B : ℤ) : ℝ) / 65536) (fun t ht => ?_) ⟨hpa, haq⟩).trans ?_
    · have := mul_curvature_le hB hq encloses_zero le_rfl (x := t / 256)
        (div_pos ((Nat.cast_nonneg p).trans_lt ht.1) (by norm_num))
        (by have : (q : ℝ) ≤ 256 := by exact_mod_cast hq
            linarith [ht.2])
        (by linarith [ht.1]) (by linarith [ht.2])
      have hBm : (B : ℝ) ≤ (max 0 B : ℤ) := Int.cast_le.2 (le_max_right _ _)
      linarith
    · have hd : (0 : ℝ) < q - p := sub_pos.2 hlt'
      have hchord : (((q : ℝ) - a) * lobFun c p + (a - p) * lobFun c q) / (q - p) ≤
          (g : ℝ) + m * a := by
        rw [div_le_iff₀ hd]
        have h1 := mul_le_mul_of_nonneg_left ((lobFun_mem (c := c) (hpq.trans hq)).2.trans hgp)
          (sub_nonneg.2 haq)
        have h2 := mul_le_mul_of_nonneg_left ((lobFun_mem (c := c) hq).2.trans hgq)
          (sub_nonneg.2 hpa)
        nlinarith
      have hquad : (a - p) * (q - a) ≤ ((q : ℝ) - p) ^ 2 / 4 := by
        nlinarith [sq_nonneg (2 * a - p - q)]
      nlinarith [mul_le_mul_of_nonneg_left hquad
        (div_nonneg hB0 (by norm_num : (0 : ℝ) ≤ 131072))]

theorem secantLine_spec {c : ℤ} {p q : ℕ} {gm : ℤ × ℤ} (h : secantLine c p q = some gm)
    (hq : q ≤ 256) {a : ℝ} (hpa : (p : ℝ) ≤ a) (haq : a ≤ q) :
    lobFun c a ≤ gm.1 + gm.2 * a := by
  have hpq : p ≤ q := by exact_mod_cast hpa.trans haq
  rw [secantLine] at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some_inj.1 h
    obtain ⟨hq1, hc⟩ := h1
    set w : ℝ := ((q + 1 : ℕ) : ℝ) with hw
    have hw' : w = (q : ℝ) + 1 := by rw [hw]; push_cast; ring
    have hq128 : w ≤ 128 := by rw [hw]; exact_mod_cast hq1
    have hs := lobFun_le_chord (c := -c) (p := a) (q := w) (a := q) (L := 0)
      ((Nat.cast_nonneg p).trans hpa) (by linarith) (by linarith)
      (fun t ht => ?_) ⟨haq, by linarith⟩
    · push_cast
      set m : ℝ := (lobLower c (q + 1) : ℝ) - lobUpper c q
      have hu := (lobFun_mem (c := c) (i := q) (by omega)).2
      have hl := (lobFun_mem (c := c) (i := q + 1) (by omega)).1
      simp only [zero_div, zero_mul, add_zero, lobFun, Int.cast_neg, neg_mul] at hs
      rw [le_div_iff₀ (by linarith)] at hs
      rw [← hw] at hl
      simp only [lobFun] at hu hl ⊢
      rw [show w - (q : ℝ) = 1 by linarith, one_mul] at hs
      have hd : (0 : ℝ) ≤ (q : ℝ) - a := sub_nonneg.2 haq
      have hu' := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ w - a by linarith)
      have hl' := mul_le_mul_of_nonneg_left hl hd
      rw [hw'] at hu' hl' hs
      nlinarith
    · have ht0 : 0 < t := ((Nat.cast_nonneg p).trans hpa).trans_lt ht.1
      have := curvature_nonneg_half (x := t / 256) (by linarith) (by linarith [ht.2]) 0
      have hc' : (0 : ℝ) ≤ c := Int.cast_nonneg hc
      push_cast
      rw [neg_zero, neg_neg]
      positivity
  · obtain rfl := Option.some_inj.1 h
    obtain ⟨hp1, hc⟩ := h2
    set u : ℝ := ((p - 1 : ℕ) : ℝ) with hu_def
    have hu' : u = (p : ℝ) - 1 := by rw [hu_def, Nat.cast_sub (by omega)]; simp
    have hp128 : (128 : ℝ) ≤ u := by rw [hu_def]; exact_mod_cast (show 128 ≤ p - 1 by omega)
    have ha256 : a ≤ 256 := haq.trans (by exact_mod_cast hq)
    have hs := lobFun_le_chord (c := -c) (p := u) (q := a) (a := p) (L := 0)
      (by linarith) ha256 (by linarith) (fun t ht => ?_) ⟨by linarith, hpa⟩
    · push_cast
      have hu := (lobFun_mem (c := c) (i := p) (by omega)).2
      have hl := (lobFun_mem (c := c) (i := p - 1) (by omega)).1
      simp only [zero_div, zero_mul, add_zero, lobFun, Int.cast_neg, neg_mul] at hs
      rw [le_div_iff₀ (by linarith)] at hs
      rw [← hu_def] at hl
      simp only [lobFun] at hu hl ⊢
      rw [show (p : ℝ) - u = 1 by linarith, one_mul] at hs
      have hd : (0 : ℝ) ≤ a - p := sub_nonneg.2 hpa
      have hu'' := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ a - u by linarith)
      have hl' := mul_le_mul_of_nonneg_left hl hd
      rw [hu'] at hu'' hl' hs
      nlinarith
    · have hlt : t / 256 < 1 := by linarith [ht.2]
      have hgt : 1 / 2 < t / 256 := by linarith [ht.1]
      have := curvature_nonneg_half (x := 1 - t / 256) (by linarith) (by linarith) 0
      rw [Canon.FiveTwo.curvature_one_sub] at this
      have hc' : (c : ℝ) ≤ 0 := Int.cast_nonpos.2 hc
      push_cast
      rw [neg_zero, neg_neg]
      exact div_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hc' (by linarith))
        (Nat.cast_nonneg _)) (by norm_num)

/-- The bound holds. -/
theorem lobLine_spec {c : ℤ} {p q : ℕ} {gm : ℤ × ℤ} (h : lobLine c p q = some gm) (hq : q ≤ 256)
    {a : ℝ} (hpa : (p : ℝ) ≤ a) (haq : a ≤ q) : lobFun c a ≤ gm.1 + gm.2 * a := by
  rw [lobLine] at h
  split at h
  · rename_i A B hA hB
    split_ifs at h <;> obtain rfl := Option.some_inj.1 h
    · exact chordLine_spec hA hq hpa haq
    · exact secantLine_spec hB hq hpa haq
  · rename_i A hA _
    obtain rfl := Option.some_inj.1 h
    exact chordLine_spec hA hq hpa haq
  · exact secantLine_spec h hq hpa haq

end VolumeConjecture.Expansion.GridTable
