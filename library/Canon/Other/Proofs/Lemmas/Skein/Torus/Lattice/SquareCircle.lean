import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.CycleCurve
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.StaircaseLine

/-!
# Rounding a square cycle to a circle in the plane

In coordinates along the two edge directions about the centre of its cell, the rounded curve of a
square runs through the four quadrants, and in each of them the difference of the absolute
coordinates is strictly decreasing. So does a circle with the same phase, and hence every linear
interpolation of the two is an embedded curve inside the cell that misses its centre.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.Skein.Torus.Lattice

open Mosaic (latticePoint)

/-- A unit vector along a frame, seen from the opposite corner. -/
def frameCircle (e f : ℤ × ℤ) (φ : ℝ) : ℝ × ℝ :=
  (-Real.cos φ) • latticePoint e + (-Real.sin φ) • latticePoint f

/-- The turn by `i` quarters of a point in the third quadrant, in coordinates. -/
def quadrant : Fin 4 → ℝ → ℝ → ℝ × ℝ :=
  ![fun a b => (-a, -b), fun a b => (b, -a), fun a b => (a, b), fun a b => (-b, a)]

/-- Turned points of the half-open third quadrant lie in different quadrants for different
turns. -/
lemma quadrant_injective {i j : Fin 4} {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ha' : 0 < a')
    (hb' : 0 ≤ b') (h : quadrant i a b = quadrant j a' b') : i = j ∧ a = a' ∧ b = b' := by
  fin_cases i <;> fin_cases j <;> simp [quadrant, Prod.ext_iff] at h ⊢ <;>
    first
    | exact h
    | (constructor <;> linarith [h.1, h.2])
    | linarith [h.1, h.2]

/-- A quarter turn of the phase turns the quadrant. -/
lemma quadrant_phase (i : Fin 4) (x : ℝ) :
    -Real.cos (x + ((i : ℕ) : ℝ) * (π / 2)) = (quadrant i (Real.cos x) (Real.sin x)).1 ∧
      -Real.sin (x + ((i : ℕ) : ℝ) * (π / 2)) = (quadrant i (Real.cos x) (Real.sin x)).2 := by
  fin_cases i
  · simp [quadrant]
  · simp [quadrant, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · simp only [Nat.cast_ofNat, mul_div_cancel₀ π (two_ne_zero (α := ℝ)), Real.cos_add_pi,
      Real.sin_add_pi]
    simp [quadrant]
  · simp only [Nat.cast_ofNat]
    rw [show x + (3 : ℝ) * (π / 2) = x + π + π / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
    simp [quadrant]

namespace IsFrame

variable {e f : ℤ × ℤ}

/-- The coordinates of the two vectors of a frame. -/
lemma realDot_self (h : IsFrame e f) :
    realDot e (latticePoint e) = 1 ∧ realDot e (latticePoint f) = 0 ∧
      realDot f (latticePoint e) = 0 ∧ realDot f (latticePoint f) = 1 := by
  obtain ⟨he, hf, h0⟩ := h
  rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    first
    | (simp at h0; done)
    | simp [realDot, latticePoint]

/-- The coordinates of a point along a frame keep the sum of squares. -/
lemma realDot_sq (h : IsFrame e f) (x : ℝ × ℝ) :
    realDot e x ^ 2 + realDot f x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  obtain ⟨he, hf, h0⟩ := h
  rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    first
    | (simp at h0; done)
    | (simp [realDot] <;> ring)

/-- A point is determined by its two coordinates along a frame. -/
lemma ext_realDot (h : IsFrame e f) {x y : ℝ × ℝ} (h1 : realDot e x = realDot e y)
    (h2 : realDot f x = realDot f y) : x = y := by
  have := h.realDot_sq (x - y)
  rw [realDot_sub, realDot_sub, h1, h2, sub_self, sub_self] at this
  simp only [Prod.fst_sub, Prod.snd_sub] at this
  ext <;> nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]

/-- The coordinates of the unit vector along a frame. -/
lemma realDot_frameCircle (h : IsFrame e f) (φ : ℝ) :
    realDot e (frameCircle e f φ) = -Real.cos φ ∧ realDot f (frameCircle e f φ) = -Real.sin φ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.realDot_self
  simp only [frameCircle, realDot_add, realDot_smul, h1, h2, h3, h4]
  constructor <;> ring

end IsFrame

namespace Cycle

variable {n : ℕ} (C : Cycle (sidePeriods n)) {r : ℝ → ℝ}

/-- The interpolation at stage `s` between the rounded curve, seen from `c`, and the circle of
radius `ρ` about `c` in the same phase. -/
def roundSquare (r : ℝ → ℝ) (e f : ℤ × ℤ) (ρ : ℝ) (c : ℝ × ℝ) (s t : ℝ) : ℝ × ℝ :=
  (1 - s) • (C.rounded r t - c) + s • ρ • frameCircle e f (π / 2 * (t + 1 / 2))

/-- The interpolation is smooth in both variables. -/
lemma contDiff_roundSquare (hr : IsRamp r) (e f : ℤ × ℤ) (ρ : ℝ) (c : ℝ × ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => C.roundSquare r e f ρ c p.1 p.2 := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => π / 2 * (p.2 + 1 / 2) :=
    contDiff_const.mul (contDiff_snd.add contDiff_const)
  exact ((contDiff_const.sub contDiff_fst).smul
      (((contDiff_cornerPath_curve hr _).comp contDiff_snd).sub contDiff_const)).add
    (contDiff_fst.smul (((((Real.contDiff_cos.comp hφ).neg).smul contDiff_const).add
      (((Real.contDiff_sin.comp hφ).neg).smul contDiff_const)).const_smul ρ))

/-- The interpolation repeats after the four steps of the square. -/
lemma roundSquare_add_four (hC : C.IsSquare) (r : ℝ → ℝ) (e f : ℤ × ℤ) (ρ : ℝ) (c : ℝ × ℝ)
    (s t : ℝ) : C.roundSquare r e f ρ c s (t + 4) = C.roundSquare r e f ρ c s t := by
  have h := C.rounded_add_length (r := r) t
  rw [hC.1, hC.2] at h
  simp only [Nat.cast_ofNat, latticePoint, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
    Prod.mk_zero_zero, add_zero] at h
  simp only [roundSquare, h, frameCircle,
    show π / 2 * (t + 4 + 1 / 2) = π / 2 * (t + 1 / 2) + 2 * π by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The absolute coordinate along the first edge in the phase `u` of a quadrant. -/
def squareFst (r : ℝ → ℝ) (ρ s u : ℝ) : ℝ :=
  (1 - s) * (1 / 2 - r u) + s * (ρ * Real.cos (π / 2 * (u + 1 / 2)))

/-- The absolute coordinate along the second edge in the phase `u` of a quadrant. -/
def squareSnd (r : ℝ → ℝ) (ρ s u : ℝ) : ℝ :=
  (1 - s) * (1 / 2 + u - r u) + s * (ρ * Real.sin (π / 2 * (u + 1 / 2)))

/-- Within a quadrant both coordinates are at most one half, the first positive and the second
nonnegative. -/
lemma squareFst_mem (hr : IsRamp r) {ρ s u : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2))
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    squareFst r ρ s u ∈ Ioc (0 : ℝ) (1 / 2) ∧ squareSnd r ρ s u ∈ Icc (0 : ℝ) (1 / 2) := by
  set φ := π / 2 * (u + 1 / 2) with hφ
  have h0 : 0 ≤ φ := mul_nonneg (by positivity) (by linarith [hu.1])
  have h1 : φ < π / 2 := by
    rw [hφ]; exact mul_lt_of_lt_one_right (by positivity) (by linarith [hu.2])
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hsn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hA := hr.lt_half hu.2
  have hA' := hr.nonneg u
  have hB : r u - u ≤ 1 / 2 := by
    rcases hu.1.eq_or_lt with e | e
    · have := hr.of_le u (by linarith); linarith
    · exact (hr.sub_lt_half e).le
  have hB' := hr.le_self u
  have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hc1 : ρ * Real.cos φ ≤ 1 / 2 := by nlinarith [Real.cos_le_one φ, hρ.1, hρ.2]
  have hs1 : ρ * Real.sin φ ≤ 1 / 2 := by nlinarith [Real.sin_le_one φ, hρ.1, hρ.2]
  simp only [squareFst, squareSnd, ← hφ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases hs.1.eq_or_lt with e | e
    · subst e; simp; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs' (by linarith))
        (mul_pos e (mul_pos hρ.1 hc))
  · nlinarith [hs.1, hs.2]
  · exact add_nonneg (mul_nonneg hs' (by linarith)) (mul_nonneg hs.1 (mul_nonneg hρ.1.le hsn))
  · nlinarith [hs.1, hs.2]

/-- Within a quadrant the difference of the coordinates decreases strictly. -/
lemma strictAntiOn_square (r : ℝ → ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (fun u => squareFst r ρ s u - squareSnd r ρ s u)
      (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  intro u hu u' hu' hlt
  have m : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), π / 2 * (x + 1 / 2) ∈ Icc (0 : ℝ) (π / 2) :=
    fun x hx => ⟨mul_nonneg (by positivity) (by linarith [hx.1]),
      mul_le_of_le_one_right (by positivity) (by linarith [hx.2])⟩
  have hφ : π / 2 * (u + 1 / 2) < π / 2 * (u' + 1 / 2) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hcos := Real.strictAntiOn_cos ⟨(m u hu).1, (m u hu).2.trans (by linarith [pi_pos])⟩
    ⟨(m u' hu').1, (m u' hu').2.trans (by linarith [pi_pos])⟩ hφ
  have hsin := Real.strictMonoOn_sin ⟨le_trans (by linarith [pi_pos]) (m u hu).1, (m u hu).2⟩
    ⟨le_trans (by linarith [pi_pos]) (m u' hu').1, (m u' hu').2⟩ hφ
  simp only [squareFst, squareSnd]
  rcases hs.1.eq_or_lt with e | e
  · subst e; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hlt.le),
      mul_lt_mul_of_pos_left (show ρ * Real.cos (π / 2 * (u' + 1 / 2)) -
        ρ * Real.sin (π / 2 * (u' + 1 / 2)) < ρ * Real.cos (π / 2 * (u + 1 / 2)) -
        ρ * Real.sin (π / 2 * (u + 1 / 2)) by nlinarith [hcos, hsin, hρ]) e]

/-- Near the vertex number `k` of a square the interpolation runs in the quadrant `k mod 4`. -/
lemma exists_quadrant (hr : IsRamp r) (hC : C.IsSquare) {e f : ℤ × ℤ} (hF : IsFrame e f)
    (h1 : C.point 1 = C.point 0 + e) (h2 : C.point 2 = C.point 0 + e + f)
    (h3 : C.point 3 = C.point 0 + f) (ρ s : ℝ) (k : ℤ) :
    ∃ i : Fin 4, ((i : ℕ) : ℤ) = k % 4 ∧ ∀ t : ℝ, |t - k| ≤ 3 / 4 →
      (realDot e (C.roundSquare r e f ρ
          (latticePoint (C.point 0) + (1 / 2 : ℝ) • latticePoint (e + f)) s t),
        realDot f (C.roundSquare r e f ρ
          (latticePoint (C.point 0) + (1 / 2 : ℝ) • latticePoint (e + f)) s t)) =
        quadrant i (squareFst r ρ s (t - k)) (squareSnd r ρ s (t - k)) := by
  obtain ⟨q, i, hi, hk⟩ : ∃ (q : ℤ) (i : Fin 4), ((i : ℕ) : ℤ) = k % 4 ∧
      k = (i : ℕ) + 4 * q :=
    ⟨k / 4, ⟨(k % 4).toNat, by omega⟩, by simp; omega, by simp; omega⟩
  refine ⟨i, hi, fun t ht => ?_⟩
  have hper : ∀ m : ℤ, C.point (m + 4 * q) = C.point m := fun m => by
    have := C.point_add_mul m q
    rw [hC.1, hC.2, smul_zero, add_zero] at this
    rw [← this]; push_cast; ring_nf
  have h4 : C.point 4 = C.point 0 := by
    have := C.periodic 0
    rw [hC.1, hC.2, add_zero] at this
    rw [← this]; norm_num
  have h5 : C.point (-1) = C.point 3 := by
    have := C.periodic (-1)
    rw [hC.1, hC.2, add_zero] at this
    rw [← this]; norm_num
  simp only [roundSquare, rounded, cornerPath_eq hr ht, cornerPiece, Function.comp_apply]
  set u := t - (k : ℝ) with hu
  have e1 : C.point k = C.point (i : ℕ) := by rw [hk, hper]
  have e2 : C.point (k - 1) = C.point ((i : ℕ) - 1) := by
    rw [hk, show ((i : ℕ) : ℤ) + 4 * q - 1 = (i : ℕ) - 1 + 4 * q by ring, hper]
  have e3 : C.point (k + 1) = C.point ((i : ℕ) + 1) := by
    rw [hk, show ((i : ℕ) : ℤ) + 4 * q + 1 = (i : ℕ) + 1 + 4 * q by ring, hper]
  have hphase : π / 2 * (t + 1 / 2) =
      π / 2 * (u + 1 / 2) + ((i : ℕ) : ℝ) * (π / 2) + q * (2 * π) := by
    rw [hu, hk]; push_cast; ring
  rw [e1, e2, e3, hphase]
  obtain ⟨d1, d2, d3, d4⟩ := hF.realDot_self
  simp only [realDot_add, realDot_smul, realDot_sub, (hF.realDot_frameCircle _).1,
    (hF.realDot_frameCircle _).2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    (quadrant_phase i _).1, (quadrant_phase i _).2]
  fin_cases i <;>
    simp [h1, h2, h3, h4, h5, Mosaic.latticePoint_add, realDot_add, d1, d2, d3, d4, quadrant,
      squareFst, squareSnd] <;>
    constructor <;> ring_nf <;> simp

/-- A square may be rounded to a circle of radius `ρ ≤ 1 / 2` about the centre of its cell, inside
the cell and off that centre. -/
theorem roundSquare_spec (hn : 1 < n) (hr : IsRamp r) (hC : C.IsSquare) {e f : ℤ × ℤ}
    (hF : IsFrame e f) (h1 : C.point 1 = C.point 0 + e) (h2 : C.point 2 = C.point 0 + e + f)
    (h3 : C.point 3 = C.point 0 + f) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {c : ℝ × ℝ}
    (hc : c = latticePoint (C.point 0) + (1 / 2 : ℝ) • latticePoint (e + f)) :
    (∀ t t' v, Cong (sidePeriods n) v 0 →
      C.roundSquare r e f ρ c s t = C.roundSquare r e f ρ c s t' + latticePoint v →
      ∃ q : ℤ, t = t' + q * 4) ∧
    (∀ t z, C.roundSquare r e f ρ c s t ≠ latticePoint z) ∧
    ∀ t, deriv (C.roundSquare r e f ρ c s) t ≠ 0 := by
  subst hc
  set Q := C.roundSquare r e f ρ
    (latticePoint (C.point 0) + (1 / 2 : ℝ) • latticePoint (e + f)) s
  have hmem : ∀ t : ℝ, t - round t ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := sub_round_mem
  have hpos : ∀ t, ∃ i : Fin 4, ((i : ℕ) : ℤ) = round t % 4 ∧
      (realDot e (Q t), realDot f (Q t)) = quadrant i (squareFst r ρ s (t - round t))
        (squareSnd r ρ s (t - round t)) := fun t =>
    (C.exists_quadrant hr hC hF h1 h2 h3 ρ s (round t)).imp fun i hi =>
      ⟨hi.1, hi.2 t ((abs_sub_round t).trans (by norm_num))⟩
  have hbox : ∀ t, |realDot e (Q t)| ≤ 1 / 2 ∧ |realDot f (Q t)| ≤ 1 / 2 ∧
      (realDot e (Q t) ≠ 0 ∨ realDot f (Q t) ≠ 0) := fun t => by
    obtain ⟨i, -, h⟩ := hpos t
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := squareFst_mem hr hρ hs (hmem t)
    rw [Prod.ext_iff] at h
    simp only at h
    rw [h.1, h.2]
    fin_cases i <;> simp [quadrant, abs_le, a1.ne'] <;> constructor <;> constructor <;> linarith
  have hz : ∀ (z : ℤ × ℤ) x y, |realDot e x| ≤ 1 / 2 → |realDot f x| ≤ 1 / 2 →
      |realDot e y| ≤ 1 / 2 → |realDot f y| ≤ 1 / 2 → x = y + latticePoint z →
      |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by
    intro z x y a b c d he
    have l1 : |realDot e (latticePoint z)| ≤ 1 := by
      rw [show latticePoint z = x - y by rw [he, add_sub_cancel_left], realDot_sub]
      exact (abs_sub _ _).trans (by linarith)
    have l2 : |realDot f (latticePoint z)| ≤ 1 := by
      rw [show latticePoint z = x - y by rw [he, add_sub_cancel_left], realDot_sub]
      exact (abs_sub _ _).trans (by linarith)
    rw [realDot_latticePoint] at l1 l2
    have i1 : |dot e z| ≤ 1 := by exact_mod_cast l1
    have i2 : |dot f z| ≤ 1 := by exact_mod_cast l2
    obtain ⟨he', hf', h0⟩ := hF
    rcases he' with rfl | rfl | rfl | rfl <;> rcases hf' with rfl | rfl | rfl | rfl <;>
      first
      | (simp at h0; done)
      | (simp [dot] at i1 i2; exact ⟨by simpa using i1, by simpa using i2⟩)
      | (simp [dot] at i1 i2; exact ⟨by simpa using i2, by simpa using i1⟩)
  refine ⟨fun t t' v hv he => ?_, fun t z he => ?_, fun t he => ?_⟩
  · obtain ⟨a, b, -⟩ := hbox t
    obtain ⟨c, d, -⟩ := hbox t'
    obtain ⟨v1, v2⟩ := hz v _ _ a b c d he
    obtain ⟨d1, d2⟩ := hv
    simp only [sidePeriods, Prod.fst_zero, Prod.snd_zero, sub_zero] at d1 d2
    have v0 : v = 0 := Prod.ext
      (show v.1 = 0 from Int.eq_zero_of_abs_lt_dvd d1 (by omega))
      (show v.2 = 0 from Int.eq_zero_of_abs_lt_dvd d2 (by omega))
    obtain ⟨i, hi, hq⟩ := hpos t
    obtain ⟨i', hi', hq'⟩ := hpos t'
    rw [v0] at he
    have he' : Q t = Q t' := by
      simpa [latticePoint, Prod.mk_zero_zero] using he
    rw [he'] at hq
    obtain ⟨⟨p1, -⟩, p2, -⟩ := squareFst_mem hr hρ hs (hmem t)
    obtain ⟨⟨p3, -⟩, p4, -⟩ := squareFst_mem hr hρ hs (hmem t')
    obtain ⟨rfl, ha, hb⟩ := quadrant_injective p1 p2 p3 p4 (hq.symm.trans hq')
    have hu : t - round t = t' - round t' :=
      (strictAntiOn_square r hρ.1 hs).injOn (Ico_subset_Icc_self (hmem t))
        (Ico_subset_Icc_self (hmem t')) (by rw [ha, hb])
    refine ⟨(round t - round t') / 4, ?_⟩
    have h : round t - round t' = (round t - round t') / 4 * 4 := by omega
    have h' : (round t : ℝ) - round t' = (((round t - round t') / 4 : ℤ) : ℝ) * 4 := by
      exact_mod_cast h
    linarith
  · obtain ⟨a, b, hne⟩ := hbox t
    rw [he, realDot_latticePoint] at a
    rw [he, realDot_latticePoint] at b
    have a' : |dot e z| < 1 := by
      have : |(dot e z : ℝ)| < 1 := a.trans_lt (by norm_num)
      exact_mod_cast this
    have b' : |dot f z| < 1 := by
      have : |(dot f z : ℝ)| < 1 := b.trans_lt (by norm_num)
      exact_mod_cast this
    rw [he, realDot_latticePoint, realDot_latticePoint] at hne
    rw [Int.abs_lt_one_iff] at a' b'
    simp [a', b'] at hne
  · set k := round t with hk
    obtain ⟨i, -, hi⟩ := C.exists_quadrant hr hC hF h1 h2 h3 ρ s k
    -- a linear coordinate that is the decreasing difference near `t`
    obtain ⟨α, β, hαβ⟩ : ∃ α β : ℝ, ∀ a b : ℝ,
        α * (quadrant i a b).1 + β * (quadrant i a b).2 = a - b := by
      fin_cases i
      · exact ⟨-1, 1, fun a b => by simp [quadrant]; ring⟩
      · exact ⟨-1, -1, fun a b => by simp [quadrant]; ring⟩
      · exact ⟨1, -1, fun a b => by simp [quadrant]; ring⟩
      · exact ⟨1, 1, fun a b => by simp [quadrant]; ring⟩
    let φ : ℝ × ℝ →L[ℝ] ℝ :=
      (α * e.1 + β * f.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (α * e.2 + β * f.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hd : DifferentiableAt ℝ Q t :=
      (((C.contDiff_roundSquare hr e f ρ _).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
    have h1 := (φ.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt)
    rw [he, map_zero] at h1
    have hev : (φ : ℝ × ℝ → ℝ) ∘ Q =ᶠ[𝓝 t]
        fun y => (1 - s) * -(y - k) + s * (ρ * (Real.cos (π / 2 * (y - k + 1 / 2)) -
          Real.sin (π / 2 * (y - k + 1 / 2)))) := by
      filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have := hi y (abs_sub_round_lt hy)
      rw [Prod.ext_iff] at this
      have e' := hαβ (squareFst r ρ s (y - k)) (squareSnd r ρ s (y - k))
      rw [← this.1, ← this.2] at e'
      simp only [squareFst, squareSnd] at e'
      simp [φ, realDot, Q] at e' ⊢
      linear_combination e'
    have hder : HasDerivAt (fun y => (1 - s) * -(y - k) +
        s * (ρ * (Real.cos (π / 2 * (y - k + 1 / 2)) - Real.sin (π / 2 * (y - k + 1 / 2)))))
        ((1 - s) * -1 + s * (ρ * (-Real.sin (π / 2 * (t - k + 1 / 2)) * (π / 2) -
          Real.cos (π / 2 * (t - k + 1 / 2)) * (π / 2)))) t := by
      have hl : HasDerivAt (fun y : ℝ => π / 2 * (y - k + 1 / 2)) (π / 2) t := by
        exact ((((hasDerivAt_id t).sub_const (k : ℝ)).add_const (1 / 2)).const_mul
          (π / 2)).congr_deriv (mul_one _)
      exact ((((hasDerivAt_id t).sub_const (k : ℝ)).neg).const_mul (1 - s)).add
        (((hl.cos.sub hl.sin).const_mul ρ).const_mul s)
    have h0 := (h1.congr_of_eventuallyEq hev.symm).unique hder
    obtain ⟨u1, u2⟩ := hmem t
    set θ := π / 2 * (t - k + 1 / 2) with hθ
    have t0 : 0 ≤ θ := mul_nonneg (by positivity) (by linarith)
    have t1 : θ ≤ π / 2 := mul_le_of_le_one_right (by positivity) (by linarith)
    have c0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], t1⟩
    have s0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith [pi_pos])
    have one : 1 ≤ Real.sin θ + Real.cos θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_le_one θ, Real.cos_le_one θ]
    rcases hs.1.eq_or_lt with e | e
    · subst e; simp at h0
    · nlinarith [mul_pos e (mul_pos hρ.1 (mul_pos (show (0 : ℝ) < π / 2 by positivity)
        (show 0 < Real.sin θ + Real.cos θ by linarith))), hs.2]

end Cycle

end Canon.Skein.Torus.Lattice
