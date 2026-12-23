/-
The exponent of a q-Pochhammer sum near a saddle.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoreEstimate
import Canon.VolumeConjecture.Modularity.Proofs.Effective.DilogTaylor

/-!
# The exponent near a saddle

Along `w ↦ z₀ + M w` the exponent of level `N`, less its value at a saddle `z₀`, is `N` times the
Hessian form and a cubic form plus a linear and a quadratic form that do not depend on `N`, up to
remainders with explicit constants in lower bounds of sines at the ends of the ranges of the
arguments.  A bound of the potential on the plane gives one of the exponent.

## Main definitions

* `VolumeConjecture.ModularityAux.CoreTerm`: the bounds of one argument.
* `VolumeConjecture.ModularityAux.linearVec`, `cubicTensor`, `quadExtra`: the forms.
* `VolumeConjecture.ModularityAux.ballConst`, `decayLoss`, `slabConst`, `quarticCoeff`,
  `cubicCoeff`: the constants of the bounds.

## Main results

* `VolumeConjecture.ModularityAux.re_exponent_le`: the bound on the ball.
* `VolumeConjecture.ModularityAux.norm_exponent_sub_forms_le`, `exponent_even_le`,
  `abs_im_exponent_le`: between the slabs.
-/

noncomputable section

open Complex Finset Matrix Canon Canon.QuantumDilog VolumeConjecture.Expansion
open Canon.FiveTwo (logTerm logTermDeriv)
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} (D : DilogData n)

/-- The bounds of one argument near the saddle: half widths `re`, `im` of its range over the
ball, `sinBall`, `low`, `den`, `height` bounding its sine and height there, `sinCentre` and `sinSlab` the
sine at the saddle and in the slab of half width `slab`, and `sq`, `sqRe` the squared lengths. -/
structure CoreTerm where
  /-- Half the width of the range of the real part over the ball. -/
  re : ℝ
  /-- Half the width of the range of the imaginary part over the ball. -/
  im : ℝ
  /-- A lower bound of the sine over the ball. -/
  sinBall : ℝ
  /-- A lower bound of the imaginary part over the ball. -/
  low : ℝ
  /-- A lower bound of the squared modulus of the sine over the ball. -/
  den : ℝ
  /-- A lower bound of the hyperbolic sine of the imaginary part over the ball. -/
  height : ℝ
  /-- A lower bound of the sine at the saddle. -/
  sinCentre : ℝ
  /-- A lower bound of the sine in the slab. -/
  sinSlab : ℝ
  /-- Half the width of the slab. -/
  slab : ℝ
  /-- A bound of the squared length of the complex linear form. -/
  sq : ℝ
  /-- A bound of the squared length of its real part. -/
  sqRe : ℝ

/-- The linear form of the argument `j` along the plane. -/
def planeDir (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin D.numTerms) (a : Fin n) : ℂ :=
  ∑ i, ((D.term j).coeff i : ℂ) * M i a

/-- The validity of the bounds `T` of the argument `j` on the ball `|w|² ≤ R`, for the levels from
`N₀` on. -/
structure CoreTerm.Holds (T : CoreTerm) (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (N₀ R : ℝ) (j : Fin D.numTerms) : Prop where
  sq_le : ∑ a, ‖planeDir D M j a‖ ^ 2 ≤ T.sq
  sqRe_le : ∑ a, (planeDir D M j a).re ^ 2 ≤ T.sqRe
  re_nonneg : 0 ≤ T.re
  re_le : T.sqRe * R ≤ T.re ^ 2
  im_nonneg : 0 ≤ T.im
  im_le : (∑ a, (planeDir D M j a).im ^ 2) * R ≤ T.im ^ 2
  sinBall_pos : 0 < T.sinBall
  ball_left : 0 < ((D.term j).arg z₀).re - (T.re + |((D.term j).shift).re| / N₀)
  ball_right : ((D.term j).arg z₀).re + (T.re + |((D.term j).shift).re| / N₀) < 1
  sinBall_left :
    T.sinBall ≤ Real.sin (π * (((D.term j).arg z₀).re - (T.re + |((D.term j).shift).re| / N₀)))
  sinBall_right :
    T.sinBall ≤ Real.sin (π * (((D.term j).arg z₀).re + (T.re + |((D.term j).shift).re| / N₀)))
  low_le : T.low ≤ ((D.term j).arg z₀).im - T.im
  den_pos : 0 < T.den
  den_le : ∀ u ∈ Set.Icc (((D.term j).arg z₀).im - T.im) (((D.term j).arg z₀).im + T.im),
    T.den ≤ T.sinBall ^ 2 + Real.sinh (π * u) ^ 2
  height_nonneg : 0 ≤ T.height
  height_le : ∀ u ∈ Set.Icc (((D.term j).arg z₀).im - T.im) (((D.term j).arg z₀).im + T.im),
    T.height ≤ |Real.sinh (π * u)|
  sinCentre_pos : 0 < T.sinCentre
  sinCentre_le : T.sinCentre ≤ Real.sin (π * ((D.term j).arg z₀).re)
  slab_pos : 0 < T.slab
  slab_left : 0 < ((D.term j).arg z₀).re - (T.slab + |((D.term j).shift).re| / N₀)
  slab_right : ((D.term j).arg z₀).re + (T.slab + |((D.term j).shift).re| / N₀) < 1
  sinSlab_pos : 0 < T.sinSlab
  sinSlab_left :
    T.sinSlab ≤ Real.sin (π * (((D.term j).arg z₀).re - (T.slab + |((D.term j).shift).re| / N₀)))
  sinSlab_right :
    T.sinSlab ≤ Real.sin (π * (((D.term j).arg z₀).re + (T.slab + |((D.term j).shift).re| / N₀)))

/-- The point of the plane over `w`. -/
def planeVec (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) : Fin n → ℂ :=
  M *ᵥ fun a => (w a : ℂ)

/-- The linear form of order `N⁰`. -/
def linearVec (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin n) : ℂ :=
  2 * π * I * ∑ i, (D.phaseSlope i : ℂ) * M i a +
    ∑ j, ((D.term j).sign : ℂ) * (D.term j).shift * logTermDeriv ((D.term j).arg z₀) *
      planeDir D M j a

/-- The tensor of the imaginary part of the cubic form. -/
def cubicTensor (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (a b c : Fin n) : ℝ :=
  -(∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 2 / (6 * sin (π * (D.term j).arg z₀) ^ 2)) *
    (planeDir D M j a * planeDir D M j b * planeDir D M j c)).im

/-- The quadratic form of order `N⁰`. -/
def quadExtra (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) : ℂ :=
  ∑ j, ((D.term j).sign : ℂ) * (D.term j).shift *
    ((π : ℂ) ^ 2 / (2 * sin (π * (D.term j).arg z₀) ^ 2)) * (∑ a, planeDir D M j a * w a) ^ 2

/-- The bound of the derivative of the logarithm over the ball. -/
def CoreTerm.derivBound (T : CoreTerm) : ℝ := π * Real.exp (-(π * T.low)) / T.sinBall

/-- The bound of the remainder of fourth order between the slabs. -/
def CoreTerm.quarticBound (T : CoreTerm) : ℝ :=
  π ^ 3 / 12 * min (4 / (5 * T.sinCentre ^ 3) + 1 / (5 * T.sinSlab ^ 3))
    (Real.sqrt (1 + T.height ^ 2) / Real.sqrt (T.sinSlab ^ 2 + T.height ^ 2) ^ 3)

variable {z₀ : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}

theorem sum_coeff_mul_planeVec (j : Fin D.numTerms) (w : Fin n → ℝ) :
    ∑ i, ((D.term j).coeff i : ℂ) * planeVec M w i = ∑ a, planeDir D M j a * w a := by
  simp only [planeVec, planeDir, Matrix.mulVec, dotProduct, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem arg_add (j : Fin D.numTerms) (z u : Fin n → ℂ) :
    (D.term j).arg (z + u) = (D.term j).arg z + ∑ i, ((D.term j).coeff i : ℂ) * u i := by
  simp only [DilogTerm.arg, Pi.add_apply, mul_add, sum_add_distrib]
  ring

/-- The exponent as `N` times the potential and the displacements. -/
theorem exponent_eq_potential {N : ℕ} (hN : 0 < N) (z : Fin n → ℂ) :
    D.exponent N z = N * D.potential z -
      ∑ j, ((D.term j).sign : ℂ) *
        (qdilog N ((D.term j).arg z + (D.term j).shift / N) - N * dilog ((D.term j).arg z)) +
      D.phaseCoeff 0 z + D.phaseCoeff 1 z / N := by
  have e : ∑ j, ((D.term j).sign : ℂ) *
      (qdilog N ((D.term j).arg z + (D.term j).shift / N) - N * dilog (1 / 2)) =
      ∑ j, ((D.term j).sign : ℂ) *
          (qdilog N ((D.term j).arg z + (D.term j).shift / N) - N * dilog ((D.term j).arg z)) +
        N * ∑ j, ((D.term j).sign : ℂ) * (dilog ((D.term j).arg z) - dilog (1 / 2)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [DilogData.exponent, D.two_pi_I_div_mul_phase hN, e, DilogData.potential,
    show D.phaseCoeff 1 z = D.phaseCoeff 1 0 from rfl]
  ring

/-- The phase of order `N⁰` is affine. -/
theorem phaseCoeff_zero_add (z u : Fin n → ℂ) :
    D.phaseCoeff 0 (z + u) - D.phaseCoeff 0 z =
      2 * π * I * ∑ i, (D.phaseSlope i : ℂ) * u i := by
  have h : ∑ i, ∑ l, (D.quad i l : ℂ) * (u i + u l) =
      ∑ i, (∑ l, ((D.quad i l : ℂ) + D.quad l i)) * u i := by
    simp only [mul_add, sum_add_distrib, add_mul, sum_mul]
    congr 1
    exact sum_comm
  have e : ∑ i, (D.phaseSlope i : ℂ) * u i =
      -(∑ i, ∑ l, (D.quad i l : ℂ) * (u i + u l)) / 2 + ∑ i, (D.lin i : ℂ) * u i := by
    rw [h, neg_div, sum_div, neg_add_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [DilogData.phaseSlope]
    ring
  rw [e]
  simp only [DilogData.phaseCoeff, Pi.add_apply, mul_add, sum_add_distrib, sum_sub_distrib]
  ring

/-- The potential against its quadratic part. -/
theorem potential_add_sub (z u : Fin n → ℂ) :
    D.potential (z + u) - D.potential z = D.lineDeriv z u + D.lineDeriv2 z u / 2 -
      ∑ j, ((D.term j).sign : ℂ) * (dilog ((D.term j).arg z + ∑ i, ((D.term j).coeff i : ℂ) * u i) -
        dilog ((D.term j).arg z) +
        logTerm ((D.term j).arg z) * ∑ i, ((D.term j).coeff i : ℂ) * u i +
        logTermDeriv ((D.term j).arg z) * (∑ i, ((D.term j).coeff i : ℂ) * u i) ^ 2 / 2) := by
  have e : ∀ (c A B C E : Fin D.numTerms → ℂ), ∑ j, c j * (A j - B j + C j + E j / 2) =
      ∑ j, c j * (A j - dilog (1 / 2)) - ∑ j, c j * (B j - dilog (1 / 2)) + ∑ j, c j * C j +
        (∑ j, c j * E j) / 2 := fun c A B C E => by
    rw [sum_div, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hQ : ∑ i, ∑ l, (D.quad i l : ℂ) * (z i + u i) * (z l + u l) +
        ∑ i, (D.linN i : ℂ) * (z i + u i) -
      (∑ i, ∑ l, (D.quad i l : ℂ) * z i * z l + ∑ i, (D.linN i : ℂ) * z i) =
      (∑ i, ∑ l, (D.quad i l : ℂ) * (z i * u l + u i * z l) + ∑ i, (D.linN i : ℂ) * u i) +
        ∑ i, ∑ l, (D.quad i l : ℂ) * (u i * u l) := by
    simp only [mul_add, add_mul, sum_add_distrib, mul_assoc]
    ring
  simp only [DilogData.potential, DilogData.lineDeriv, DilogData.lineDeriv2, arg_add, e,
    Pi.add_apply]
  linear_combination (2 * π * I) * hQ

/-- The exponent against the potential, with the linear terms. -/
theorem exponent_add_sub {N : ℕ} (hN : 0 < N) (w : Fin n → ℝ) :
    D.exponent N (z₀ + planeVec M w) - D.exponent N z₀ =
      N * (D.potential (z₀ + planeVec M w) - D.potential z₀) + ∑ a, linearVec D z₀ M a * w a -
        ∑ j, ((D.term j).sign : ℂ) *
          ((qdilog N ((D.term j).arg z₀ + (∑ a, planeDir D M j a * w a) + (D.term j).shift / N) -
              N * dilog ((D.term j).arg z₀ + ∑ a, planeDir D M j a * w a)) -
            (qdilog N ((D.term j).arg z₀ + (D.term j).shift / N) - N * dilog ((D.term j).arg z₀)) +
            (D.term j).shift * logTermDeriv ((D.term j).arg z₀) *
              ∑ a, planeDir D M j a * w a) := by
  have hl : ∑ a, linearVec D z₀ M a * w a =
      2 * π * I * ∑ i, (D.phaseSlope i : ℂ) * planeVec M w i +
        ∑ j, ((D.term j).sign : ℂ) * ((D.term j).shift * logTermDeriv ((D.term j).arg z₀) *
          ∑ a, planeDir D M j a * w a) := by
    simp only [linearVec, planeVec, Matrix.mulVec, dotProduct, add_mul, sum_add_distrib, mul_sum,
      sum_mul, mul_assoc]
    exact congrArg₂ (· + ·) sum_comm sum_comm
  have h1 : D.phaseCoeff 1 (z₀ + planeVec M w) = D.phaseCoeff 1 z₀ := rfl
  have e : ∀ (c A B C : Fin D.numTerms → ℂ), ∑ j, c j * (A j - B j + C j) =
      ∑ j, c j * A j - ∑ j, c j * B j + ∑ j, c j * C j := fun c A B C => by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [exponent_eq_potential D hN, exponent_eq_potential D hN, h1, hl, e,
    ← phaseCoeff_zero_add D z₀ (planeVec M w)]
  simp only [arg_add, sum_coeff_mul_planeVec]
  ring

theorem abs_re_sum_le (p : Fin n → ℂ) (w : Fin n → ℝ) {S R r : ℝ} (hS : ∑ a, (p a).re ^ 2 ≤ S)
    (hr : 0 ≤ r) (hSR : S * R ≤ r ^ 2) (hw : sqSum w ≤ R) : |(∑ a, p a * w a).re| ≤ r := by
  refine abs_le_of_sq_le_sq ?_ hr
  have e : (∑ a, p a * (w a : ℂ)).re = ∑ a, (p a).re * w a := by simp
  rw [e]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul hS hw (sqSum_nonneg w)
    ((sum_nonneg fun a _ => sq_nonneg _).trans hS)).trans hSR)

theorem abs_im_sum_le (p : Fin n → ℂ) (w : Fin n → ℝ) {R r : ℝ} (hr : 0 ≤ r)
    (hSR : (∑ a, (p a).im ^ 2) * R ≤ r ^ 2) (hw : sqSum w ≤ R) :
    |(∑ a, p a * w a).im| ≤ r := by
  refine abs_le_of_sq_le_sq ?_ hr
  have e : (∑ a, p a * (w a : ℂ)).im = ∑ a, (p a).im * w a := by simp
  rw [e]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    ((mul_le_mul_of_nonneg_left hw (sum_nonneg fun a _ => sq_nonneg _)).trans hSR)

theorem norm_sum_sq_le (p : Fin n → ℂ) (w : Fin n → ℝ) :
    ‖∑ a, p a * w a‖ ^ 2 ≤ (∑ a, ‖p a‖ ^ 2) * sqSum w := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, norm_real, Real.norm_eq_abs]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp [sqSum, sq_abs]

namespace CoreTerm.Holds

variable {D} {T : CoreTerm} {N₀ R : ℝ} {j : Fin D.numTerms} (h : T.Holds D z₀ M N₀ R j)

include h

/-- A point of the enlarged range over the ball. -/
theorem ball_bounds {t : ℂ} {r : ℝ} (hr : |r| ≤ |((D.term j).shift).re| / N₀)
    {d : ℝ} (hd : |d| ≤ T.re) (ht : t.re = ((D.term j).arg z₀).re + d + r) :
    t.re ∈ Set.Ioo (0 : ℝ) 1 ∧ T.sinBall ≤ Real.sin (π * t.re) := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  have hm : t.re ∈ Set.Icc (((D.term j).arg z₀).re - (T.re + |((D.term j).shift).re| / N₀))
      (((D.term j).arg z₀).re + (T.re + |((D.term j).shift).re| / N₀)) := by
    rw [ht]; constructor <;> linarith
  exact ⟨⟨h.ball_left.trans_le hm.1, hm.2.trans_lt h.ball_right⟩,
    le_sin_pi_of_mem h.ball_left.le h.ball_right.le h.sinBall_left h.sinBall_right hm⟩

/-- A point of the enlarged slab. -/
theorem slab_bounds {t : ℂ} {r : ℝ} (hr : |r| ≤ |((D.term j).shift).re| / N₀)
    {d : ℝ} (hd : |d| ≤ T.slab) (ht : t.re = ((D.term j).arg z₀).re + d + r) :
    t.re ∈ Set.Ioo (0 : ℝ) 1 ∧ T.sinSlab ≤ Real.sin (π * t.re) := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  have hm : t.re ∈ Set.Icc (((D.term j).arg z₀).re - (T.slab + |((D.term j).shift).re| / N₀))
      (((D.term j).arg z₀).re + (T.slab + |((D.term j).shift).re| / N₀)) := by
    rw [ht]; constructor <;> linarith
  exact ⟨⟨h.slab_left.trans_le hm.1, hm.2.trans_lt h.slab_right⟩,
    le_sin_pi_of_mem h.slab_left.le h.slab_right.le h.sinSlab_left h.sinSlab_right hm⟩

theorem derivBound_nonneg : 0 ≤ T.derivBound :=
  div_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le) h.sinBall_pos.le

theorem quarticBound_nonneg : 0 ≤ T.quarticBound := by
  have := h.sinCentre_pos
  have := h.sinSlab_pos
  refine mul_nonneg (by positivity) (le_min ?_ ?_) <;> positivity

/-- The remainder of fourth order on the enlarged slab. -/
theorem norm_remainder_le {x : ℂ} {r : ℝ} (hr : |r| ≤ |((D.term j).shift).re| / N₀) {d : ℝ}
    (hd : |d| ≤ T.slab) (hx : x.re = d + r) (hxi : |x.im| ≤ T.im) :
    ‖dilog ((D.term j).arg z₀ + x) - (dilog ((D.term j).arg z₀) -
        logTerm ((D.term j).arg z₀) * x - logTermDeriv ((D.term j).arg z₀) * x ^ 2 / 2 +
        (π : ℂ) ^ 2 / (6 * sin (π * (D.term j).arg z₀) ^ 2) * x ^ 3)‖ ≤
      T.quarticBound * ‖x‖ ^ 4 := by
  obtain ⟨hA, hsA⟩ := h.slab_bounds (t := (D.term j).arg z₀) (r := 0) (d := 0)
    (by rw [abs_zero]; exact (abs_nonneg r).trans hr) (by simpa using h.slab_pos.le) (by simp)
  obtain ⟨hB, hsB⟩ := h.slab_bounds (t := (D.term j).arg z₀ + x) hr hd
    (by rw [add_re, hx, add_assoc])
  rw [CoreTerm.quarticBound, mul_min_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _
    (by positivity)]
  refine le_min (norm_dilog_taylor_le hA hB h.sinCentre_pos h.sinSlab_pos h.sinCentre_le hsB)
    (norm_dilog_taylor_le_of_height hA hB h.sinSlab_pos hsA hsB h.height_nonneg fun u hu =>
      h.height_le u (Set.uIcc_subset_Icc ?_ ?_ hu))
  · constructor <;> linarith [h.im_nonneg]
  · rw [add_im]
    constructor <;> linarith [abs_le.1 hxi]

/-- Faddeev's dilogarithm against the dilogarithm over the ball. -/
theorem norm_qdilog_sub_le {N : ℕ} (hN : 32 ≤ N) (hNN : N₀ ≤ N) (hN₀ : 0 < N₀) {d : ℂ}
    (hdre : |d.re| ≤ T.re) (hdim : |d.im| ≤ T.im) :
    ‖qdilog N ((D.term j).arg z₀ + d + (D.term j).shift / N) -
        N * dilog ((D.term j).arg z₀ + d + (D.term j).shift / N)‖ ≤ T.derivBound / (20 * N₀) := by
  have hN' : (0 : ℝ) < N := hN₀.trans_le hNN
  have hs : ((D.term j).shift).im = 0 := by simp [DilogTerm.shift]
  set t := (D.term j).arg z₀ + d + (D.term j).shift / N
  obtain ⟨hI, hsin⟩ := h.ball_bounds (r := ((D.term j).shift).re / N) (d := d.re) (t := t)
    (by rw [abs_div, abs_of_pos hN']; exact div_le_div_of_nonneg_left (abs_nonneg _) hN₀ hNN)
    hdre (by simp [t, Complex.div_natCast_re])
  have him : T.low ≤ t.im := by
    simp only [t, add_im, Complex.div_natCast_im, hs, zero_div, add_zero]
    linarith [h.low_le, (abs_le.1 hdim).1]
  refine (norm_qdilog_sub_mul_dilog_le hN hI.1 hI.2).trans ?_
  rw [CoreTerm.derivBound, div_div, show T.sinBall * (20 * N₀) = 20 * N₀ * T.sinBall by ring]
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    Real.pi_pos.le) (mul_pos (mul_pos (by norm_num) hN₀) h.sinBall_pos) ?_
  · nlinarith [Real.pi_pos]
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hNN (by norm_num)) hsin h.sinBall_pos.le
      (by positivity)

end CoreTerm.Holds

variable {T : Fin D.numTerms → CoreTerm} {N₀ R : ℝ}

/-- The constant of the bound on the ball. -/
def ballConst (T : Fin D.numTerms → CoreTerm) (N₀ : ℝ) : ℝ :=
  (∑ j, |((D.term j).sign : ℝ)| * (T j).derivBound * (((D.term j).shift).re ^ 2 + 1 / 10)) / N₀

/-- The loss of decay on the ball. -/
def decayLoss (T : Fin D.numTerms → CoreTerm) (N₀ : ℝ) : ℝ :=
  (∑ j, |((D.term j).sign : ℝ)| * |((D.term j).shift).re| * (π ^ 2 / (T j).den) * (T j).sq) / N₀

/-- **The exponent on the ball.** -/
theorem re_exponent_le (hT : ∀ j, (T j).Holds D z₀ M N₀ R j) (hN₀ : 0 < N₀) {N : ℕ} (hN : 32 ≤ N)
    (hNN : N₀ ≤ N) {κ : ℝ} {w : Fin n → ℝ} (hw : sqSum w ≤ R)
    (hform : (D.potential (z₀ + planeVec M w)).re ≤
      (D.potential z₀).re - κ / 2 * sqSum w) :
    (D.exponent N (z₀ + planeVec M w) - D.exponent N z₀).re ≤
      -((κ - decayLoss D T N₀) * N / 2) * sqSum w + (∑ a, (linearVec D z₀ M a).re * w a) +
        ballConst D T N₀ := by
  have hN' : (0 : ℝ) < N := hN₀.trans_le hNN
  have hterm : ∀ j, ‖((D.term j).sign : ℂ) *
      ((qdilog N ((D.term j).arg z₀ + (∑ a, planeDir D M j a * w a) + (D.term j).shift / N) -
          N * dilog ((D.term j).arg z₀ + ∑ a, planeDir D M j a * w a)) -
        (qdilog N ((D.term j).arg z₀ + (D.term j).shift / N) - N * dilog ((D.term j).arg z₀)) +
        (D.term j).shift * logTermDeriv ((D.term j).arg z₀) * ∑ a, planeDir D M j a * w a)‖ ≤
      |((D.term j).sign : ℝ)| * (T j).derivBound * (((D.term j).shift).re ^ 2 + 1 / 10) / N₀ +
        |((D.term j).sign : ℝ)| * |((D.term j).shift).re| * (π ^ 2 / (T j).den) * (T j).sq *
          (sqSum w / 2) := fun j => by
    have h := hT j
    set a := (D.term j).arg z₀
    set σ := (D.term j).shift
    set d := ∑ c, planeDir D M j c * (w c : ℂ)
    set e := σ / (N : ℂ) with he
    have hσ : σ.im = 0 := by simp [σ, DilogTerm.shift]
    have hσn : ‖σ‖ = |σ.re| := by
      rw [← Complex.re_add_im σ, hσ]; simp
    have her : |e.re| ≤ |σ.re| / N₀ := by
      rw [he, Complex.div_natCast_re, abs_div, abs_of_pos hN']
      exact div_le_div_of_nonneg_left (abs_nonneg _) hN₀ hNN
    have hdre := abs_re_sum_le _ w h.sqRe_le h.re_nonneg h.re_le hw
    have hdim := abs_im_sum_le _ w h.im_nonneg h.im_le hw
    have h0re : |(0 : ℂ).re| ≤ (T j).re := by simpa using h.re_nonneg
    have h0im : |(0 : ℂ).im| ≤ (T j).im := by simpa using h.im_nonneg
    have hA := h.ball_bounds (t := a) (r := 0) (d := 0) (by simp; positivity)
      (by simpa using h.re_nonneg) (by simp [a])
    have hB := h.ball_bounds (t := a + d) (r := 0) (d := d.re) (by simp; positivity) hdre (by simp [a])
    have hA' := h.ball_bounds (t := a + e) (r := e.re) (d := 0) her (by simpa using h.re_nonneg)
      (by simp [a])
    have hB' := h.ball_bounds (t := a + d + e) (r := e.re) (d := d.re) her hdre (by simp [a])
    have hlow : (T j).low ≤ a.im ∧ (T j).low ≤ (a + d).im := by
      constructor
      · linarith [h.low_le, h.im_nonneg]
      · simp only [add_im]; linarith [h.low_le, (abs_le.1 hdim).1]
    have hei : e.im = 0 := by simp [he, Complex.div_natCast_im, hσ]
    have r1 := norm_dilog_add_sub_le (a := a + d) (e := e) hB.1 hB'.1 h.sinBall_pos hB.2 hB'.2
      hlow.2 (by simpa [hei] using hlow.2)
    have r0 := norm_dilog_add_sub_le (a := a) (e := e) hA.1 hA'.1 h.sinBall_pos hA.2 hA'.2
      hlow.1 (by simpa [hei] using hlow.1)
    have r2 := norm_logTerm_add_sub_le (a := a) (e := d) hA.1 hB.1 h.sinBall_pos.le hA.2 hB.2
      h.den_pos fun u hu => h.den_le u (by
        refine Set.uIcc_subset_Icc ?_ ?_ hu
        · constructor <;> linarith [h.im_nonneg]
        · simp only [add_im]
          constructor <;> linarith [abs_le.1 hdim])
    have q1 := h.norm_qdilog_sub_le hN hNN hN₀ hdre hdim
    have q0 := h.norm_qdilog_sub_le hN hNN hN₀ h0re h0im
    rw [add_zero] at q0
    have hNe : (N : ℂ) * e = σ := by
      rw [he, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega : N ≠ 0))]
    have key : (qdilog N (a + d + e) - N * dilog (a + d)) - (qdilog N (a + e) - N * dilog a) +
        σ * logTermDeriv a * d =
        (qdilog N (a + d + e) - N * dilog (a + d + e)) - (qdilog N (a + e) - N * dilog (a + e)) +
          N * (dilog (a + d + e) - dilog (a + d) + logTerm (a + d) * e) -
          N * (dilog (a + e) - dilog a + logTerm a * e) -
          σ * (logTerm (a + d) - logTerm a - logTermDeriv a * d) := by
      rw [← hNe]; ring
    have hen : ‖e‖ ^ 2 = σ.re ^ 2 / N ^ 2 := by
      rw [he, norm_div, hσn, Complex.norm_natCast, div_pow, sq_abs]
    have hK : (π * Real.exp (-(π * (T j).low)) / (2 * (T j).sinBall)) = (T j).derivBound / 2 := by
      rw [CoreTerm.derivBound]; ring
    rw [hK, hen] at r1 r0
    have hd2 : ‖d‖ ^ 2 ≤ (T j).sq * sqSum w := (norm_sum_sq_le _ w).trans
      (mul_le_mul_of_nonneg_right h.sq_le (sqSum_nonneg w))
    rw [norm_mul, Complex.norm_intCast, key]
    have htot := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add q1 q0))
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left r1 (norm_nonneg (N : ℂ))))))
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left r0 (norm_nonneg (N : ℂ))))))
      ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left r2 (norm_nonneg σ))))
    refine (mul_le_mul_of_nonneg_left htot (abs_nonneg _)).trans ?_
    have h1 : (N : ℝ) * ((T j).derivBound / 2 * (σ.re ^ 2 / N ^ 2)) ≤
        (T j).derivBound / 2 * σ.re ^ 2 / N₀ := by
      rw [show (N : ℝ) * ((T j).derivBound / 2 * (σ.re ^ 2 / N ^ 2)) =
        (T j).derivBound / 2 * σ.re ^ 2 / N by field_simp]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (div_nonneg h.derivBound_nonneg two_pos.le) (sq_nonneg _)) hN₀ hNN
    have h2 : |σ.re| * (π ^ 2 / (2 * (T j).den) * ‖d‖ ^ 2) ≤
        |σ.re| * (π ^ 2 / (T j).den) * (T j).sq * (sqSum w / 2) := by
      calc |σ.re| * (π ^ 2 / (2 * (T j).den) * ‖d‖ ^ 2)
          ≤ |σ.re| * (π ^ 2 / (2 * (T j).den) * ((T j).sq * sqSum w)) := by
            have := h.den_pos
            gcongr
        _ = _ := by ring
    rw [Complex.norm_natCast, hσn]
    calc |((D.term j).sign : ℝ)| * _ ≤ |((D.term j).sign : ℝ)| *
          ((T j).derivBound * (σ.re ^ 2 + 1 / 10) / N₀ +
            |σ.re| * (π ^ 2 / (T j).den) * (T j).sq * (sqSum w / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [show (T j).derivBound * (σ.re ^ 2 + 1 / 10) / N₀ = (T j).derivBound / (20 * N₀) +
            (T j).derivBound / (20 * N₀) + (T j).derivBound / 2 * σ.re ^ 2 / N₀ +
            (T j).derivBound / 2 * σ.re ^ 2 / N₀ by field_simp; ring]
          linarith
      _ = _ := by ring
  rw [exponent_add_sub D (by omega) w, sub_re, add_re]
  have hs := (Complex.abs_re_le_norm _).trans (norm_sum_le_of_le univ fun j _ => hterm j)
  rw [sum_add_distrib, ← sum_div, ← sum_mul] at hs
  have hl : (∑ a, linearVec D z₀ M a * (w a : ℂ)).re = ∑ a, (linearVec D z₀ M a).re * w a := by
    simp
  have hpot : ((N : ℂ) * (D.potential (z₀ + planeVec M w) - D.potential z₀)).re ≤
      N * (-(κ / 2) * sqSum w) := by
    rw [mul_re, natCast_im, zero_mul, sub_zero, natCast_re, sub_re]
    exact mul_le_mul_of_nonneg_left (by linarith) hN'.le
  have hloss : (∑ j, |((D.term j).sign : ℝ)| * |((D.term j).shift).re| * (π ^ 2 / (T j).den) *
      (T j).sq) * (sqSum w / 2) ≤ decayLoss D T N₀ * N / 2 * sqSum w := by
    rw [decayLoss, div_mul_eq_mul_div]
    set S := ∑ j, |((D.term j).sign : ℝ)| * |((D.term j).shift).re| * (π ^ 2 / (T j).den) *
      (T j).sq
    have hS : 0 ≤ S := sum_nonneg fun j _ => by
      have := (hT j).den_pos
      have := (sum_nonneg fun a _ => sq_nonneg ‖planeDir D M j a‖).trans (hT j).sq_le
      positivity
    have : S ≤ S * N / N₀ := by
      rw [le_div_iff₀ hN₀]; exact mul_le_mul_of_nonneg_left hNN hS
    calc S * (sqSum w / 2) ≤ S * N / N₀ * (sqSum w / 2) :=
          mul_le_mul_of_nonneg_right this (by linarith [sqSum_nonneg w])
      _ = _ := by ring
  rw [ballConst, hl]
  linarith [(abs_le.1 hs).1]

/-- The constant of the remainder between the slabs. -/
def slabConst (T : Fin D.numTerms → CoreTerm) (N₀ : ℝ) : ℝ :=
  ∑ j, |((D.term j).sign : ℝ)| * ((T j).derivBound / (10 * N₀) +
    (T j).quarticBound * 126 * ((D.term j).shift).re ^ 4 / N₀ ^ 3)

/-- The coefficients of the fourth powers. -/
def quarticCoeff (T : Fin D.numTerms → CoreTerm) (j : Fin D.numTerms) : ℝ :=
  |((D.term j).sign : ℝ)| * (T j).quarticBound * (125 / 64)

/-- The coefficients of the lengths. -/
def cubicCoeff (T : Fin D.numTerms → CoreTerm) (N₀ : ℝ) (j : Fin D.numTerms) : ℝ :=
  |((D.term j).sign : ℝ)| * ((D.term j).shift).re ^ 2 * (π ^ 2 / (2 * (T j).sinCentre ^ 2)) / N₀

/-- The cubic form along the plane. -/
def cubicForm (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) : ℂ :=
  ∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 2 / (6 * sin (π * (D.term j).arg z₀) ^ 2)) *
    (∑ a, planeDir D M j a * w a) ^ 3

/-- The linear form of order `N⁻¹`. -/
def linearExtra (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) (w : Fin n → ℝ) : ℂ :=
  ∑ j, ((D.term j).sign : ℂ) * ((D.term j).shift ^ 2 / N) *
    ((π : ℂ) ^ 2 / (2 * sin (π * (D.term j).arg z₀) ^ 2)) * ∑ a, planeDir D M j a * w a

theorem add_pow_four_le (x y : ℝ) :
    (x + y) ^ 4 ≤ 125 / 64 * x ^ 4 + 125 * y ^ 4 := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 4) ⟨2, rfl⟩).2 (Set.mem_univ (5 / 4 * x))
    (Set.mem_univ (5 * y)) (show (0 : ℝ) ≤ 4 / 5 by norm_num) (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  linarith [h, (show (4 / 5 : ℝ) * (5 / 4 * x) + 1 / 5 * (5 * y) = x + y by ring) ▸ h]

/-- **The exponent between the slabs**: the Hessian, cubic, linear and quadratic forms, up to an
explicit remainder. -/
theorem norm_exponent_sub_forms_le (hT : ∀ j, (T j).Holds D z₀ M N₀ R j) (hN₀ : 0 < N₀) {N : ℕ}
    (hN : 32 ≤ N) (hNN : N₀ ≤ N) (hcrit : ∀ u, D.lineDeriv z₀ u = 0) {w : Fin n → ℝ}
    (hw : sqSum w ≤ R) (hslab : ∀ j, |∑ a, (planeDir D M j a).re * w a| ≤ (T j).slab) :
    ‖D.exponent N (z₀ + planeVec M w) - D.exponent N z₀ -
        (N * (D.lineDeriv2 z₀ (planeVec M w) / 2 - cubicForm D z₀ M w) +
          ∑ a, linearVec D z₀ M a * w a - quadExtra D z₀ M w - linearExtra D z₀ M N w)‖ ≤
      slabConst D T N₀ + N * ∑ j, quarticCoeff D T j * ‖∑ a, planeDir D M j a * w a‖ ^ 4 := by
  have hN' : (0 : ℝ) < N := hN₀.trans_le hNN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set a := fun j => (D.term j).arg z₀ with ha
  set d := fun j => ∑ c, planeDir D M j c * (w c : ℂ) with hd
  set e := fun j => (D.term j).shift / (N : ℂ) with he
  set Rm := fun j (x : ℂ) => dilog (a j + x) - (dilog (a j) - logTerm (a j) * x -
    logTermDeriv (a j) * x ^ 2 / 2 + (π : ℂ) ^ 2 / (6 * sin (π * a j) ^ 2) * x ^ 3) with hR
  have key : D.exponent N (z₀ + planeVec M w) - D.exponent N z₀ -
      (N * (D.lineDeriv2 z₀ (planeVec M w) / 2 - cubicForm D z₀ M w) +
        ∑ a, linearVec D z₀ M a * w a - quadExtra D z₀ M w - linearExtra D z₀ M N w) =
      -∑ j, ((D.term j).sign : ℂ) *
        ((qdilog N (a j + d j + e j) - N * dilog (a j + d j + e j)) -
          (qdilog N (a j + e j) - N * dilog (a j + e j)) +
          N * (Rm j (d j + e j) - Rm j (e j))) := by
    rw [exponent_add_sub D (by omega) w, potential_add_sub, hcrit, cubicForm, quadExtra,
      linearExtra]
    simp only [sum_coeff_mul_planeVec]
    have e1 : ∀ (c A B C Q E S : Fin D.numTerms → ℂ),
        (∀ j, (N : ℂ) * (c j * A j) + c j * B j - N * C j - Q j - E j = c j * S j) →
        (N : ℂ) * ∑ j, c j * A j + ∑ j, c j * B j - N * ∑ j, C j - ∑ j, Q j - ∑ j, E j =
          ∑ j, c j * S j := fun c A B C Q E S h => by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => h j
    refine Eq.trans ?_ (congrArg Neg.neg (e1 (fun j => ((D.term j).sign : ℂ))
      (fun j => dilog (a j + d j) - dilog (a j) + logTerm (a j) * d j +
        logTermDeriv (a j) * d j ^ 2 / 2)
      (fun j => (qdilog N (a j + d j + e j) - N * dilog (a j + d j)) -
        (qdilog N (a j + e j) - N * dilog (a j)) + (D.term j).shift * logTermDeriv (a j) * d j)
      (fun j => ((D.term j).sign : ℂ) * ((π : ℂ) ^ 2 / (6 * sin (π * a j) ^ 2)) * d j ^ 3)
      (fun j => ((D.term j).sign : ℂ) * (D.term j).shift *
        ((π : ℂ) ^ 2 / (2 * sin (π * a j) ^ 2)) * d j ^ 2)
      (fun j => ((D.term j).sign : ℂ) * ((D.term j).shift ^ 2 / N) *
        ((π : ℂ) ^ 2 / (2 * sin (π * a j) ^ 2)) * d j) _ fun j => ?_))
    · simp only [ha, hd, he]
      ring
    · simp only [hR, he]
      rw [show a j + (d j + (D.term j).shift / N) = a j + d j + (D.term j).shift / N by ring]
      field_simp
      ring
  rw [key, norm_neg, mul_sum, slabConst, ← sum_add_distrib]
  refine norm_sum_le_of_le univ fun j _ => ?_
  have h := hT j
  set σ := (D.term j).shift
  have hσ : σ.im = 0 := by simp [σ, DilogTerm.shift]
  have hσn : ‖σ‖ = |σ.re| := by
    rw [← Complex.re_add_im σ, hσ]; simp
  have her : |(e j).re| ≤ |σ.re| / N₀ := by
    simp only [he]
    rw [Complex.div_natCast_re, abs_div, abs_of_pos hN']
    exact div_le_div_of_nonneg_left (abs_nonneg _) hN₀ hNN
  have hdre := abs_re_sum_le _ w h.sqRe_le h.re_nonneg h.re_le hw
  have hdim := abs_im_sum_le _ w h.im_nonneg h.im_le hw
  have hds : |(d j).re| ≤ (T j).slab := by
    refine le_of_eq_of_le ?_ (hslab j)
    simp [hd]
  have hei : (e j).im = 0 := by
    simp only [he]
    rw [Complex.div_natCast_im, hσ, zero_div]
  have r1 : ‖Rm j (d j + e j)‖ ≤ (T j).quarticBound * ‖d j + e j‖ ^ 4 :=
    h.norm_remainder_le her hds (by simp) (by rw [add_im, hei, add_zero]; exact hdim)
  have r0 : ‖Rm j (e j)‖ ≤ (T j).quarticBound * ‖e j‖ ^ 4 :=
    h.norm_remainder_le (d := 0) her (by simpa using h.slab_pos.le) (by simp)
      (by rw [hei, abs_zero]; exact h.im_nonneg)
  have q1 := h.norm_qdilog_sub_le hN hNN hN₀ hdre hdim
  have q0 := h.norm_qdilog_sub_le hN hNN hN₀ (d := 0) (by simpa using h.re_nonneg)
    (by simpa using h.im_nonneg)
  rw [add_zero] at q0
  have htot := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add q1 q0))
    ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add r1 r0)) (norm_nonneg (N : ℂ)))))
  rw [norm_mul, Complex.norm_intCast, quarticCoeff]
  refine (mul_le_mul_of_nonneg_left htot (abs_nonneg _)).trans ?_
  rw [Complex.norm_natCast]
  have hde : ‖d j + e j‖ ^ 4 ≤ 125 / 64 * ‖d j‖ ^ 4 + 125 * ‖e j‖ ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans (add_pow_four_le _ _)
  have hen : (N : ℝ) * ‖e j‖ ^ 4 ≤ σ.re ^ 4 / N₀ ^ 3 := by
    simp only [he]
    rw [norm_div, hσn, Complex.norm_natCast, div_pow, Even.pow_abs ⟨2, rfl⟩,
      show (N : ℝ) * (σ.re ^ 4 / N ^ 4) = σ.re ^ 4 / N ^ 3 by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hN₀.le hNN 3)
  have hq := h.quarticBound_nonneg
  calc |((D.term j).sign : ℝ)| * _ ≤ |((D.term j).sign : ℝ)| *
        ((T j).derivBound / (10 * N₀) + (T j).quarticBound * 126 * (σ.re ^ 4 / N₀ ^ 3) +
          N * ((T j).quarticBound * (125 / 64) * ‖d j‖ ^ 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 := mul_le_mul_of_nonneg_left hde (mul_nonneg hN'.le hq)
        have h2 := mul_le_mul_of_nonneg_left hen hq
        have h3 : (T j).derivBound / (20 * N₀) + (T j).derivBound / (20 * N₀) =
            (T j).derivBound / (10 * N₀) := by field_simp; ring
        linarith
    _ = _ := by simp only [hd]; ring

/-- The real parts of the exponent on a pair between the slabs. -/
theorem exponent_even_le (hT : ∀ j, (T j).Holds D z₀ M N₀ R j) (hN₀ : 0 < N₀) {N : ℕ}
    (hN : 32 ≤ N) (hNN : N₀ ≤ N) (hcrit : ∀ u, D.lineDeriv z₀ u = 0) {εR β : ℝ} {w : Fin n → ℝ}
    (hw : sqSum w ≤ R) (hslab : ∀ j, |∑ a, (planeDir D M j a).re * w a| ≤ (T j).slab)
    (hε : |(D.lineDeriv2 z₀ (planeVec M w)).re + sqSum w| ≤ εR * sqSum w)
    (hβ : |(quadExtra D z₀ M w).re| ≤ β * sqSum w) :
    -((N : ℝ) * sqSum w) - 2 * (slabConst D T N₀ + (N * (εR / 2) + β) * sqSum w +
        N * ∑ j, quarticCoeff D T j * ‖∑ a, planeDir D M j a * w a‖ ^ 4) ≤
      (D.exponent N (z₀ + planeVec M w) - D.exponent N z₀).re +
        (D.exponent N (z₀ + planeVec M (-w)) - D.exponent N z₀).re := by
  have h1 := norm_exponent_sub_forms_le D hT hN₀ hN hNN hcrit hw hslab
  have h2 := norm_exponent_sub_forms_le D hT hN₀ hN hNN hcrit (w := -w) (by rwa [sqSum_neg])
    (fun j => by simpa using hslab j)
  have hsq : ∀ j, (∑ a, planeDir D M j a * ((-w) a : ℝ)) = -∑ a, planeDir D M j a * w a :=
    fun j => by simp
  have hL2 : D.lineDeriv2 z₀ (planeVec M (-w)) = D.lineDeriv2 z₀ (planeVec M w) := by
    simp only [DilogData.lineDeriv2, sum_coeff_mul_planeVec, hsq, neg_sq]
    congr 3
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    simp [planeVec, Matrix.mulVec, dotProduct]
  have hC : cubicForm D z₀ M (-w) = -cubicForm D z₀ M w := by
    simp only [cubicForm, hsq]
    exact (sum_congr rfl fun j _ => by ring).trans (sum_neg_distrib _)
  have hQ : quadExtra D z₀ M (-w) = quadExtra D z₀ M w := by
    simp only [quadExtra, hsq, neg_sq]
  have hE : linearExtra D z₀ M N (-w) = -linearExtra D z₀ M N w := by
    simp only [linearExtra, hsq, mul_neg, sum_neg_distrib]
  have hl : ∑ a, linearVec D z₀ M a * ((-w) a : ℝ) = -∑ a, linearVec D z₀ M a * w a := by simp
  simp only [hsq, norm_neg, hL2, hC, hQ, hE, hl] at h2
  have g1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
  have g2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  simp only [sub_re, add_re, neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
    Complex.div_ofNat_re] at g1 g2 ⊢
  obtain ⟨he1, -⟩ := abs_le.1 hε
  obtain ⟨-, hb2⟩ := abs_le.1 hβ
  have he3 := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-- The imaginary part of the exponent between the slabs. -/
theorem abs_im_exponent_le (hT : ∀ j, (T j).Holds D z₀ M N₀ R j) (hN₀ : 0 < N₀) {N : ℕ}
    (hN : 32 ≤ N) (hNN : N₀ ≤ N) (hcrit : ∀ u, D.lineDeriv z₀ u = 0) {εI β : ℝ} {w : Fin n → ℝ}
    (hw : sqSum w ≤ R) (hslab : ∀ j, |∑ a, (planeDir D M j a).re * w a| ≤ (T j).slab)
    (hε : |(D.lineDeriv2 z₀ (planeVec M w)).im| ≤ εI * sqSum w)
    (hβ : |(quadExtra D z₀ M w).im| ≤ β * sqSum w) :
    |(D.exponent N (z₀ + planeVec M w) - D.exponent N z₀).im| ≤
      |∑ a, (linearVec D z₀ M a).im * w a| +
        N * |∑ x, ∑ y, ∑ z, cubicTensor D z₀ M x y z * w x * w y * w z| + slabConst D T N₀ +
        (N * (εI / 2) + β) * sqSum w +
        N * (∑ j, quarticCoeff D T j * ‖∑ a, planeDir D M j a * w a‖ ^ 4) +
        ∑ j, cubicCoeff D T N₀ j * ‖∑ a, planeDir D M j a * w a‖ := by
  have hN' : (0 : ℝ) < N := hN₀.trans_le hNN
  have h1 := (Complex.abs_im_le_norm _).trans
    (norm_exponent_sub_forms_le D hT hN₀ hN hNN hcrit hw hslab)
  have hC : ∑ x, ∑ y, ∑ z, cubicTensor D z₀ M x y z * w x * w y * w z =
      -(cubicForm D z₀ M w).im := by
    have e : cubicForm D z₀ M w = ∑ x, ∑ y, ∑ z,
        (∑ j, ((D.term j).sign : ℂ) * ((π : ℂ) ^ 2 / (6 * sin (π * (D.term j).arg z₀) ^ 2)) *
          (planeDir D M j x * planeDir D M j y * planeDir D M j z)) *
          ((w x * w y * w z : ℝ) : ℂ) := by
      simp only [cubicForm, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [e, im_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [im_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [im_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [im_mul_ofReal, cubicTensor]
    ring
  have hE : |(linearExtra D z₀ M N w).im| ≤
      ∑ j, cubicCoeff D T N₀ j * ‖∑ a, planeDir D M j a * w a‖ := by
    refine (Complex.abs_im_le_norm _).trans (norm_sum_le_of_le univ fun j _ => ?_)
    have h := hT j
    set σ := (D.term j).shift
    have hσ : ‖σ‖ ^ 2 = σ.re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [σ, DilogTerm.shift, sq]
    have hs0 := h.sinCentre_pos
    have hsin : (T j).sinCentre ^ 2 ≤ ‖sin (π * (D.term j).arg z₀)‖ ^ 2 := by
      rw [norm_sin_pi_mul_sq]
      exact (pow_le_pow_left₀ hs0.le h.sinCentre_le 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, norm_div, norm_div, norm_pow, hσ,
      Complex.norm_natCast, norm_mul, norm_pow, norm_pow, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, cubicCoeff, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) hN₀ hNN) (abs_nonneg _)) (by ring))
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hsin two_pos.le)) (by positivity) (by positivity))
      (norm_nonneg _)
  have hl : (∑ a, linearVec D z₀ M a * (w a : ℂ)).im = ∑ a, (linearVec D z₀ M a).im * w a := by
    simp
  simp only [sub_im, add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero,
    Complex.div_ofNat_im, hl] at h1
  rw [hC, abs_neg]
  have t1 := abs_le.1 h1
  have t2 := abs_le.1 hε
  have t3 := abs_le.1 hβ
  have t4 := abs_le.1 hE
  have t5 := abs_le.1 (le_refl |∑ a, (linearVec D z₀ M a).im * w a|)
  have t6 := abs_le.1 (le_refl |(cubicForm D z₀ M w).im|)
  have a1 := mul_le_mul_of_nonneg_left t2.1 hN'.le
  have a2 := mul_le_mul_of_nonneg_left t2.2 hN'.le
  have b1 := mul_le_mul_of_nonneg_left t6.1 hN'.le
  have b2 := mul_le_mul_of_nonneg_left t6.2 hN'.le
  rw [sub_im, abs_le]
  constructor <;> linarith

end VolumeConjecture.ModularityAux

end
