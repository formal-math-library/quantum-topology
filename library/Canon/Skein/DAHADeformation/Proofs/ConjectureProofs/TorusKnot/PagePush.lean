/-
The push of the sphere along the fibres of its Hopf fibration which fixes the torus knot of
type (4, 3).
-/
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.OpenBookPoint

/-!
# Pushing off a page

For `|s| < 1` the map `(z, w) ↦ (z + s w, w + s z)`, normalised, moves `g = w z̄` to a positive
multiple of `g + s + s² ḡ`.  Multiplied by a phase it preserves the knot and the circle
`g = -1/2`, and for `s` near `1` it moves a compact set that misses the circle off the page
`g ≤ 0`.

## Main definitions and results

* `ConjectureProofs.DAHA.pushVec`, `ConjectureProofs.DAHA.pullVec`.
* `ConjectureProofs.DAHA.mem_slitPlane_of_gt`.
-/

open Set Function Metric Knot.SphereTube Manifold3.UnknotSurgery
open scoped Real ComplexConjugate ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

/-- The Euclidean four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The phase `w z̄` of a page at a point. -/
def pageRatio (y : E4) : ℂ := wCoord y * conj (zCoord y)

/-- The squared norm of `(z + s w, w + s z)`. -/
def mixScale (s : ℝ) (y : E4) : ℝ :=
  ‖zCoord y + s * wCoord y‖ ^ 2 + ‖wCoord y + s * zCoord y‖ ^ 2

/-- The normalised linear mixing of the two coordinates. -/
def mixVec (s : ℝ) (y : E4) : E4 :=
  ofCoords (((√(mixScale s y))⁻¹ : ℝ) * (zCoord y + s * wCoord y))
    (((√(mixScale s y))⁻¹ : ℝ) * (wCoord y + s * zCoord y))

/-- The product of a complex number with a point of `ℂ²`. -/
def scaleVec (c : ℂ) (y : E4) : E4 := ofCoords (c * zCoord y) (c * wCoord y)

/-- The phase which makes the mixing preserve the knot. -/
def pushPhase (s : ℝ) (y : E4) : ℂ := conj (phase (1 + 2 * s * pageRatio y)) ^ 7

/-- The push of parameter `s`. -/
def pushVec (s : ℝ) (y : E4) : E4 := scaleVec (pushPhase s y) (mixVec s y)

/-- The inverse of the push of parameter `s`. -/
def pullVec (s : ℝ) (y : E4) : E4 := scaleVec (conj (pushPhase s (mixVec (-s) y))) (mixVec (-s) y)

variable {s : ℝ} {y : E4}

/-- On the sphere the ratio has modulus at most `1/2`. -/
theorem norm_pageRatio_le (hy : ‖y‖ = 1) : ‖pageRatio y‖ ≤ 1 / 2 := by
  have h := Manifold3.UnknotSurgery.norm_sq_eq y
  rw [hy] at h
  rw [pageRatio, norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖zCoord y‖ - ‖wCoord y‖)]

/-- The squared norm of the mixed point. -/
theorem mixScale_eq (hy : ‖y‖ = 1) : mixScale s y = 1 + s ^ 2 + 4 * s * (pageRatio y).re := by
  have h := Manifold3.UnknotSurgery.norm_sq_eq y
  rw [hy, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
  rw [mixScale, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, pageRatio]
  linear_combination (1 + s ^ 2) * (-h)

/-- The mixed point is not the origin. -/
theorem mixScale_pos (hs : |s| < 1) (hy : ‖y‖ = 1) : 0 < mixScale s y := by
  rw [mixScale_eq hy]
  have h1 := (Complex.abs_re_le_norm (pageRatio y)).trans (norm_pageRatio_le hy)
  have h2 : |4 * s * (pageRatio y).re| ≤ 2 * |s| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [abs_nonneg s]
  have h3 := abs_le.1 h2
  nlinarith [sq_abs s, mul_pos (sub_pos.2 hs) (sub_pos.2 hs)]

/-- The phase of the push has modulus one. -/
theorem norm_pushPhase (hs : |s| < 1) (hy : ‖y‖ = 1) : ‖pushPhase s y‖ = 1 := by
  have h : 1 + 2 * (s : ℂ) * pageRatio y ≠ 0 := fun e => by
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_right e)
    rw [norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    norm_num at h1
    nlinarith [norm_pageRatio_le hy, abs_nonneg s]
  rw [pushPhase, norm_pow, Complex.norm_conj, norm_phase h, one_pow]

/-- Mixing gives unit vectors. -/
theorem norm_mixVec (hs : |s| < 1) (hy : ‖y‖ = 1) : ‖mixVec s y‖ = 1 := by
  have h := mixScale_pos hs hy
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Manifold3.UnknotSurgery.norm_sq_eq, mixVec,
    zCoord_ofCoords, wCoord_ofCoords, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le, ← mul_add, ← mixScale,
    inv_mul_cancel₀ h.ne', one_pow]

/-- A phase keeps unit vectors. -/
theorem norm_scaleVec {c : ℂ} (hc : ‖c‖ = 1) (y : E4) : ‖scaleVec c y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Manifold3.UnknotSurgery.norm_sq_eq,
    Manifold3.UnknotSurgery.norm_sq_eq, scaleVec, zCoord_ofCoords, wCoord_ofCoords, norm_mul,
    norm_mul, hc, one_mul, one_mul]

/-- A phase keeps the ratio. -/
theorem pageRatio_scaleVec {c : ℂ} (hc : ‖c‖ = 1) (y : E4) :
    pageRatio (scaleVec c y) = pageRatio y := by
  rw [pageRatio, scaleVec, zCoord_ofCoords, wCoord_ofCoords, map_mul, mul_mul_mul_comm,
    Complex.mul_conj', hc, Complex.ofReal_one, one_pow, one_mul, pageRatio]

/-- Mixing commutes with phases. -/
theorem mixVec_scaleVec {c : ℂ} (hc : ‖c‖ = 1) (y : E4) :
    mixVec s (scaleVec c y) = scaleVec c (mixVec s y) := by
  have h : mixScale s (scaleVec c y) = mixScale s y := by
    simp only [mixScale, scaleVec, zCoord_ofCoords, wCoord_ofCoords]
    rw [mul_left_comm, ← mul_add, mul_left_comm (s : ℂ), ← mul_add, norm_mul, norm_mul, hc,
      one_mul, one_mul]
  rw [mixVec, h, mixVec, scaleVec, scaleVec, zCoord_ofCoords, wCoord_ofCoords, zCoord_ofCoords,
    wCoord_ofCoords]
  congr 1 <;> ring

/-- Mixing with the opposite parameter undoes mixing. -/
theorem mixVec_neg_mixVec (hs : |s| < 1) (hy : ‖y‖ = 1) : mixVec (-s) (mixVec s y) = y := by
  have h := mixScale_pos hs hy
  set a : ℝ := (√(mixScale s y))⁻¹
  have ha : 0 < a := inv_pos.2 (Real.sqrt_pos.2 h)
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have e₁ : zCoord (mixVec s y) + ((-s : ℝ) : ℂ) * wCoord (mixVec s y) =
      ((a * (1 - s ^ 2) : ℝ) : ℂ) * zCoord y := by
    simp only [mixVec, zCoord_ofCoords, wCoord_ofCoords, a]; push_cast; ring
  have e₂ : wCoord (mixVec s y) + ((-s : ℝ) : ℂ) * zCoord (mixVec s y) =
      ((a * (1 - s ^ 2) : ℝ) : ℂ) * wCoord y := by
    simp only [mixVec, zCoord_ofCoords, wCoord_ofCoords, a]; push_cast; ring
  have hsc : mixScale (-s) (mixVec s y) = (a * (1 - s ^ 2)) ^ 2 := by
    rw [mixScale, e₁, e₂, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add,
      ← Manifold3.UnknotSurgery.norm_sq_eq, hy, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      one_pow, mul_one]
  rw [mixVec, e₁, e₂, hsc, Real.sqrt_sq (mul_pos ha hs2).le, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (mul_pos ha hs2).ne', Complex.ofReal_one, one_mul,
    one_mul, ofCoords_zCoord_wCoord]

/-- The push keeps unit vectors. -/
theorem norm_pushVec (hs : |s| < 1) (hy : ‖y‖ = 1) : ‖pushVec s y‖ = 1 := by
  rw [pushVec, norm_scaleVec (norm_pushPhase hs hy), norm_mixVec hs hy]

/-- The inverse keeps unit vectors. -/
theorem norm_pullVec (hs : |s| < 1) (hy : ‖y‖ = 1) : ‖pullVec s y‖ = 1 := by
  have h : |(-s)| < 1 := by rwa [abs_neg]
  rw [pullVec, norm_scaleVec (by rw [Complex.norm_conj, norm_pushPhase hs (norm_mixVec h hy)]),
    norm_mixVec h hy]

/-- Phases compose. -/
theorem scaleVec_scaleVec (c d : ℂ) (y : E4) : scaleVec c (scaleVec d y) = scaleVec (c * d) y := by
  simp only [scaleVec, zCoord_ofCoords, wCoord_ofCoords, mul_assoc]

/-- The trivial phase. -/
theorem scaleVec_one (y : E4) : scaleVec 1 y = y := by
  rw [scaleVec, one_mul, one_mul, ofCoords_zCoord_wCoord]

/-- The phase of the push is invariant under phases. -/
theorem pushPhase_scaleVec {c : ℂ} (hc : ‖c‖ = 1) (y : E4) :
    pushPhase s (scaleVec c y) = pushPhase s y := by
  rw [pushPhase, pageRatio_scaleVec hc, pushPhase]

/-- The inverse undoes the push. -/
theorem pullVec_pushVec (hs : |s| < 1) (hy : ‖y‖ = 1) : pullVec s (pushVec s y) = y := by
  have hc := norm_pushPhase hs hy
  rw [pullVec, pushVec, mixVec_scaleVec hc, mixVec_neg_mixVec hs hy, pushPhase_scaleVec hc,
    scaleVec_scaleVec, mul_comm, Complex.mul_conj', hc, Complex.ofReal_one, one_pow, scaleVec_one]

/-- The push undoes the inverse. -/
theorem pushVec_pullVec (hs : |s| < 1) (hy : ‖y‖ = 1) : pushVec s (pullVec s y) = y := by
  have h : |(-s)| < 1 := by rwa [abs_neg]
  have hx := norm_mixVec h hy
  have hc : ‖conj (pushPhase s (mixVec (-s) y))‖ = 1 := by
    rw [Complex.norm_conj, norm_pushPhase hs hx]
  have hxy : mixVec s (mixVec (-s) y) = y := by simpa using mixVec_neg_mixVec h hy
  rw [pushVec, pullVec, pushPhase_scaleVec hc, mixVec_scaleVec hc, hxy, scaleVec_scaleVec,
    Complex.mul_conj', norm_pushPhase hs hx, Complex.ofReal_one, one_pow, scaleVec_one]

/-- The ratio of a pushed point. -/
theorem pageRatio_pushVec (hs : |s| < 1) (hy : ‖y‖ = 1) :
    pageRatio (pushVec s y) =
      ((mixScale s y)⁻¹ : ℝ) * (pageRatio y + s + (s : ℂ) ^ 2 * conj (pageRatio y)) := by
  have h := mixScale_pos hs hy
  have hn := Manifold3.UnknotSurgery.norm_sq_eq y
  rw [hy, one_pow] at hn
  have hone : wCoord y * conj (wCoord y) + zCoord y * conj (zCoord y) = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, add_comm, ← hn, Complex.ofReal_one]
  have ha : ((√(mixScale s y))⁻¹ : ℝ) * (√(mixScale s y))⁻¹ = (mixScale s y)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h.le]
  rw [pushVec, pageRatio_scaleVec (norm_pushPhase hs hy), pageRatio, mixVec, zCoord_ofCoords,
    wCoord_ofCoords, ← ha, Complex.ofReal_mul]
  simp only [map_mul, map_add, Complex.conj_ofReal, pageRatio, Complex.conj_conj]
  linear_combination
    ((((√(mixScale s y))⁻¹ : ℝ) : ℂ) * (((√(mixScale s y))⁻¹ : ℝ) : ℂ) * (s : ℂ)) * hone

/-- The push keeps the circle `g = -1/2` and its complement. -/
theorem pageRatio_pushVec_eq_iff (hs : |s| < 1) (hy : ‖y‖ = 1) :
    pageRatio (pushVec s y) = -1 / 2 ↔ pageRatio y = -1 / 2 := by
  have h := mixScale_pos hs hy
  have e := mixScale_eq (s := s) hy
  rw [pageRatio_pushVec hs hy, Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀
    (Complex.ofReal_ne_zero.2 h.ne'), e]
  simp only [Complex.ext_iff, sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hs2 : 0 < 1 - s * s := by nlinarith [sq_abs s, abs_nonneg s]
  have hs1 : 0 < (1 + s) ^ 2 := by
    nlinarith [(abs_lt.1 hs).1]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨mul_left_cancel₀ hs1.ne' (by linear_combination hre),
      mul_left_cancel₀ hs2.ne' (by linear_combination him)⟩
  · rintro ⟨hre, him⟩
    rw [hre, him]
    constructor <;> ring

/-- The phase is multiplicative. -/
theorem phase_mul (a b : ℂ) : phase (a * b) = phase a * phase b := by
  simp [phase, mul_div_mul_comm]

/-- The push keeps the equations of the knot. -/
theorem pushVec_knot_iff (hs : |s| < 1) (hy : ‖y‖ = 1) :
    (‖zCoord (pushVec s y)‖ = ‖wCoord (pushVec s y)‖ ∧
        phase (zCoord (pushVec s y)) ^ 4 = phase (wCoord (pushVec s y)) ^ 3) ↔
      (‖zCoord y‖ = ‖wCoord y‖ ∧ phase (zCoord y) ^ 4 = phase (wCoord y) ^ 3) := by
  have h := mixScale_pos hs hy
  set z := zCoord y
  set w := wCoord y
  set a : ℝ := (√(mixScale s y))⁻¹
  have ha : 0 < a := inv_pos.2 (Real.sqrt_pos.2 h)
  set c := pushPhase s y with hc_def
  have hc : ‖c‖ = 1 := norm_pushPhase hs hy
  have hzc : zCoord (pushVec s y) = (a : ℂ) * (c * (z + s * w)) := by
    simp only [pushVec, scaleVec, mixVec, zCoord_ofCoords, a, c, z, w]; ring
  have hwc : wCoord (pushVec s y) = (a : ℂ) * (c * (w + s * z)) := by
    simp only [pushVec, scaleVec, mixVec, wCoord_ofCoords, a, c, z, w]; ring
  rw [hzc, hwc, norm_mul, norm_mul, norm_mul, norm_mul, hc, one_mul, one_mul,
    mul_right_inj' (by simpa using ha.ne'), phase_real_mul ha, phase_real_mul ha,
    phase_mul, phase_mul, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg w)]
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have heq : ‖z + s * w‖ ^ 2 - ‖w + s * z‖ ^ 2 = (1 - s ^ 2) * (‖z‖ ^ 2 - ‖w‖ ^ 2) := by
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have hiff : ‖z + s * w‖ ^ 2 = ‖w + s * z‖ ^ 2 ↔ ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← sub_eq_zero, heq, mul_eq_zero, or_iff_right hs2.ne', sub_eq_zero]
  rw [hiff]
  refine and_congr_right fun hn => ?_
  -- on the torus
  have hsum : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    rw [← Manifold3.UnknotSurgery.norm_sq_eq, hy, one_pow]
  have hzz : z * conj z = 1 / 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, show ‖z‖ ^ 2 = 1 / 2 by linarith]
    norm_num
  have hww : w * conj w = 1 / 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, show ‖w‖ ^ 2 = 1 / 2 by linarith]
    norm_num
  set u : ℂ := 1 + 2 * s * pageRatio y
  have hz1 : z + s * w = z * u := by
    simp only [u, pageRatio]; linear_combination (-2 * (s : ℂ) * w) * hzz
  have hw1 : w + s * z = w * conj u := by
    simp only [u, pageRatio, map_add, map_mul, map_one, Complex.conj_conj, Complex.conj_ofReal,
      map_ofNat]
    linear_combination (-2 * (s : ℂ) * z) * hww
  have hu : phase u ≠ 0 ∧ phase u * conj (phase u) = 1 := by
    have h1 : ‖phase u‖ = 1 := by
      have h2 := hc
      rw [hc_def, pushPhase, norm_pow, Complex.norm_conj] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2
    exact ⟨norm_ne_zero_iff.1 (by rw [h1]; norm_num),
      by rw [Complex.mul_conj', h1]; norm_num⟩
  have hcp : phase c = conj (phase u) ^ 7 := by
    unfold phase at hc ⊢
    rw [hc, Complex.ofReal_one, div_one]
    rfl
  rw [hz1, hw1, phase_mul, phase_mul, hcp,
    show phase (conj u) = conj (phase u) by simp [phase]]
  have e : (conj (phase u) ^ 7 * (phase z * phase u)) ^ 4 =
      conj (phase u) ^ 24 * phase z ^ 4 := by
    linear_combination (conj (phase u) ^ 24 * phase z ^ 4 *
      ((conj (phase u) * phase u) ^ 3 + (conj (phase u) * phase u) ^ 2 +
        conj (phase u) * phase u + 1)) * hu.2
  have hne : conj (phase u) ^ 24 ≠ 0 := pow_ne_zero _ (by simpa using hu.1)
  rw [e, show (conj (phase u) ^ 7 * (phase w * conj (phase u))) ^ 3 =
    conj (phase u) ^ 24 * phase w ^ 3 by ring, mul_right_inj' hne]

/-- A point whose ratio has real part above `-s / (1 + s²)` where it is real is pushed into the
slit plane. -/
theorem mem_slitPlane_of_gt (hs : |s| < 1) (hy : ‖y‖ = 1)
    (h : (pageRatio y).im ≠ 0 ∨ -s / (1 + s ^ 2) < (pageRatio y).re) :
    pageRatio (pushVec s y) ∈ Complex.slitPlane := by
  have hN := mixScale_pos hs hy
  rw [pageRatio_pushVec hs hy, Complex.mem_slitPlane_iff]
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, mul_zero,
    sub_zero, add_zero]
  rcases h with h | h
  · refine Or.inr (mul_ne_zero (inv_ne_zero hN.ne') ?_)
    have hs2 : 1 - s * s ≠ 0 := by nlinarith [sq_abs s, abs_nonneg s]
    have := mul_ne_zero hs2 h
    contrapose! this
    linarith
  · refine Or.inl (mul_pos (inv_pos.2 hN) ?_)
    rw [div_lt_iff₀ (by positivity)] at h
    nlinarith

/-- Mixing depends smoothly on the parameter and the point. -/
theorem contDiffAt_mixVec (hs : |s| < 1) (hy : ‖y‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E4 => mixVec p.1 p.2) (s, y) := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × E4 => zCoord p.2 := contDiff_zCoord.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun p : ℝ × E4 => wCoord p.2 := contDiff_wCoord.comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun p : ℝ × E4 => (p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hsc : ContDiff ℝ ∞ fun p : ℝ × E4 => mixScale p.1 p.2 :=
    ((hz.add (hr.mul hw)).norm_sq ℝ).add ((hw.add (hr.mul hz)).norm_sq ℝ)
  have hm : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => (((√(mixScale p.1 p.2))⁻¹ : ℝ) : ℂ)) (s, y) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (s, y)
      ((hsc.contDiffAt.sqrt (mixScale_pos hs hy).ne').inv
        (Real.sqrt_pos.2 (mixScale_pos hs hy)).ne')
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp (s, y) (hm.mul (hz.add (hr.mul hw)).contDiffAt)
  · exact Complex.imCLM.contDiff.contDiffAt.comp (s, y) (hm.mul (hz.add (hr.mul hw)).contDiffAt)
  · exact Complex.reCLM.contDiff.contDiffAt.comp (s, y) (hm.mul (hw.add (hr.mul hz)).contDiffAt)
  · exact Complex.imCLM.contDiff.contDiffAt.comp (s, y) (hm.mul (hw.add (hr.mul hz)).contDiffAt)

/-- The phase of the push depends smoothly on the parameter and the point. -/
theorem contDiffAt_pushPhase (hs : |s| < 1) (hy : ‖y‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E4 => pushPhase p.1 p.2) (s, y) := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × E4 => 1 + 2 * (p.1 : ℂ) * pageRatio p.2 :=
    contDiff_const.add ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul
      ((contDiff_wCoord.comp contDiff_snd).mul
        (Complex.conjCLE.contDiff.comp (contDiff_zCoord.comp contDiff_snd))))
  have h0 : 1 + 2 * (s : ℂ) * pageRatio y ≠ 0 := fun e => by
    have h1 := norm_pushPhase hs hy
    simp [pushPhase, phase, e] at h1
  exact (Complex.conjCLE.contDiff.contDiffAt.comp (s, y)
    (ContDiffAt.comp (g := phase) (s, y) (contDiffAt_phase h0) hu.contDiffAt)).pow 7

/-- Multiplying a point by a phase depends smoothly on both. -/
theorem contDiffAt_scaleVec {p : ℝ × E4} {c : ℝ × E4 → ℂ} {f : ℝ × E4 → E4}
    (hc : ContDiffAt ℝ ∞ c p) (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q => scaleVec (c q) (f q)) p := by
  have h₁ := hc.mul (ContDiffAt.comp (g := zCoord) p contDiff_zCoord.contDiffAt hf)
  have h₂ := hc.mul (ContDiffAt.comp (g := wCoord) p contDiff_wCoord.contDiffAt hf)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p h₁
  · exact Complex.imCLM.contDiff.contDiffAt.comp p h₁
  · exact Complex.reCLM.contDiff.contDiffAt.comp p h₂
  · exact Complex.imCLM.contDiff.contDiffAt.comp p h₂

/-- The push depends smoothly on the parameter and the point. -/
theorem contDiffAt_pushVec (hs : |s| < 1) (hy : ‖y‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E4 => pushVec p.1 p.2) (s, y) :=
  contDiffAt_scaleVec (contDiffAt_pushPhase hs hy) (contDiffAt_mixVec hs hy)

/-- The inverse of the push depends smoothly on the parameter and the point. -/
theorem contDiffAt_pullVec (hs : |s| < 1) (hy : ‖y‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E4 => pullVec p.1 p.2) (s, y) := by
  have h : |(-s)| < 1 := by rwa [abs_neg]
  have hm : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => mixVec (-p.1) p.2) (s, y) :=
    ContDiffAt.comp (f := fun p : ℝ × E4 => (-p.1, p.2))
      (g := fun p : ℝ × E4 => mixVec p.1 p.2) (s, y) (contDiffAt_mixVec h hy)
      (contDiffAt_fst.neg.prodMk contDiffAt_snd)
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => pushPhase p.1 (mixVec (-p.1) p.2)) (s, y) :=
    ContDiffAt.comp (f := fun p : ℝ × E4 => (p.1, mixVec (-p.1) p.2))
      (g := fun p : ℝ × E4 => pushPhase p.1 p.2) (s, y)
      (contDiffAt_pushPhase hs (norm_mixVec h hy)) (contDiffAt_fst.prodMk hm)
  have hc' : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => conj (pushPhase p.1 (mixVec (-p.1) p.2))) (s, y) :=
    ContDiffAt.comp (f := fun p : ℝ × E4 => pushPhase p.1 (mixVec (-p.1) p.2))
      (g := fun c : ℂ => conj c) (s, y) Complex.conjCLE.contDiff.contDiffAt hc
  simp only [pullVec]
  exact contDiffAt_scaleVec hc' hm

end ConjectureProofs.DAHA

end
