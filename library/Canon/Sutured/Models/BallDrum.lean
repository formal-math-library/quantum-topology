/-
Smooth coordinates that present the ball with one suture as a drum.
-/
import Canon.Sutured.Models.BallExample

/-!
# The ball as a drum, smoothly off two circles

The map `(u, t) ↦ (u, t √(2 - |u|²)) / √(1 + t²)` carries the drum `D² × [-1, 1]` onto the closed
ball, its top and bottom onto the two caps and its side onto the band by `band`.  Its inverse is
given by square roots and is smooth at all points of the ball but those of the two circles on
which the caps meet the band.

## Main definitions

* `Sutured.Test.drumPoint`: the map of the drum.
* `Sutured.Test.drumCoord`: its inverse.
-/

namespace Sutured.Test

open scoped ContDiff
open Manifold

noncomputable section

/-- Three-space, in which the drum coordinates are computed. -/
abbrev Space : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The squared distance from the vertical axis. -/
def drumRadiusSq (v : Space) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- The discriminant of the equation for the squared height. -/
def drumDisc (v : Space) : ℝ :=
  (2 - drumRadiusSq v - v 2 ^ 2) ^ 2 - 4 * drumRadiusSq v * v 2 ^ 2

/-- The denominator in the height. -/
def drumDen (v : Space) : ℝ := 2 - drumRadiusSq v - v 2 ^ 2 + Real.sqrt (drumDisc v)

/-- The height in the drum. -/
def drumHeight (v : Space) : ℝ := v 2 * Real.sqrt 2 / Real.sqrt (drumDen v)

/-- The horizontal coordinate in the drum. -/
def drumBase (v : Space) : ℂ :=
  (Real.sqrt (1 + drumHeight v ^ 2) : ℂ) * ⟨v 0, v 1⟩

/-- The two coordinates in the drum. -/
def drumCoord (v : Space) : ℂ × ℝ := (drumBase v, drumHeight v)

/-- The point of the ball with the given drum coordinates. -/
def drumPoint (p : ℂ × ℝ) : Space :=
  (Real.sqrt (1 + p.2 ^ 2))⁻¹ • !₂[p.1.re, p.1.im, p.2 * Real.sqrt (2 - ‖p.1‖ ^ 2)]

theorem drumRadiusSq_nonneg (v : Space) : 0 ≤ drumRadiusSq v := by unfold drumRadiusSq; positivity

theorem drumRadiusSq_add_sq (v : Space) : drumRadiusSq v + v 2 ^ 2 = ‖v‖ ^ 2 := by
  have := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) v
  simpa [drumRadiusSq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using this.symm

theorem drumRadiusSq_add_sq_le {v : Space} (hv : ‖v‖ ≤ 1) : drumRadiusSq v + v 2 ^ 2 ≤ 1 := by
  rw [drumRadiusSq_add_sq]; exact pow_le_one₀ (norm_nonneg _) hv

theorem drumDisc_nonneg {v : Space} (hv : ‖v‖ ≤ 1) : 0 ≤ drumDisc v := by
  have := drumRadiusSq_add_sq_le hv
  have := drumRadiusSq_nonneg v
  have := sq_nonneg (v 2)
  unfold drumDisc
  nlinarith [sq_nonneg (drumRadiusSq v - v 2 ^ 2)]

theorem one_le_drumDen {v : Space} (hv : ‖v‖ ≤ 1) : 1 ≤ drumDen v := by
  have := drumRadiusSq_add_sq_le hv
  have := Real.sqrt_nonneg (drumDisc v)
  unfold drumDen
  linarith

theorem drumDen_pos {v : Space} (hv : ‖v‖ ≤ 1) : 0 < drumDen v :=
  lt_of_lt_of_le one_pos (one_le_drumDen hv)

theorem two_mul_le_drumDen {v : Space} (hv : ‖v‖ ≤ 1) {x : ℝ}
    (hx : x = drumRadiusSq v ∨ x = v 2 ^ 2) : 2 * x ≤ drumDen v := by
  have hs := drumRadiusSq_add_sq_le hv
  have hp := drumRadiusSq_nonneg v
  have hq := sq_nonneg (v 2)
  have hd := Real.sq_sqrt (drumDisc_nonneg hv)
  have hn := Real.sqrt_nonneg (drumDisc v)
  unfold drumDisc at hd
  by_contra h
  unfold drumDen drumDisc at h
  unfold drumDisc at hn
  rcases hx with rfl | rfl <;> nlinarith [not_le.1 h]

theorem drumHeight_sq {v : Space} (hv : ‖v‖ ≤ 1) :
    drumHeight v ^ 2 * drumDen v = 2 * v 2 ^ 2 := by
  rw [drumHeight, div_pow, mul_pow, Real.sq_sqrt (drumDen_pos hv).le, Real.sq_sqrt (by norm_num),
    div_mul_cancel₀ _ (drumDen_pos hv).ne']
  ring

theorem abs_drumHeight_le {v : Space} (hv : ‖v‖ ≤ 1) : |drumHeight v| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have := drumHeight_sq hv
  have := two_mul_le_drumDen hv (Or.inr rfl)
  nlinarith [drumDen_pos hv]

/-- The equation of which the squared height is the smaller root. -/
theorem drum_equation {v : Space} (hQ : 0 < drumDen v) (hD : 0 ≤ drumDisc v) :
    drumRadiusSq v * (drumHeight v ^ 2) ^ 2 + (v 2 ^ 2 + drumRadiusSq v - 2) * drumHeight v ^ 2 +
      v 2 ^ 2
      = 0 := by
  have hs : drumHeight v ^ 2 = 2 * v 2 ^ 2 / drumDen v := by
    rw [drumHeight, div_pow, mul_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt (by norm_num)]
    ring
  have h := Real.sq_sqrt hD
  rw [hs]
  field_simp
  unfold drumDen
  unfold drumDisc at h ⊢
  linear_combination v 2 ^ 2 * h

theorem norm_drumBase_sq (v : Space) :
    ‖drumBase v‖ ^ 2 = (1 + drumHeight v ^ 2) * drumRadiusSq v := by
  rw [drumBase, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_mk, drumRadiusSq]
  ring

theorem norm_drumBase_le {v : Space} (hv : ‖v‖ ≤ 1) : ‖drumBase v‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_drumBase_sq]
  have h1 := drumHeight_sq hv
  have h2 := two_mul_le_drumDen hv (Or.inl rfl)
  have h3 := drumRadiusSq_add_sq_le hv
  have h4 : drumRadiusSq v * drumHeight v ^ 2 ≤ v 2 ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (drumDen_pos hv)
    rw [mul_assoc, h1]
    nlinarith [sq_nonneg (v 2)]
  linarith

theorem drumPoint_drumCoord {v : Space} (hv : ‖v‖ ≤ 1) : drumPoint (drumCoord v) = v := by
  have hQ := drumDen_pos hv
  set k := Real.sqrt 2 / Real.sqrt (drumDen v)
  have hk : drumHeight v = v 2 * k := by simp [drumHeight, k, mul_div_assoc]
  have hR : 0 ≤ 2 - ‖drumBase v‖ ^ 2 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_drumBase_le hv)
    linarith
  have hpos : 0 < Real.sqrt (1 + drumHeight v ^ 2) := by positivity
  have h2 : drumHeight v * Real.sqrt (2 - ‖drumBase v‖ ^ 2) =
      v 2 * Real.sqrt (1 + drumHeight v ^ 2) := by
    rcases eq_or_ne (v 2) 0 with h0 | h0
    · simp [hk, h0]
    · rw [hk, mul_assoc, ← hk]
      congr 1
      have hk0 : 0 ≤ k := by positivity
      rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hR,
        Real.sq_sqrt (by positivity), norm_drumBase_sq]
      have e := drum_equation hQ (drumDisc_nonneg hv)
      rw [hk] at e ⊢
      refine mul_left_cancel₀ (pow_ne_zero 2 h0) ?_
      linear_combination -e
  ext i
  fin_cases i
  · simp [drumPoint, drumCoord, drumBase]; field_simp
  · simp [drumPoint, drumCoord, drumBase]; field_simp
  · simp [drumPoint, drumCoord, h2]; field_simp

theorem norm_sq_drumPoint {p : ℂ × ℝ} (hu : ‖p.1‖ ^ 2 ≤ 2) :
    ‖drumPoint p‖ ^ 2 = (‖p.1‖ ^ 2 + p.2 ^ 2 * (2 - ‖p.1‖ ^ 2)) / (1 + p.2 ^ 2) := by
  rw [← drumRadiusSq_add_sq]
  simp only [drumRadiusSq, drumPoint, PiLp.smul_apply, smul_eq_mul]
  have hR := Real.sq_sqrt (sub_nonneg.2 hu)
  simp [mul_pow, Real.sq_sqrt (show 0 ≤ 1 + p.2 ^ 2 by positivity)]
  rw [hR, Complex.sq_norm, Complex.normSq_apply]
  field_simp

theorem norm_drumPoint_le {p : ℂ × ℝ} (hu : ‖p.1‖ ≤ 1) (ht : |p.2| ≤ 1) :
    ‖drumPoint p‖ ≤ 1 := by
  have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) hu
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_drumPoint (by linarith),
    div_le_one (by positivity)]
  nlinarith [(sq_le_one_iff_abs_le_one p.2).2 ht]

theorem drumCoord_drumPoint {p : ℂ × ℝ} (hu : ‖p.1‖ ≤ 1) (ht : |p.2| ≤ 1) :
    drumCoord (drumPoint p) = p := by
  obtain ⟨u, t⟩ := p
  have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) hu
  have h2 := (sq_le_one_iff_abs_le_one t).2 ht
  set r := ‖u‖ ^ 2 with hr
  have hS : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hp : drumRadiusSq (drumPoint (u, t)) = r / (1 + t ^ 2) := by
    simp [drumRadiusSq, drumPoint, hr, mul_pow, hS, Complex.sq_norm, Complex.normSq_apply]
    field_simp
  have hq : (drumPoint (u, t)) 2 ^ 2 = t ^ 2 * (2 - r) / (1 + t ^ 2) := by
    have : 0 ≤ 2 - r := by linarith
    simp [drumPoint, ← hr, mul_pow, hS, Real.sq_sqrt this]
    field_simp
  have hden : drumDen (drumPoint (u, t)) = 2 * (2 - r) / (1 + t ^ 2) := by
    have hd : drumDisc (drumPoint (u, t)) = (((2 - r) - r * t ^ 2) / (1 + t ^ 2)) ^ 2 := by
      rw [drumDisc, hp, hq]
      field_simp
      ring
    have : 0 ≤ ((2 - r) - r * t ^ 2) / (1 + t ^ 2) := by
      have : r * t ^ 2 ≤ 1 := mul_le_one₀ h1 (sq_nonneg t) h2
      exact div_nonneg (by linarith) (by positivity)
    rw [drumDen, hd, Real.sqrt_sq this, hp, hq]
    field_simp
    ring
  have hh : drumHeight (drumPoint (u, t)) = t := by
    have hr2 : 0 < 2 - r := by linarith
    rw [drumHeight, hden, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num) (2 - r)]
    have : (drumPoint (u, t)) 2 = t * Real.sqrt (2 - r) / Real.sqrt (1 + t ^ 2) := by
      simp [drumPoint, ← hr, div_eq_inv_mul]
    rw [this]
    field_simp
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  refine Prod.ext ?_ hh
  apply Complex.ext <;> simp [drumCoord, drumBase, hh] <;> simp [drumPoint] <;> field_simp

theorem drumPoint_of_norm_eq_one {u : Circle} {t : ℝ} :
    drumPoint ((u : ℂ), t) = bandPoint (u, t) := by
  simp [drumPoint, bandPoint, Circle.norm_coe]
  norm_num

theorem drumDisc_eq_zero_iff {v : Space} (hv : ‖v‖ ≤ 1) :
    drumDisc v = 0 ↔ drumRadiusSq v = 1 / 2 ∧ v 2 ^ 2 = 1 / 2 := by
  have hs := drumRadiusSq_add_sq_le hv
  have hp := drumRadiusSq_nonneg v
  have hq := sq_nonneg (v 2)
  unfold drumDisc
  constructor
  · intro h
    have hA : (2 - drumRadiusSq v - v 2 ^ 2) ^ 2 = 1 := by
      nlinarith [sq_nonneg (drumRadiusSq v - v 2 ^ 2)]
    have h1 : drumRadiusSq v + v 2 ^ 2 = 1 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (drumRadiusSq v - v 2 ^ 2)]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    norm_num

theorem drumHeight_eq_iff_mem_cap {σ : ℝ} (hσ : σ ^ 2 = 1) (x : ClosedBall 3) :
    drumHeight x.val = σ ↔ x ∈ cap σ := by
  have hv := x.norm_val_le
  have hQ := drumDen_pos hv
  constructor
  · intro h
    have hb := norm_drumBase_le hv
    have hb2 := pow_le_one₀ (n := 2) (norm_nonneg _) hb
    have e := drumPoint_drumCoord hv
    have hn : ‖x.val‖ ^ 2 = 1 := by
      rw [← e, norm_sq_drumPoint (by simpa [drumCoord] using hb2.trans one_le_two)]
      simp [drumCoord, h, hσ]
      norm_num
    refine ⟨(sq_eq_one_iff.1 hn).resolve_right (fun h' => by linarith [norm_nonneg x.val]), ?_⟩
    rw [← e]
    simp [drumPoint, drumCoord, h, hσ, one_add_one_eq_two]
    rw [show σ * ((Real.sqrt 2)⁻¹ * (σ * Real.sqrt (2 - ‖drumBase x.val‖ ^ 2))) =
      σ ^ 2 * ((Real.sqrt 2)⁻¹ * Real.sqrt (2 - ‖drumBase x.val‖ ^ 2)) by ring, hσ, one_mul]
    calc (Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_le_sqrt.2 (by linarith)) (by positivity)
  · intro h
    have hs := drumRadiusSq_add_sq x.val
    rw [h.1, one_pow] at hs
    have hp : drumRadiusSq x.val ≤ 1 / 2 := half_le_sq_of_mem_cap hσ h
    have hd : drumDisc x.val = (x.val 2 ^ 2 - drumRadiusSq x.val) ^ 2 := by
      rw [drumDisc, show 2 - drumRadiusSq x.val - x.val 2 ^ 2 = drumRadiusSq x.val + x.val 2 ^ 2
        by linarith]
      ring
    have hden : drumDen x.val = 2 * x.val 2 ^ 2 := by
      rw [drumDen, hd, Real.sqrt_sq (by linarith)]; linarith
    have hc : 0 < σ * x.val 2 := lt_of_lt_of_le (by positivity) h.2
    rw [drumHeight, hden, Real.sqrt_mul (by norm_num) (x.val 2 ^ 2), Real.sqrt_sq_eq_abs]
    have habs : |x.val 2| = σ * x.val 2 := by
      rcases sq_eq_one_iff.1 hσ with rfl | rfl
      · rw [one_mul] at hc ⊢; exact abs_of_pos hc
      · rw [neg_one_mul] at hc ⊢; exact abs_of_neg (by linarith)
    have : σ ≠ 0 := fun h0 => by simp [h0] at hσ
    have : x.val 2 ≠ 0 := fun h0 => by simp [h0] at hc
    rw [habs]
    field_simp
    linear_combination -hσ

theorem contDiffAt_axisSq (v : Space) : ContDiffAt ℝ ∞ drumRadiusSq v := by
  unfold drumRadiusSq; fun_prop

theorem contDiffAt_drumDen {v : Space} (hD : 0 < drumDisc v) : ContDiffAt ℝ ∞ drumDen v := by
  have hd : ContDiffAt ℝ ∞ drumDisc v := by
    unfold drumDisc drumRadiusSq; fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun w : Space => w 2) v := by fun_prop
  exact ((contDiffAt_const.sub (contDiffAt_axisSq v)).sub (h2.pow 2)).add (hd.sqrt hD.ne')

theorem contDiffAt_drumHeight {v : Space} (hD : 0 < drumDisc v) (hQ : 0 < drumDen v) :
    ContDiffAt ℝ ∞ drumHeight v := by
  have h2 : ContDiffAt ℝ ∞ (fun w : Space => w 2) v := by fun_prop
  exact (h2.mul contDiffAt_const).div ((contDiffAt_drumDen hD).sqrt hQ.ne')
    (Real.sqrt_pos.2 hQ).ne'

theorem contDiffAt_drumCoord {v : Space} (hD : 0 < drumDisc v) (hQ : 0 < drumDen v) :
    ContDiffAt ℝ ∞ drumCoord v := by
  have ht := contDiffAt_drumHeight hD hQ
  have hs : ContDiffAt ℝ ∞ (fun w => (Real.sqrt (1 + drumHeight w ^ 2) : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v
      ((contDiffAt_const.add (ht.pow 2)).sqrt (by positivity))
  have hh : ContDiff ℝ ∞ fun w : Space => (⟨w 0, w 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun w : Space => (w
        0, w 1))
  exact (hs.mul hh.contDiffAt).prodMk ht

theorem contDiffAt_drumPoint {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 < 2) :
    ContDiffAt ℝ ∞ drumPoint p := by
  have hs : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => Real.sqrt (2 - ‖q.1‖ ^ 2)) p :=
    (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_fst)).sqrt
      (by simp only [Function.comp_apply]; linarith)
  refine ContDiffAt.smul (f := fun q : ℂ × ℝ => (Real.sqrt (1 + q.2 ^ 2))⁻¹)
    (g := fun q : ℂ × ℝ => (!₂[q.1.re, q.1.im, q.2 * Real.sqrt (2 - ‖q.1‖ ^ 2)] : Space)) ?_ ?_
  · exact ((contDiffAt_const.add (contDiffAt_snd.pow 2)).sqrt (by positivity)).inv
      (by positivity)
  · rw [contDiffAt_piLp]
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_fst
    · exact Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_fst
    · exact contDiffAt_snd.mul hs

theorem continuous_drumCoord : Continuous fun x : ClosedBall 3 => drumCoord x.val := by
  have hc : ∀ i, Continuous fun x : ClosedBall 3 => x.val i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp ClosedBall.continuous_val
  have hp : Continuous fun x : ClosedBall 3 => drumRadiusSq x.val := ((hc 0).pow 2).add ((hc
    1).pow 2)
  have hA : Continuous fun x : ClosedBall 3 => 2 - drumRadiusSq x.val - x.val 2 ^ 2 :=
    (continuous_const.sub hp).sub ((hc 2).pow 2)
  have hden : Continuous fun x : ClosedBall 3 => drumDen x.val :=
    hA.add ((hA.pow 2).sub ((continuous_const.mul hp).mul ((hc 2).pow 2))).sqrt
  have ht : Continuous fun x : ClosedBall 3 => drumHeight x.val :=
    ((hc 2).mul continuous_const).div₀ hden.sqrt
      fun x => (Real.sqrt_pos.2 (drumDen_pos x.norm_val_le)).ne'
  have hu : Continuous fun x : ClosedBall 3 => (⟨x.val 0, x.val 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1))
  exact ((Complex.continuous_ofReal.comp (continuous_const.add (ht.pow 2)).sqrt).mul hu).prodMk ht

end

end Sutured.Test
