import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.IntermediateValue

/-!
# A disc pushed radially onto a larger disc that touches it

With `R = 3 g + 2`, the disc of radius `R` about `(3, 0)` touches that of radius `R + 3` about the
origin from inside at the right. Seen from the centre `(3, 0)` of the smaller disc's first hole
(`(6, 0)` in the larger one) each ray meets the larger circle further out. Sliding outwards along
the rays, beyond the holes, carries the first disc onto the second; near the circles the two
factors then differ by a smooth positive ratio.

## Main definitions

* `Canon.StandardSurface.radialPush`: the push, in the coordinates of the smaller disc;
* `Canon.StandardSurface.radialRatio`: the ratio of the factors.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.StandardSurface

variable {g : ℕ}

/-- The factor of the circle of radius `3 g + 2` about the origin. -/
def rimFactor (g : ℕ) (w : ℝ × ℝ) : ℝ := (3 * (g : ℝ) + 2) ^ 2 - (w.1 ^ 2 + w.2 ^ 2)

/-- The distance from the origin. -/
def planeLength (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

/-- The square root with which a ray from `(d, 0)` meets the circle of radius `R`. -/
def rayRoot (R d : ℝ) (v : ℝ × ℝ) : ℝ := √(R ^ 2 - d ^ 2 * (v.2 / planeLength v) ^ 2)

/-- The distance between the two circles along a ray, from `(3, 0)` and from `(6, 0)`. -/
def rayGain (g : ℕ) (v : ℝ × ℝ) : ℝ :=
  rayRoot (3 * g + 5) 6 v - rayRoot (3 * g + 2) 3 v - 3 * (v.1 / planeLength v)

/-- The step of the push at a distance from the centre. -/
def pushStep (g : ℕ) (r : ℝ) : ℝ := Real.smoothTransition ((r - (3 * g - 3 / 2)) / (1 / 3))

/-- The factor by which the push stretches a vector from the centre. -/
def pushScale (g : ℕ) (v : ℝ × ℝ) : ℝ :=
  1 + pushStep g (planeLength v) * rayGain g v / planeLength v

/-- The vector from `(3, 0)`. -/
def fromCentre (w : ℝ × ℝ) : ℝ × ℝ := (w.1 - 3, w.2)

/-- The push of the smaller disc onto the larger one, translated by `3`. -/
def radialPush (g : ℕ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (6 + pushScale g (fromCentre w) * (w.1 - 3), pushScale g (fromCentre w) * w.2)

/-- The ratio of the factors of the two circles at pushed points, continued over the circle. -/
def radialRatio (g : ℕ) (w : ℝ × ℝ) : ℝ :=
  if rimFactor g w = 0 then
    1 + 2 * (rayRoot (3 * g + 5) 6 (fromCentre w) - rayRoot (3 * g + 2) 3 (fromCentre w)) /
      (planeLength (fromCentre w) + 3 * ((w.1 - 3) / planeLength (fromCentre w)) +
        rayRoot (3 * g + 2) 3 (fromCentre w))
  else rimFactor (g + 1) (radialPush g w) / rimFactor g w

/-- The square of the distance. -/
theorem sq_planeLength (v : ℝ × ℝ) : planeLength v ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The distance is not negative. -/
theorem planeLength_nonneg (v : ℝ × ℝ) : 0 ≤ planeLength v := Real.sqrt_nonneg _

/-- The two coordinates of a direction. -/
theorem direction_spec {v : ℝ × ℝ} (hv : 0 < planeLength v) :
    (v.1 / planeLength v) ^ 2 + (v.2 / planeLength v) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, ← sq_planeLength, div_self (by positivity)]

/-- A ray meets the circle. -/
theorem rayRoot_pos {R d : ℝ} (hd : 0 ≤ d) (hR : d < R) (v : ℝ × ℝ) :
    0 < R ^ 2 - d ^ 2 * (v.2 / planeLength v) ^ 2 := by
  have h : (v.2 / planeLength v) ^ 2 ≤ 1 := by
    rcases (planeLength_nonneg v).eq_or_lt with h | h
    · simp [← h]
    · nlinarith [direction_spec h, sq_nonneg (v.1 / planeLength v)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg d)]

/-- The larger circle is further out. -/
theorem rayGain_nonneg (hg : 0 < g) {v : ℝ × ℝ} (hv : 0 < planeLength v) : 0 ≤ rayGain g v := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set R : ℝ := 3 * g + 2 with hR
  set c := v.1 / planeLength v
  set s := v.2 / planeLength v
  have hcs : c ^ 2 + s ^ 2 = 1 := direction_spec hv
  have hR' : (3 * g + 5 : ℝ) = R + 3 := by rw [hR]; ring
  have hq : 0 < R ^ 2 - 3 ^ 2 * s ^ 2 := rayRoot_pos (by norm_num) (by linarith) v
  set q := √(R ^ 2 - 3 ^ 2 * s ^ 2)
  have hq2 : q ^ 2 = R ^ 2 - 3 ^ 2 * s ^ 2 := Real.sq_sqrt hq.le
  show 0 ≤ √((3 * g + 5) ^ 2 - 6 ^ 2 * s ^ 2) - q - 3 * c
  rw [sub_sub, sub_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : c * q ≤ R - 3 * s ^ 2 := by
    rcases le_or_gt (c * q) 0 with h | h
    · nlinarith [sq_nonneg c]
    · refine le_of_pow_le_pow_left₀ two_ne_zero (by nlinarith [sq_nonneg c]) ?_
      rw [mul_pow, hq2]
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (R - 3))]
  rw [hR']
  nlinarith

/-- The step is between `0` and `1`. -/
theorem pushStep_mem (g : ℕ) (r : ℝ) : 0 ≤ pushStep g r ∧ pushStep g r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Inside the holes' disc nothing is pushed. -/
theorem pushStep_eq_zero {r : ℝ} (h : r ≤ 3 * g - 3 / 2) : pushStep g r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- Near the circles the push is whole. -/
theorem pushStep_eq_one {r : ℝ} (h : 3 * g - 7 / 6 ≤ r) : pushStep g r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))

/-- The step increases. -/
theorem monotone_pushStep : Monotone (pushStep g) := fun _ _ h =>
  Real.smoothTransition.monotone (by gcongr)

/-- The push keeps or increases the distance from the centre. -/
theorem one_le_pushScale (hg : 0 < g) (v : ℝ × ℝ) : 1 ≤ pushScale g v := by
  rcases (planeLength_nonneg v).eq_or_lt with h | h
  · simp [pushScale, ← h]
  · have := mul_nonneg (pushStep_mem g (planeLength v)).1 (rayGain_nonneg hg h)
    simp only [pushScale, le_add_iff_nonneg_right]
    positivity

/-- Inside the holes' disc the push is the translation. -/
theorem radialPush_of_le {w : ℝ × ℝ} (h : planeLength (fromCentre w) ≤ 3 * g - 3 / 2) :
    radialPush g w = (w.1 + 3, w.2) := by
  simp [radialPush, pushScale, pushStep_eq_zero h]
  ring

/-- Where it is whole, the push moves the factor by the ratio. -/
theorem rimFactor_radialPush (hg : 0 < g) {w : ℝ × ℝ}
    (h : 3 * g - 7 / 6 ≤ planeLength (fromCentre w)) :
    0 < planeLength (fromCentre w) + 3 * ((w.1 - 3) / planeLength (fromCentre w)) +
        rayRoot (3 * g + 2) 3 (fromCentre w) ∧
    rimFactor (g + 1) (radialPush g w) =
      (1 + 2 * (rayRoot (3 * g + 5) 6 (fromCentre w) - rayRoot (3 * g + 2) 3 (fromCentre w)) /
        (planeLength (fromCentre w) + 3 * ((w.1 - 3) / planeLength (fromCentre w)) +
          rayRoot (3 * g + 2) 3 (fromCentre w))) * rimFactor g w := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set v := fromCentre w with hv
  set r := planeLength v
  have hr : 0 < r := by linarith
  set c := (w.1 - 3) / r with hc
  set s := w.2 / r with hs
  have hcs : c ^ 2 + s ^ 2 = 1 := direction_spec (v := v) hr
  have h1 : w.1 = 3 + r * c := by rw [hc]; field_simp; ring
  have h2 : w.2 = r * s := by rw [hs]; field_simp
  set a := rayRoot (3 * g + 2) 3 v with ha
  set b := rayRoot (3 * g + 5) 6 v with hb
  have ha2 : a ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - 3 ^ 2 * s ^ 2 :=
    Real.sq_sqrt (rayRoot_pos (by norm_num) (by linarith) v).le
  have hb2 : b ^ 2 = (3 * (g : ℝ) + 5) ^ 2 - 6 ^ 2 * s ^ 2 :=
    Real.sq_sqrt (rayRoot_pos (by norm_num) (by linarith) v).le
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha3 : 3 * |c| < a := by
    refine lt_of_pow_lt_pow_left₀ 2 ha0 ?_
    rw [mul_pow, sq_abs, ha2]
    nlinarith
  have hden : 0 < r + 3 * c + a := by linarith [neg_abs_le c]
  refine ⟨hden, ?_⟩
  have hp : radialPush g w = (6 + (r + (b - a - 3 * c)) * c, (r + (b - a - 3 * c)) * s) := by
    have e : pushScale g v = (r + (b - a - 3 * c)) / r := by
      rw [pushScale, pushStep_eq_one h, one_mul, rayGain, ← ha, ← hb, add_div, div_self hr.ne']
      rfl
    rw [radialPush, e, hc, hs]
    exact Prod.ext (by field_simp) (by field_simp)
  have e1 : rimFactor g w = (a - 3 * c - r) * (r + 3 * c + a) := by
    simp only [rimFactor, h1, h2]
    linear_combination -ha2 + (9 - r ^ 2) * hcs
  have e2 : rimFactor (g + 1) (radialPush g w) =
      (a - 3 * c - r) * (r + 3 * c + a + 2 * (b - a)) := by
    simp only [rimFactor, hp]
    push_cast
    linear_combination -hb2 + (36 - (r + (b - a - 3 * c)) ^ 2) * hcs
  rw [e1, e2]
  field_simp

/-- Off the circle and the holes' disc the distance from the centre is large. -/
theorem le_planeLength_of_rimFactor_nonpos {w : ℝ × ℝ} (h : rimFactor g w ≤ 0) :
    3 * (g : ℝ) - 1 ≤ planeLength (fromCentre w) := by
  have e : (planeLength (fromCentre w) + 3) ^ 2 - (w.1 ^ 2 + w.2 ^ 2) =
      6 * planeLength (fromCentre w) + 18 - 6 * w.1 := by
    have := sq_planeLength (fromCentre w)
    simp only [fromCentre] at this ⊢
    linear_combination this
  have h1 : w.1 - 3 ≤ planeLength (fromCentre w) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  simp only [rimFactor] at h
  nlinarith [planeLength_nonneg (fromCentre w), Nat.cast_nonneg (α := ℝ) g]

/-- The ratio moves the factor everywhere. -/
theorem radialRatio_mul (hg : 0 < g) (w : ℝ × ℝ) :
    radialRatio g w * rimFactor g w = rimFactor (g + 1) (radialPush g w) := by
  unfold radialRatio
  split_ifs with h
  · rw [(rimFactor_radialPush hg (by linarith [le_planeLength_of_rimFactor_nonpos h.le])).2, h,
      mul_zero]
  · exact div_mul_cancel₀ _ h

/-- Where the push is whole the ratio is the quotient formula. -/
theorem radialRatio_eq (hg : 0 < g) {w : ℝ × ℝ}
    (h : 3 * g - 7 / 6 ≤ planeLength (fromCentre w)) :
    radialRatio g w = 1 + 2 * (rayRoot (3 * g + 5) 6 (fromCentre w) -
      rayRoot (3 * g + 2) 3 (fromCentre w)) / (planeLength (fromCentre w) +
        3 * ((w.1 - 3) / planeLength (fromCentre w)) + rayRoot (3 * g + 2) 3 (fromCentre w)) := by
  unfold radialRatio
  split_ifs with h0
  · rfl
  · rw [(rimFactor_radialPush hg h).2, mul_div_cancel_right₀ _ h0]

/-- A ray root is smooth off the centre. -/
theorem contDiffAt_rayRoot {R d : ℝ} (hd : 0 ≤ d) (hR : d < R) {v : ℝ × ℝ}
    (hv : 0 < planeLength v) : ContDiffAt ℝ ∞ (rayRoot R d) v := by
  have hl : ContDiffAt ℝ ∞ planeLength v :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt (Real.sqrt_pos.1 hv).ne'
  exact (contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_snd.div hl hv.ne').pow 2))).sqrt
    (rayRoot_pos hd hR v).ne'

/-- The distance is smooth off the centre. -/
theorem contDiffAt_planeLength {v : ℝ × ℝ} (hv : 0 < planeLength v) :
    ContDiffAt ℝ ∞ planeLength v :=
  ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt (Real.sqrt_pos.1 hv).ne'

/-- The stretch is smooth. -/
theorem contDiff_pushScale (hg : 0 < g) : ContDiff ℝ ∞ (pushScale g) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases (planeLength_nonneg v).eq_or_lt with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hc : Continuous planeLength := by unfold planeLength; fun_prop
    filter_upwards [hc.continuousAt.eventually
      (eventually_lt_nhds (show planeLength v < 3 * g - 3 / 2 by linarith))] with u hu
    simp [pushScale, pushStep_eq_zero hu.le]
  · have hl := contDiffAt_planeLength h
    refine contDiffAt_const.add ((((Real.smoothTransition.contDiff.contDiffAt).comp v
      ((hl.sub contDiffAt_const).div_const _)).mul ?_).div hl h.ne')
    exact ((contDiffAt_rayRoot (by norm_num) (by linarith) h).sub
      (contDiffAt_rayRoot (by norm_num) (by linarith) h)).sub
      (contDiffAt_const.mul (contDiffAt_fst.div hl h.ne'))

/-- The push is smooth. -/
theorem contDiff_radialPush (hg : 0 < g) : ContDiff ℝ ∞ (radialPush g) := by
  have h : ContDiff ℝ ∞ fun w => pushScale g (fromCentre w) :=
    (contDiff_pushScale hg).comp (by unfold fromCentre; fun_prop)
  exact (contDiff_const.add (h.mul (contDiff_fst.sub contDiff_const))).prodMk
    (h.mul contDiff_snd)

/-- The ratio is smooth. -/
theorem contDiff_radialRatio (hg : 0 < g) : ContDiff ℝ ∞ (radialRatio g) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  have hf : ∀ k, ContDiff ℝ ∞ (rimFactor k) := fun k => by unfold rimFactor; fun_prop
  by_cases h : rimFactor g w = 0
  · have hr := le_planeLength_of_rimFactor_nonpos h.le
    have hv : 0 < planeLength (fromCentre w) := by linarith
    have hc : ContDiffAt ℝ ∞ fromCentre w := by unfold fromCentre; fun_prop
    have hl := (contDiffAt_planeLength hv).comp w hc
    have ha := (contDiffAt_rayRoot (R := 3 * g + 2) (d := 3) (by norm_num) (by linarith)
        hv).comp w hc
    have hb := (contDiffAt_rayRoot (R := 3 * g + 5) (d := 6) (by norm_num) (by linarith)
        hv).comp w hc
    refine ((contDiffAt_const (c := (1 : ℝ))).add (((contDiffAt_const (c := (2 : ℝ))).mul
      (hb.sub ha)).div ((hl.add ((contDiffAt_const (c := (3 : ℝ))).mul
        ((contDiffAt_fst.sub (contDiffAt_const (c := (3 : ℝ)))).div hl hv.ne'))).add ha)
      (rimFactor_radialPush hg (by linarith)).1.ne')).congr_of_eventuallyEq ?_
    filter_upwards [hl.continuousAt.eventually
      (eventually_gt_nhds (show 3 * (g : ℝ) - 7 / 6 < planeLength (fromCentre w) by linarith))]
      with u hu
    exact radialRatio_eq hg hu.le
  · refine (((hf (g + 1)).comp (contDiff_radialPush hg)).contDiffAt.div (hf g).contDiffAt h
      ).congr_of_eventuallyEq ?_
    filter_upwards [(hf g).continuous.continuousAt.eventually (isOpen_ne.mem_nhds h)] with u hu
    exact if_neg hu

/-- The distance of a stretched vector from the centre increases along each ray, at rate at least
one. -/
theorem pushedLength_strictMono (hg : 0 < g) {v : ℝ × ℝ} (hv : 0 < planeLength v) :
    StrictMono fun r => r + pushStep g r * rayGain g v := fun _ _ hab =>
  add_lt_add_of_lt_of_le hab
    (mul_le_mul_of_nonneg_right (monotone_pushStep hab.le) (rayGain_nonneg hg hv))

/-- Scaling a vector does not move its direction. -/
theorem rayGain_smul {t : ℝ} (ht : 0 < t) (v : ℝ × ℝ) : rayGain g (t * v.1, t * v.2) = rayGain g v ∧
    planeLength (t * v.1, t * v.2) = t * planeLength v := by
  have e : planeLength (t * v.1, t * v.2) = t * planeLength v := by
    simp only [planeLength, mul_pow, ← mul_add]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  refine ⟨?_, e⟩
  simp only [rayGain, rayRoot, e, mul_div_mul_left _ _ ht.ne']

/-- The stretch is injective. -/
theorem radialPush_injective (hg : 0 < g) : Function.Injective (radialPush g) := by
  intro w w' e
  set v := fromCentre w with hvdef
  set v' := fromCentre w' with hvdef'
  set p := pushScale g v
  set p' := pushScale g v'
  have hp : 0 < p := one_pos.trans_le (one_le_pushScale hg v)
  have hp' : 0 < p' := one_pos.trans_le (one_le_pushScale hg v')
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only [radialPush] at e1 e2
  have e1' : p * v.1 = p' * v'.1 := by
    simp only [p, p', v, v', fromCentre] at e1 ⊢
    linear_combination e1
  have e2' : p * v.2 = p' * v'.2 := e2
  have hv' : v' = (p / p' * v.1, p / p' * v.2) := by
    refine Prod.ext ?_ ?_ <;> field_simp
    · linear_combination -e1'
    · linear_combination -e2'
  have ht : 0 < p / p' := div_pos hp hp'
  have hlen : planeLength v' = p / p' * planeLength v := hv' ▸ (rayGain_smul (g := g) ht v).2
  have hgain : rayGain g v' = rayGain g v := hv' ▸ (rayGain_smul ht v).1
  rcases (planeLength_nonneg v).eq_or_lt with h0 | h0
  · have hz : ∀ u : ℝ × ℝ, planeLength u = 0 → u.1 = 0 ∧ u.2 = 0 := fun u hu => by
      have := sq_planeLength u
      rw [hu] at this
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨a1, a2⟩ := hz v h0.symm
    obtain ⟨b1, b2⟩ := hz v' (by rw [hlen, ← h0, mul_zero])
    simp only [hvdef, hvdef', fromCentre] at a1 a2 b1 b2
    exact Prod.ext (by linarith) (by linarith)
  · have key : planeLength v + pushStep g (planeLength v) * rayGain g v =
        planeLength v' + pushStep g (planeLength v') * rayGain g v := by
      have h1 : p * planeLength v = p' * planeLength v' := by rw [hlen]; field_simp
      have h0' : 0 < planeLength v' := hlen ▸ mul_pos ht h0
      simp only [p, p', pushScale, hgain] at h1
      field_simp at h1
      linear_combination h1
    have hl : planeLength v = planeLength v' := (pushedLength_strictMono hg h0).injective key
    have h1 : p / p' = 1 := by
      have := hlen.symm.trans hl.symm
      field_simp at this ⊢
      linarith
    rw [h1, one_mul, one_mul] at hv'
    simp only [hvdef, hvdef', fromCentre, Prod.mk.injEq] at hv'
    exact Prod.ext (by linarith [hv'.1]) hv'.2.symm

/-- Every point is pushed onto. -/
theorem radialPush_surjective (hg : 0 < g) : Function.Surjective (radialPush g) := by
  intro u
  set v : ℝ × ℝ := (u.1 - 6, u.2)
  rcases (planeLength_nonneg v).eq_or_lt with h0 | h0
  · refine ⟨(3, 0), ?_⟩
    have := sq_planeLength v
    rw [← h0] at this
    have h1 : u.1 = 6 := by nlinarith
    have h2 : u.2 = 0 := by nlinarith
    simp [radialPush, Prod.ext_iff, h1, h2]
  · let F : ℝ → ℝ := fun r => r + pushStep g r * rayGain g v
    have hF : Continuous F := continuous_id.add
      (((Real.smoothTransition.continuous.comp (by fun_prop))).mul continuous_const)
    have hgain := rayGain_nonneg hg h0
    obtain ⟨r, hr, hrF⟩ := intermediate_value_Icc (a := planeLength v - rayGain g v)
      (b := planeLength v) (by linarith) hF.continuousOn
      (show planeLength v ∈ Icc (F (planeLength v - rayGain g v)) (F (planeLength v)) from by
        constructor <;> simp only [F]
        · nlinarith [(pushStep_mem g (planeLength v - rayGain g v)).2]
        · nlinarith [(pushStep_mem g (planeLength v)).1])
    have hr0 : 0 < r := by
      by_contra hcon
      rw [not_lt] at hcon
      have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
      simp only [F, pushStep_eq_zero (g := g) (show r ≤ 3 * g - 3 / 2 by linarith), zero_mul,
        add_zero] at hrF
      linarith
    set t := r / planeLength v with ht
    have ht0 : 0 < t := div_pos hr0 h0
    refine ⟨(3 + t * v.1, t * v.2), ?_⟩
    have e : fromCentre (3 + t * v.1, t * v.2) = (t * v.1, t * v.2) := by simp [fromCentre]
    obtain ⟨eg, el⟩ := rayGain_smul (g := g) ht0 v
    have el' : planeLength (t * v.1, t * v.2) = r := by rw [el, ht, div_mul_cancel₀ _ h0.ne']
    have es : pushScale g (t * v.1, t * v.2) * t = 1 := by
      rw [pushScale, eg, el', ht]
      field_simp
      exact hrF
    simp only [radialPush, e]
    exact Prod.ext (by linear_combination v.1 * es) (by linear_combination u.2 * es)

/-- The differential of the push is injective. -/
theorem injective_fderiv_radialPush (hg : 0 < g) (w : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (radialPush g) w) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set v := fromCentre w with hv
  set L := fderiv ℝ (pushScale g) v
  have hp : 0 < pushScale g v := one_pos.trans_le (one_le_pushScale hg v)
  have hφ : HasFDerivAt (pushScale g) L v :=
    ((contDiff_pushScale hg).differentiable (by simp) v).hasFDerivAt
  have hc : HasFDerivAt fromCentre (ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
    ((hasFDerivAt_fst.sub_const (3 : ℝ)).prodMk hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.fst_prod_snd)
  have hd : HasFDerivAt (radialPush g)
      ((pushScale g v • ContinuousLinearMap.fst ℝ ℝ ℝ + (w.1 - 3) • L).prod
        (pushScale g v • ContinuousLinearMap.snd ℝ ℝ ℝ + w.2 • L)) w := by
    have hs : HasFDerivAt (fun u => pushScale g (fromCentre u)) L w :=
      (HasFDerivAt.comp (g := pushScale g) (f := fromCentre) w hφ hc).congr_fderiv
        (ContinuousLinearMap.comp_id L)
    exact ((hs.mul (hasFDerivAt_fst.sub_const (3 : ℝ))).const_add (6 : ℝ)).prodMk
        (hs.mul hasFDerivAt_snd)
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨z1, z2⟩ := Prod.ext_iff.1 hz
  simp at z1 z2
  set t := -(L z) / pushScale g v with ht
  have hz' : z = (t * v.1, t * v.2) := by
    refine Prod.ext ?_ ?_ <;> simp only [ht, div_mul_eq_mul_div, eq_div_iff hp.ne']
    · linear_combination (norm := (simp only [v, fromCentre]; ring)) z1
    · linear_combination (norm := (simp only [v, fromCentre]; ring)) z2
  rcases (planeLength_nonneg v).eq_or_lt with h0 | h0
  · have := sq_planeLength v
    rw [← h0] at this
    rw [hz', show v.1 = 0 by nlinarith, show v.2 = 0 by nlinarith, mul_zero]
    rfl
  · -- the distance of the stretched vector grows along the ray
    have hray : HasDerivAt (fun s : ℝ => s * pushScale g (s * v.1, s * v.2))
        (pushScale g v + L v) 1 := by
      have h1 : HasDerivAt (fun s : ℝ => (s * v.1, s * v.2)) v 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).mul_const v.1).prodMk
          ((hasDerivAt_id (1 : ℝ)).mul_const v.2)
      have h2 := (hasDerivAt_id (1 : ℝ)).fun_mul
        (HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by simpa using hφ) h1)
      simpa using h2
    have hstep : DifferentiableAt ℝ (pushStep g) (planeLength v) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).differentiable (n := 1) (by simp) _
    have hlin : HasDerivAt (fun s : ℝ => s + pushStep g (s * planeLength v) * rayGain g v /
        planeLength v) (1 + deriv (pushStep g) (planeLength v) * rayGain g v) 1 := by
      refine ((hasDerivAt_id (1 : ℝ)).fun_add (((HasDerivAt.comp (h₂ := pushStep g) (1 : ℝ)
        (h₂' := deriv (pushStep g) (planeLength v))
        (by rw [id, one_mul]; exact hstep.hasDerivAt)
        ((hasDerivAt_id (1 : ℝ)).mul_const _)).mul_const
          _).div_const _)).congr_deriv ?_
      simp only [one_mul]
      field_simp
    have heq : (fun s : ℝ => s * pushScale g (s * v.1, s * v.2)) =ᶠ[𝓝 1]
        fun s => s + pushStep g (s * planeLength v) * rayGain g v / planeLength v := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with s hs
      rw [pushScale, (rayGain_smul (g := g) hs v).1, (rayGain_smul (g := g) hs v).2]
      field_simp
    have hpos : 0 < pushScale g v + L v := by
      rw [hray.unique (hlin.congr_of_eventuallyEq heq)]
      have := mul_nonneg ((monotone_pushStep (g := g)).deriv_nonneg (x := planeLength v))
        (rayGain_nonneg hg h0)
      linarith
    have hLz : L z = t * L v := by
      rw [hz', show ((t * v.1, t * v.2) : ℝ × ℝ) = t • v from rfl, map_smul, smul_eq_mul]
    have : t * (pushScale g v + L v) = 0 := by
      rw [mul_add, ← hLz, ht]
      field_simp
      ring
    rw [hz', (mul_eq_zero.1 this).resolve_right hpos.ne']
    simp

end Canon.StandardSurface

end
