import Canon.Sutured.Models.BallInteriorMaps

/-!
# A shear of the ball along its meridians

On each meridian half-plane the band parameter `k` is replaced by `A + B k`, with `A` and `B`
depending on the meridian and chosen so that on the sphere the parameters `-1` and `1` go to the
lower level and to the larger of two upper levels, each level being where a plane meets the sphere.
Inside the ball the larger of the two is smoothed, so the map is smooth there.

## Main definitions

* `Sutured.Test.planeLevel`: the parameter at which a plane meets a meridian.
* `Sutured.Test.shear`: the map of the ball.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

/-- The parameter `k` with `α X + β k = d √(1 + k²)`. -/
def planeLevel (α β d X : ℝ) : ℝ :=
  (-(α * β * X) + d * Real.sqrt (β ^ 2 - d ^ 2 + α ^ 2 * X ^ 2)) / (β ^ 2 - d ^ 2)

section

variable {α β d : ℝ} (hd : |d| < β) (X : ℝ)

include hd

theorem sq_sub_sq_pos_of_abs_lt : 0 < β ^ 2 - d ^ 2 := by
  have := sq_lt_sq.2 (hd.trans_le (le_abs_self β))
  linarith

theorem planeLevel_spec :
    α * X + β * planeLevel α β d X = d * Real.sqrt (1 + planeLevel α β d X ^ 2) := by
  have hp := sq_sub_sq_pos_of_abs_lt hd
  have hR2 : Real.sqrt (β ^ 2 - d ^ 2 + α ^ 2 * X ^ 2) ^ 2 = β ^ 2 - d ^ 2 + α ^ 2 * X ^ 2 :=
    Real.sq_sqrt (by nlinarith [mul_self_nonneg (α * X)])
  set R := Real.sqrt (β ^ 2 - d ^ 2 + α ^ 2 * X ^ 2)
  have hnum : 0 ≤ β * R - d * α * X := by
    have h1 : |α * X| ≤ R := Real.abs_le_sqrt (by nlinarith)
    have h2 : |d * (α * X)| ≤ β * R :=
      (abs_mul d (α * X)).trans_le (mul_le_mul hd.le h1 (abs_nonneg _) ((abs_nonneg d).trans hd.le))
    have := le_abs_self (d * (α * X))
    linarith [show d * α * X = d * (α * X) by ring]
  have hs : Real.sqrt (1 + planeLevel α β d X ^ 2) = (β * R - d * α * X) / (β ^ 2 - d ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (div_nonneg hnum hp.le), planeLevel]
    field_simp
    linear_combination -(β ^ 2 - d ^ 2) * hR2
  rw [hs, planeLevel]
  field_simp
  ring

/-- The function `k ↦ β k - d √(1 + k²)` increases strictly. -/
theorem strictMono_planeHeight :
    StrictMono fun k : ℝ => β * k - d * Real.sqrt (1 + k ^ 2) := by
  intro a b hab
  have ha := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity)
  have h1 : ∀ t : ℝ, |t| < Real.sqrt (1 + t ^ 2) := fun t =>
    Real.lt_sqrt (abs_nonneg t) |>.2 (by rw [sq_abs]; linarith)
  set u := Real.sqrt (1 + a ^ 2)
  set v := Real.sqrt (1 + b ^ 2)
  have hu : 0 < u := (abs_nonneg a).trans_lt (h1 a)
  have hv : 0 < v := (abs_nonneg b).trans_lt (h1 b)
  have hlip : |v - u| ≤ b - a := by
    have hm : (v - u) * (v + u) = (b - a) * (b + a) := by linear_combination hb - ha
    have h2 : |b + a| ≤ v + u := (abs_add_le b a).trans (add_le_add (h1 b).le (h1 a).le)
    have h3 : |v - u| * (v + u) = (b - a) * |b + a| := by
      rw [← abs_of_pos (add_pos hv hu), ← abs_mul, hm, abs_mul, abs_of_pos (sub_pos.2 hab)]
    nlinarith
  have h4 : |d * (v - u)| ≤ |d| * (b - a) :=
    (abs_mul d (v - u)).trans_le (mul_le_mul_of_nonneg_left hlip (abs_nonneg d))
  have := le_abs_self (d * (v - u))
  show β * a - d * u < β * b - d * v
  nlinarith [mul_lt_mul_of_pos_right hd (sub_pos.2 hab)]

theorem planeLevel_le_iff {k : ℝ} :
    planeLevel α β d X ≤ k ↔ d * Real.sqrt (1 + k ^ 2) ≤ α * X + β * k := by
  refine (strictMono_planeHeight hd).le_iff_le.symm.trans ?_
  have := planeLevel_spec (α := α) hd X
  constructor <;> intro h <;> linarith

theorem le_planeLevel_iff {k : ℝ} :
    k ≤ planeLevel α β d X ↔ α * X + β * k ≤ d * Real.sqrt (1 + k ^ 2) := by
  refine (strictMono_planeHeight hd).le_iff_le.symm.trans ?_
  have := planeLevel_spec (α := α) hd X
  constructor <;> intro h <;> linarith

omit hd X in
theorem continuous_planeLevel : Continuous (planeLevel α β d) := by
  unfold planeLevel
  fun_prop

omit X in
theorem contDiff_planeLevel : ContDiff ℝ ∞ (planeLevel α β d) := by
  refine ((contDiff_const.mul contDiff_id).neg.add (contDiff_const.mul
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun t => ?_))).div_const _
  have := sq_sub_sq_pos_of_abs_lt hd
  have : 0 ≤ α ^ 2 * t ^ 2 := by positivity
  simp only [id_eq]
  linarith

end

/-- The height, before scaling, of the edges of the annulus. -/
def edgeHeight : ℝ := Real.sqrt 33 / 8

theorem sq_edgeHeight : edgeHeight ^ 2 = 33 / 64 := by
  rw [edgeHeight, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem edgeHeight_pos : 0 < edgeHeight := by unfold edgeHeight; positivity

theorem abs_edgeHeight_lt : |edgeHeight| < 4 / 5 :=
  abs_lt_of_sq_lt_sq (by rw [sq_edgeHeight]; norm_num) (by norm_num)

theorem abs_neg_edgeHeight_lt : |-edgeHeight| < 4 / 5 := by rw [abs_neg]; exact abs_edgeHeight_lt

theorem abs_half_lt : |(2⁻¹ : ℝ)| < 3 / 5 := by norm_num [abs_of_pos]

/-- The level of the lower edge. -/
def lowerLevel (X : ℝ) : ℝ := planeLevel (-3 / 5) (4 / 5) (-edgeHeight) X

/-- The level of the upper edge. -/
def edgeLevel (X : ℝ) : ℝ := planeLevel (-3 / 5) (4 / 5) edgeHeight X

/-- The level of the far side of the band. -/
def bandLevel (X : ℝ) : ℝ := planeLevel (4 / 5) (3 / 5) 2⁻¹ X

/-- The larger of the two upper levels, smoothed off the sphere. -/
def upperLevel (X Y : ℝ) : ℝ :=
  (edgeLevel X + bandLevel X +
    Real.sqrt ((edgeLevel X - bandLevel X) ^ 2 + (1 - (X ^ 2 + Y ^ 2)) ^ 2)) / 2

/-- The shift along a meridian. -/
def shearShift (X Y : ℝ) : ℝ := (upperLevel X Y + lowerLevel X) / 2

/-- The factor along a meridian. -/
def shearGain (X Y : ℝ) : ℝ := (upperLevel X Y - lowerLevel X) / 2

theorem upperLevel_eq_max {X Y : ℝ} (h : X ^ 2 + Y ^ 2 = 1) :
    upperLevel X Y = max (edgeLevel X) (bandLevel X) := by
  rw [upperLevel, h, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total (edgeLevel X) (bandLevel X) with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
  · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]; ring

theorem edgeLevel_le_upperLevel (X Y : ℝ) : edgeLevel X ≤ upperLevel X Y := by
  have h : edgeLevel X - bandLevel X ≤
      Real.sqrt ((edgeLevel X - bandLevel X) ^ 2 + (1 - (X ^ 2 + Y ^ 2)) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  unfold upperLevel
  linarith

theorem lowerLevel_lt_edgeLevel (X : ℝ) : lowerLevel X < edgeLevel X := by
  have hp := sq_sub_sq_pos_of_abs_lt abs_edgeHeight_lt
  rw [lowerLevel, edgeLevel, planeLevel, planeLevel, neg_sq]
  refine div_lt_div_of_pos_right ?_ hp
  have : 0 < edgeHeight *
      Real.sqrt ((4 / 5) ^ 2 - edgeHeight ^ 2 + (-3 / 5) ^ 2 * X ^ 2) := by
    refine mul_pos edgeHeight_pos (Real.sqrt_pos.2 ?_)
    have : 0 ≤ (-3 / 5 : ℝ) ^ 2 * X ^ 2 := by positivity
    linarith
  linarith

theorem shearGain_pos (X Y : ℝ) : 0 < shearGain X Y := by
  have := edgeLevel_le_upperLevel X Y
  have := lowerLevel_lt_edgeLevel X
  unfold shearGain
  linarith

theorem continuous_upperLevel : Continuous fun p : ℝ × ℝ => upperLevel p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => edgeLevel p.1 :=
    continuous_planeLevel.comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ => bandLevel p.1 :=
    continuous_planeLevel.comp continuous_fst
  unfold upperLevel
  fun_prop

theorem continuous_shearShift : Continuous fun p : ℝ × ℝ => shearShift p.1 p.2 :=
  (continuous_upperLevel.add
    (continuous_planeLevel.comp continuous_fst)).div_const _

theorem continuous_shearGain : Continuous fun p : ℝ × ℝ => shearGain p.1 p.2 :=
  (continuous_upperLevel.sub
    (continuous_planeLevel.comp continuous_fst)).div_const _

theorem contDiffAt_upperLevel {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => upperLevel p.1 p.2) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => edgeLevel p.1) p :=
    ((contDiff_planeLevel abs_edgeHeight_lt).comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => bandLevel p.1) p :=
    ((contDiff_planeLevel abs_half_lt).comp contDiff_fst).contDiffAt
  refine ((h1.add h2).add ((((h1.sub h2).pow 2).add ((contDiffAt_const.sub
    ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))).pow 2)).sqrt ?_)).div_const _
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (sub_pos.2 h) 2)).ne'

/-- The shear in the coordinates `(X, Y, k)`. -/
def shearSlab (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, shearShift (v 0) (v 1) + shearGain (v 0) (v 1) * v 2]

/-- A point of space off the two poles scaled onto the coordinates `(X, Y, k)`. -/
def dropPoint (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 - u 2 ^ 2))⁻¹ • u

/-- The inverse scaling. -/
def liftPoint (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 + v 2 ^ 2))⁻¹ • v

/-- The shear in space, the identity beyond the planes of the poles. -/
def shearPoint (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if u 2 ^ 2 < 1 then liftPoint (shearSlab (dropPoint u)) else u

theorem dropPoint_slicePoint (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    dropPoint (slicePoint q) = !₂[q.1 0, q.1 1, q.2] := by
  have h := sliceBack_slicePoint q
  have h0 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) × ℝ => r.1 0) h
  have h1 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) × ℝ => r.1 1) h
  have h2 := congrArg Prod.snd h
  simp only [sliceBack] at h0 h1 h2
  ext i
  fin_cases i
  · simpa [dropPoint, div_eq_inv_mul] using h0
  · simpa [dropPoint, div_eq_inv_mul] using h1
  · simpa [dropPoint, div_eq_inv_mul] using h2

theorem shearPoint_slicePoint (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    shearPoint (slicePoint q) =
      slicePoint (q.1, shearShift (q.1 0) (q.1 1) + shearGain (q.1 0) (q.1 1) * q.2) := by
  rw [shearPoint, if_pos (sq_slicePoint_two_lt q), dropPoint_slicePoint]
  simp [shearSlab, liftPoint, slicePoint]

theorem sq_two_le_one {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) : u 2 ^ 2 ≤ 1 := by
  have := axisSq_add_sq_le hu
  rw [axisSq] at this
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

theorem norm_shearPoint_le {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) :
    ‖shearPoint u‖ ≤ 1 := by
  by_cases h : u 2 ^ 2 < 1
  · rw [← slicePoint_sliceBack h, shearPoint_slicePoint]
    exact norm_slicePoint_le (norm_sliceBack_le h hu)
  · rwa [shearPoint, if_neg h]

/-- The shear of the ball. -/
def shear (p : ClosedBall 3) : ClosedBall 3 :=
  ClosedBall.mk (shearPoint p.val) (norm_shearPoint_le p.norm_val_le)

theorem shear_slice (x : ClosedBall 2) (k : ℝ) :
    shear (slice (x, k)) =
      slice (x, shearShift (x.val 0) (x.val 1) + shearGain (x.val 0) (x.val 1) * k) :=
  ClosedBall.ext (shearPoint_slicePoint (x.val, k))

theorem shear_of_le {p : ClosedBall 3} (h : 1 ≤ p.val 2 ^ 2) : shear p = p :=
  ClosedBall.ext (if_neg h.not_gt)

theorem exists_slice_eq {p : ClosedBall 3} (h : p.val 2 ^ 2 < 1) : ∃ x k, slice (x, k) = p :=
  ⟨ClosedBall.mk _ (norm_sliceBack_le h p.norm_val_le), _,
    ClosedBall.ext (slicePoint_sliceBack h)⟩

theorem sq_shear_two_lt_iff (p : ClosedBall 3) :
    (shear p).val 2 ^ 2 < 1 ↔ p.val 2 ^ 2 < 1 := by
  by_cases h : p.val 2 ^ 2 < 1
  · obtain ⟨x, k, rfl⟩ := exists_slice_eq h
    rw [shear_slice]
    exact iff_of_true (sq_slicePoint_two_lt _) (sq_slicePoint_two_lt _)
  · rw [shear_of_le (not_lt.1 h)]

theorem injective_shear : Function.Injective shear := by
  intro p q hpq
  by_cases h : p.val 2 ^ 2 < 1
  · have h' : q.val 2 ^ 2 < 1 := by rwa [← sq_shear_two_lt_iff, ← hpq, sq_shear_two_lt_iff]
    obtain ⟨x, k, rfl⟩ := exists_slice_eq h
    obtain ⟨y, l, rfl⟩ := exists_slice_eq h'
    rw [shear_slice, shear_slice] at hpq
    obtain ⟨rfl, he⟩ := Prod.ext_iff.1 (isOpenEmbedding_slice.injective hpq)
    dsimp only at he
    rw [mul_left_cancel₀ (shearGain_pos _ _).ne' (add_left_cancel he)]
  · have h' : ¬ q.val 2 ^ 2 < 1 := by rwa [← sq_shear_two_lt_iff, ← hpq, sq_shear_two_lt_iff]
    rwa [shear_of_le (not_lt.1 h), shear_of_le (not_lt.1 h')] at hpq

theorem surjective_shear : Function.Surjective shear := by
  intro q
  by_cases h : q.val 2 ^ 2 < 1
  · obtain ⟨x, k, rfl⟩ := exists_slice_eq h
    refine ⟨slice (x, (k - shearShift (x.val 0) (x.val 1)) / shearGain (x.val 0) (x.val 1)), ?_⟩
    rw [shear_slice, mul_div_cancel₀ _ (shearGain_pos _ _).ne', add_sub_cancel]
  · exact ⟨q, shear_of_le (not_lt.1 h)⟩

theorem norm_shear_eq_one_iff (p : ClosedBall 3) : ‖(shear p).val‖ = 1 ↔ ‖p.val‖ = 1 := by
  by_cases h : p.val 2 ^ 2 < 1
  · obtain ⟨x, k, rfl⟩ := exists_slice_eq h
    rw [shear_slice, norm_slice_eq_one_iff, norm_slice_eq_one_iff]
  · rw [shear_of_le (not_lt.1 h)]

/-- A continuous function of the meridian, bounded on the ball, times one vanishing at the poles
is continuous on the ball. -/
theorem continuous_mul_meridian {c : ℝ × ℝ → ℝ} (hc : Continuous c) {g : ClosedBall 3 → ℝ}
    (hg : Continuous g) (h0 : ∀ p : ClosedBall 3, p.val 2 ^ 2 = 1 → g p = 0) :
    Continuous fun p : ClosedBall 3 =>
      c (p.val 0 / Real.sqrt (1 - p.val 2 ^ 2), p.val 1 / Real.sqrt (1 - p.val 2 ^ 2)) * g p := by
  have hco : ∀ i : Fin 3, Continuous fun p : ClosedBall 3 => p.val i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val
  have hw : Continuous fun p : ClosedBall 3 => Real.sqrt (1 - p.val 2 ^ 2) :=
    (continuous_const.sub ((hco 2).pow 2)).sqrt
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  have hmem : ∀ (p : ClosedBall 3) (i : Fin 3), i ≠ 2 →
      p.val i / Real.sqrt (1 - p.val 2 ^ 2) ∈ Icc (-1 : ℝ) 1 := by
    intro p i hi
    have hle := axisSq_add_sq_le p.norm_val_le
    rw [axisSq] at hle
    have hsq : p.val i ^ 2 ≤ 1 - p.val 2 ^ 2 := by
      fin_cases i
      · change p.val 0 ^ 2 ≤ _
        nlinarith [sq_nonneg (p.val 1)]
      · change p.val 1 ^ 2 ≤ _
        nlinarith [sq_nonneg (p.val 0)]
      · exact absurd rfl hi
    rw [mem_Icc, ← abs_le, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt hsq) (Real.sqrt_nonneg _)
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases (sq_two_le_one p.norm_val_le).lt_or_eq with h | h
  · have hne : Real.sqrt (1 - p.val 2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    exact (ContinuousAt.comp (g := c) hc.continuousAt
      (((hco 0).continuousAt.div hw.continuousAt hne).prodMk
        ((hco 1).continuousAt.div hw.continuousAt hne))).mul hg.continuousAt
  · rw [ContinuousAt, h0 p h, mul_zero]
    refine squeeze_zero_norm (fun q => ?_)
      ((continuous_const (y := C)).mul hg.norm |>.tendsto' p 0 (by simp [h0 p h]))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hC _ ⟨hmem q 0 (by decide), hmem q 1 (by decide)⟩) (norm_nonneg _)

theorem continuous_shear : Continuous shear := by
  refine Continuous.subtype_mk ?_ _
  have hco : ∀ i : Fin 3, Continuous fun p : ClosedBall 3 => p.val i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val
  have hgain : Continuous fun r : ℝ × ℝ => (shearGain r.1 r.2)⁻¹ :=
    continuous_shearGain.inv₀ fun r => (shearGain_pos _ _).ne'
  have hratio : Continuous fun r : ℝ × ℝ => shearShift r.1 r.2 * (shearGain r.1 r.2)⁻¹ :=
    continuous_shearShift.mul hgain
  have hw : Continuous fun p : ClosedBall 3 => Real.sqrt (1 - p.val 2 ^ 2) :=
    (continuous_const.sub ((hco 2).pow 2)).sqrt
  have hw0 : ∀ p : ClosedBall 3, p.val 2 ^ 2 = 1 → Real.sqrt (1 - p.val 2 ^ 2) = 0 :=
    fun p h => by simp [h]
  have hz : ∀ p : ClosedBall 3, p.val 2 ^ 2 = 1 → p.val 0 = 0 ∧ p.val 1 = 0 := fun p h => by
    have hle := axisSq_add_sq_le p.norm_val_le
    rw [axisSq] at hle
    exact ⟨sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg (p.val 1)]) (sq_nonneg _)),
      sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg (p.val 0)]) (sq_nonneg _))⟩
  -- the three coordinates and the horizontal size, all divided by the gain
  have c0 := continuous_mul_meridian hgain (hco 0) fun p h => (hz p h).1
  have c1 := continuous_mul_meridian hgain (hco 1) fun p h => (hz p h).2
  have cw := continuous_mul_meridian hgain hw hw0
  have c2 := (continuous_mul_meridian hratio hw hw0).add (hco 2)
  set b := fun p : ClosedBall 3 =>
    (shearGain (p.val 0 / Real.sqrt (1 - p.val 2 ^ 2))
      (p.val 1 / Real.sqrt (1 - p.val 2 ^ 2)))⁻¹
  set a := fun p : ClosedBall 3 =>
    shearShift (p.val 0 / Real.sqrt (1 - p.val 2 ^ 2))
      (p.val 1 / Real.sqrt (1 - p.val 2 ^ 2)) * b p
  set w := fun p : ClosedBall 3 => Real.sqrt (1 - p.val 2 ^ 2)
  have hb : ∀ p, 0 < b p := fun p => inv_pos.2 (shearGain_pos _ _)
  set D := fun p : ClosedBall 3 => Real.sqrt ((b p * w p) ^ 2 + (a p * w p + p.val 2) ^ 2)
  have hD : ∀ p, 0 < D p := fun p => Real.sqrt_pos.2 (by
    rcases (sq_two_le_one p.norm_val_le).lt_or_eq with h | h
    · have : 0 < b p * w p := mul_pos (hb p) (Real.sqrt_pos.2 (by linarith))
      positivity
    · simp only [w, hw0 p h, mul_zero, zero_add]
      rw [h]; norm_num)
  have e : (fun p : ClosedBall 3 => shearPoint p.val) =
      fun p => (D p)⁻¹ • !₂[b p * p.val 0, b p * p.val 1, a p * w p + p.val 2] := by
    funext p
    rcases (sq_two_le_one p.norm_val_le).lt_or_eq with h | h
    · have hwp : 0 < w p := Real.sqrt_pos.2 (by linarith)
      rw [shearPoint, if_pos h]
      have hk : shearSlab (dropPoint p.val) 2 = (a p * w p + p.val 2) / (b p * w p) := by
        have hB := (shearGain_pos (p.val 0 / w p) (p.val 1 / w p)).ne'
        simp only [shearSlab, dropPoint, a, b, w] at hwp hB ⊢
        simp [← div_eq_inv_mul]
        field_simp
      have hs : Real.sqrt (1 + shearSlab (dropPoint p.val) 2 ^ 2) = D p / (b p * w p) := by
        rw [hk, div_pow, one_add_div (pow_pos (mul_pos (hb p) hwp) 2).ne',
          Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (mul_pos (hb p) hwp).le]
      rw [liftPoint, hs]
      have hbp := (hb p).ne'
      have hwne := hwp.ne'
      have hDne := (hD p).ne'
      ext i
      fin_cases i
      · simp [shearSlab, dropPoint, w] at hwne ⊢
        field_simp
      · simp [shearSlab, dropPoint, w] at hwne ⊢
        field_simp
      · show (D p / (b p * w p))⁻¹ * shearSlab (dropPoint p.val) 2 = _
        rw [hk]
        simp
        field_simp
    · obtain ⟨e0, e1⟩ := hz p h
      have hDp : D p = 1 := by
        show Real.sqrt ((b p * w p) ^ 2 + (a p * w p + p.val 2) ^ 2) = 1
        rw [show w p = 0 from hw0 p h]
        simp [h]
      rw [shearPoint, if_neg h.not_lt, hDp]
      ext i
      fin_cases i <;> simp [e0, e1, w, hw0 p h]
  rw [e]
  have h1 : Continuous fun p => (D p)⁻¹ :=
    ((((cw.pow 2).add (c2.pow 2)).sqrt).congr fun p => rfl).inv₀ fun p => (hD p).ne'
  have h2 : Continuous fun p : ClosedBall 3 =>
      (!₂[b p * p.val 0, b p * p.val 1, a p * w p + p.val 2] : EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exacts [c0, c1, c2])
  exact h1.smul h2

theorem shearPoint_eventuallyEq {u : EuclideanSpace ℝ (Fin 3)} (h : u 2 ^ 2 < 1) :
    shearPoint =ᶠ[𝓝 u] (liftPoint ∘ shearSlab ∘ dropPoint) := by
  have ho : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 ^ 2 < 1} :=
    isOpen_lt ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.pow 2) continuous_const
  filter_upwards [ho.mem_nhds h] with v hv
  exact if_pos hv

theorem sq_two_lt_one {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < 1) : u 2 ^ 2 < 1 := by
  have h1 := norm_sq_eq u
  have h2 : ‖u‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hu two_ne_zero
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

theorem dropPoint_horizontal_lt {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < 1) :
    dropPoint u 0 ^ 2 + dropPoint u 1 ^ 2 < 1 := by
  have h2 := sq_two_lt_one hu
  have h1 := norm_sq_eq u
  have h3 : ‖u‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hu two_ne_zero
  simp [dropPoint, mul_pow, Real.sq_sqrt (show 0 ≤ 1 - u 2 ^ 2 by linarith)]
  rw [← mul_add, ← div_eq_inv_mul, div_lt_one (by linarith)]
  linarith

theorem contDiffAt_dropPoint {u : EuclideanSpace ℝ (Fin 3)} (h : u 2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ dropPoint u :=
  (((contDiffAt_const.sub (((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt).pow 2)).sqrt
      (show (1 : ℝ) - u 2 ^ 2 ≠ 0 by linarith)).inv
        (Real.sqrt_ne_zero'.2 (show (0 : ℝ) < 1 - u 2 ^ 2 by linarith))).smul contDiffAt_id

theorem contDiff_liftPoint : ContDiff ℝ ∞ liftPoint :=
  (((contDiff_const.add ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow 2)).sqrt
      fun v => (show (0 : ℝ) < _ by positivity).ne').inv
        fun v => (Real.sqrt_pos.2 (show (0 : ℝ) < _ by positivity)).ne').smul contDiff_id

theorem contDiffAt_shearSlab {v : EuclideanSpace ℝ (Fin 3)} (h : v 0 ^ 2 + v 1 ^ 2 < 1) :
    ContDiffAt ℝ ∞ shearSlab v := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w i) v := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hU : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => upperLevel (w 0) (w 1)) v :=
    ContDiffAt.comp v (g := fun r : ℝ × ℝ => upperLevel r.1 r.2)
      (f := fun w : EuclideanSpace ℝ (Fin 3) => (w 0, w 1)) (contDiffAt_upperLevel h)
      ((hc 0).prodMk (hc 1))
  have hL : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => lowerLevel (w 0)) v :=
    ((contDiff_planeLevel abs_neg_edgeHeight_lt).contDiffAt).comp v (hc 0)
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [shearSlab] using hc 0
  · simpa [shearSlab] using hc 1
  · simpa [shearSlab, shearShift, shearGain] using
      ((hU.add hL).div_const 2).add (((hU.sub hL).div_const 2).mul (hc 2))

theorem contDiffAt_shearPoint {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < 1) :
    ContDiffAt ℝ ∞ shearPoint u := by
  have h := sq_two_lt_one hu
  refine ContDiffAt.congr_of_eventuallyEq ?_ (shearPoint_eventuallyEq h)
  exact contDiff_liftPoint.contDiffAt.comp u
    ((contDiffAt_shearSlab (dropPoint_horizontal_lt hu)).comp u (contDiffAt_dropPoint h))

theorem keepsPositive_fderiv_shearPoint {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < 1) :
    KeepsPositive (fderiv ℝ shearPoint u) := by
  have h := sq_two_lt_one hu
  rw [(shearPoint_eventuallyEq h).fderiv_eq]
  have hd := (contDiffAt_dropPoint h).differentiableAt (by simp)
  have hs := (contDiffAt_shearSlab (dropPoint_horizontal_lt hu)).differentiableAt (by simp)
  refine KeepsPositive.fderiv_comp (F := shearSlab ∘ dropPoint) (hs.comp u hd)
    (contDiff_liftPoint.differentiable (by simp) _) ?_
    (KeepsPositive.fderiv_comp hd hs ?_ ?_)
  · set t := (shearSlab ∘ dropPoint) u 2
    have hr : 0 < Real.sqrt (1 + t ^ 2) := by positivity
    refine keepsPositive_fderiv_smul (f := fun s => (Real.sqrt (1 + s ^ 2))⁻¹)
      (hasDerivAt_sqrt_inv t) (inv_pos.2 hr) ?_
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)
    have e : (Real.sqrt (1 + t ^ 2))⁻¹ + -(t * (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3) * t =
        (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3 := by
      field_simp
      linear_combination h2
    exact (pow_pos (inv_pos.2 hr) 3).trans_eq e.symm
  · exact keepsPositive_fderiv_fibrewise hs one_pos one_pos
      (shearGain_pos (dropPoint u 0) (dropPoint u 1)) (fun v => by simp [shearSlab])
      (fun v => by simp [shearSlab]) fun τ => by simp [shearSlab]; ring
  · set z := u 2
    have hp : 0 < 1 - z ^ 2 := by linarith
    have hw := Real.sqrt_pos.2 hp
    have hder : HasDerivAt (fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹)
        (z * (Real.sqrt (1 - z ^ 2))⁻¹ ^ 3) z := by
      refine (((((hasDerivAt_id z).pow 2).const_sub 1).sqrt (by simpa using hp.ne')).inv
        (by simpa using hw.ne')).congr_deriv ?_
      simp
      field_simp
    exact keepsPositive_fderiv_smul (u := u) (f := fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹) hder
      (inv_pos.2 hw) (add_pos_of_pos_of_nonneg (inv_pos.2 hw) (by
        rw [show z * (Real.sqrt (1 - z ^ 2))⁻¹ ^ 3 * u 2 =
          (Real.sqrt (1 - z ^ 2))⁻¹ ^ 3 * z ^ 2 by ring]
        positivity))

end Sutured.Test
