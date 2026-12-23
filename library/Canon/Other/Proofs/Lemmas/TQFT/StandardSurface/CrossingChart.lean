import Canon.Other.Proofs.Lemmas.Manifold.Plane.OrientationCompare
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationGerms
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Charts where a handle's two curves cross

About the top of a circle of radius `r` round a hole the upper sheet has a chart whose real axis
runs down the curve across the hole and whose imaginary axis runs along the circle towards larger
abscissae. Over a convex strip of the upper sheet these charts all have one sign.

## Main definitions

* `Canon.StandardSurface.crossingChart`

## Main results

* `Canon.StandardSurface.isPositiveAt_crossingChart_iff`
* `Canon.StandardSurface.eventually_arcCurve_eq`
* `Canon.StandardSurface.eventually_handleCircle_eq`
-/

noncomputable section

open Set Filter Topology

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k k' : ℕ} {r r' : ℝ}

/-- The horizontal coordinates of the chart at the top of a circle about a hole. -/
def crossingPlane (k : ℕ) (r : ℝ) (z : ℂ) : ℂ :=
  ⟨holeAbscissa k + Real.arctan z.im / 16,
    √(r ^ 2 - (Real.arctan z.im / 16) ^ 2) - Real.arctan z.re / 16⟩

/-- An arctangent over sixteen is small. -/
theorem abs_arctan_div_lt (t : ℝ) : |Real.arctan t / 16| < 1 / 10 :=
  abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_lt_d2],
    by linarith [Real.arctan_lt_pi_div_two t, Real.pi_lt_d2]⟩

/-- The chart starts at the top of the circle. -/
theorem crossingPlane_zero (hr : 0 ≤ r) : crossingPlane k r 0 = ⟨holeAbscissa k, r⟩ := by
  simp [crossingPlane, Real.sqrt_sq hr]

/-- The coordinates of the chart are an open embedding of the plane. -/
theorem isOpenEmbedding_crossingPlane (k : ℕ) (r : ℝ) : IsOpenEmbedding (crossingPlane k r) := by
  have hc : Continuous (crossingPlane k r) := by
    have : crossingPlane k r = fun z : ℂ => Complex.equivRealProdCLM.symm
        (holeAbscissa k + Real.arctan z.im / 16,
          √(r ^ 2 - (Real.arctan z.im / 16) ^ 2) - Real.arctan z.re / 16) := by
      funext z
      apply Complex.ext <;> simp [crossingPlane]
    rw [this]
    fun_prop
  have hi : Function.Injective (crossingPlane k r) := fun z w h => by
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    simp only [crossingPlane] at h1 h2
    have him : z.im = w.im := Real.arctan_injective (by linarith)
    rw [him] at h2
    exact Complex.ext (Real.arctan_injective (by linarith)) him
  exact .of_continuous_injective_isOpenMap hc hi fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hc.continuousOn hi.injOn

/-- The coordinates of the chart preserve the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_crossingPlane (k : ℕ) (r : ℝ) :
    IsPlaneOrientationPreservingAt (crossingPlane k r) 0 := by
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  refine (isPlaneOrientationPreservingAt_affine hI 0 0).of_zero_notMem_segment
    (Eventually.of_forall fun z => (isOpenEmbedding_crossingPlane k r).continuous.continuousAt)
    (Eventually.of_forall fun z => by fun_prop) (eventually_nhdsWithin_of_forall ?_)
  intro z (hz : z ≠ 0) ⟨a, b, ha, hb, hab, h0⟩
  have hsign : ∀ x : ℝ, 0 ≤ x * Real.arctan x := fun x => by
    rcases le_total 0 x with h | h
    · exact mul_nonneg h (Real.arctan_nonneg.2 h)
    · exact mul_nonneg_of_nonpos_of_nonpos h (Real.arctan_le_zero.2 h)
  have hzero : ∀ x : ℝ, a * x + b * (Real.arctan x / 16) = 0 → x = 0 := fun x h => by
    have h1 : a * (x * x) + b / 16 * (x * Real.arctan x) = 0 := by linear_combination x * h
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      rw [hab] at h
      exact Real.arctan_eq_zero_iff.1 (by linarith)
    · by_contra hx
      nlinarith [mul_nonneg (show 0 ≤ b / 16 by linarith) (hsign x),
        mul_pos ha' (mul_self_pos.2 hx)]
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h0
  simp [crossingPlane] at h1 h2
  have him : z.im = 0 := hzero _ (by linarith)
  have hre : z.re = 0 := hzero _ (by simp [him] at h2; linarith)
  exact hz (Complex.ext hre him)

/-- The part of the upper sheet's plane where the charts lie. -/
def topStrip (g : ℕ) : Set ℂ :=
  Complex.re ⁻¹' Ioo 2 (3 * (g : ℝ) + 1) ∩ Complex.im ⁻¹' Ioo 1 (7 / 4)

/-- The strip is open. -/
theorem isOpen_topStrip : IsOpen (topStrip g) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- The strip is connected. -/
theorem isPreconnected_topStrip : IsPreconnected (topStrip g) :=
  (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected

/-- The strip is in the open planar region. -/
theorem topStrip_subset : topStrip g ⊆ openRegion g := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩ k
  cases k with
  | none =>
    simp [planeFactor, factor]
    nlinarith
  | some i =>
    simp [planeFactor, factor]
    nlinarith [sq_nonneg (z.re - 3 * ((i : ℕ) + 1))]

/-- The charts lie in the strip. -/
theorem crossingPlane_mem (hk : k < g) (hr : r ∈ Icc (5 / 4 : ℝ) (3 / 2)) (z : ℂ) :
    crossingPlane k r z ∈ topStrip g := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_arctan_div_lt z.im)
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_arctan_div_lt z.re)
  have hle : √(r ^ 2 - (Real.arctan z.im / 16) ^ 2) ≤ r :=
    (Real.sqrt_le_left (by linarith [hr.1])).2 (by nlinarith)
  have hge : r - 1 / 10 ≤ √(r ^ 2 - (Real.arctan z.im / 16) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hr.1])
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [crossingPlane, holeAbscissa] <;>
    linarith [hr.1, hr.2]

/-- Lifting to the upper sheet is continuous on the strip. -/
theorem continuousOn_liftC_topStrip : ContinuousOn (liftC g true) (topStrip g) :=
  continuousOn_iff_continuous_domRestrict.2
    (continuous_liftC true continuous_subtype_val fun z k => (topStrip_subset z.2 k).le)

/-- Lifting to the upper sheet is injective on the open planar region. -/
theorem injOn_liftC : InjOn (liftC g true) (openRegion g) := fun z hz w hw h => by
  rw [← planeC_liftC true fun k => (hz k).le, h, planeC_liftC true fun k => (hw k).le]

/-- The chart of the upper sheet at the top of a circle about a hole. -/
def crossingChart (g k : ℕ) (r : ℝ) (z : ℂ) : Surface g := liftC g true (crossingPlane k r z)

/-- The chart is an open embedding of the plane. -/
theorem isOpenEmbedding_crossingChart (hk : k < g) (hr : r ∈ Icc (5 / 4 : ℝ) (3 / 2)) :
    IsOpenEmbedding (crossingChart g k r) := by
  have h1 : IsOpenEmbedding fun z : topStrip g => liftC g true z :=
    (((isOpen_sheet true).inter (isOpen_topStrip.preimage
      continuous_planeC)).isOpenEmbedding_subtypeVal).comp
        (sheetHomeomorph true topStrip_subset).symm.isOpenEmbedding
  have h2 : IsOpenEmbedding
      (Set.codRestrict (crossingPlane k r) (topStrip g) (crossingPlane_mem hk hr)) := by
    refine IsOpenEmbedding.of_comp _ isOpen_topStrip.isOpenEmbedding_subtypeVal ?_
    convert isOpenEmbedding_crossingPlane k r using 1
    funext z
    rfl
  convert h1.comp h2 using 1
  funext z
  rfl

/-- The charts at the tops of two circles about holes have one sign. -/
theorem isPositiveAt_crossingChart_iff (o : SurfaceOrientation (Surface g)) (hk : k < g)
    (hk' : k' < g) (hr : r ∈ Icc (5 / 4 : ℝ) (3 / 2)) (hr' : r' ∈ Icc (5 / 4 : ℝ) (3 / 2)) :
    o.IsPositiveAt (crossingChart g k r) 0 ↔ o.IsPositiveAt (crossingChart g k' r') 0 :=
  o.isPositiveAt_comp_iff isOpen_topStrip isPreconnected_topStrip continuousOn_liftC_topStrip
    (injOn_liftC.mono topStrip_subset)
    (fun _ _ => (manifoldInterior_eq_univ_of_chartedSpace (n := 2) (M := Surface g)).ge
      (mem_univ _))
    (isOpenEmbedding_crossingPlane k r) (isOpenEmbedding_crossingPlane k' r')
    (crossingPlane_mem hk hr 0) (crossingPlane_mem hk' hr' 0)
    (isPlaneOrientationPreservingAt_crossingPlane k r)
    (isPlaneOrientationPreservingAt_crossingPlane k' r')

/-- An angle less than a quarter turn from zero is the arctangent of a number of its sign. -/
theorem exists_arctan_eq_of_abs_lt {x τ : ℝ} (hx : |x| < Real.pi / 2) (hsign : 0 < x * τ) :
    ∃ s : ℝ, 0 < s * τ ∧ Real.arctan s = x := by
  refine ⟨Real.tan x, ?_, Real.arctan_tan (abs_lt.1 hx).1 (abs_lt.1 hx).2⟩
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (Real.tan_pos_of_pos_of_lt_pi_div_two h1 (abs_lt.1 hx).2) h2
  · exact mul_pos_of_neg_of_neg (Real.tan_neg_of_neg_of_pi_div_two_lt h1 (abs_lt.1 hx).1) h2

/-- Near its meeting with a circle about the hole the curve across the hole runs down the real
axis of the chart. -/
theorem eventually_arcCurve_eq (hk : k < g) (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Ioo 0 (1 / 2 : ℝ))
    (hy : (arcPlane g k (t, 0)).2 = r) :
    ∀ᶠ τ : ℝ in 𝓝 0, τ ≠ 0 →
      ∃ s : ℝ, 0 < s * τ ∧ arcCurve g true hk (t + τ) = crossingChart g k r s := by
  set y : ℝ → ℝ := fun τ => (arcPlane g k (t + τ, 0)).2 with hy'
  have hyc : Continuous y := by
    show Continuous fun τ : ℝ => arcMiddle g k (arcAbscissa k 0) +
      arcRadius g k (arcAbscissa k 0) * Real.cos (2 * Real.pi * (t + τ))
    fun_prop
  have h1 : ∀ᶠ τ : ℝ in 𝓝 0, t + τ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ((continuous_const.add continuous_id).tendsto' (0 : ℝ) t (add_zero t)).eventually
      (isOpen_Ioo.mem_nhds ht)
  have h2 : ∀ᶠ τ : ℝ in 𝓝 0, |16 * (r - y τ)| < Real.pi / 2 :=
    ((continuous_const.mul (continuous_const.sub hyc)).abs.tendsto' 0 0
      (by simp [y, hy])).eventually (Iio_mem_nhds Real.pi_div_two_pos)
  filter_upwards [h1, h2] with τ ht' hb hτ
  obtain ⟨-, -, hrad, -⟩ := arcPlane_mem hk (t, 0)
  have hpi := Real.pi_pos
  have hmem : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 2 * Real.pi * u ∈ Icc 0 Real.pi := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hdiff : y τ - r = arcRadius g k (arcAbscissa k 0) *
      (Real.cos (2 * Real.pi * (t + τ)) - Real.cos (2 * Real.pi * t)) := by
    rw [← hy]; simp only [y, arcPlane]; ring
  have hsign : 0 < 16 * (r - y τ) * τ := by
    rcases lt_or_gt_of_ne hτ with h | h
    · have := Real.strictAntiOn_cos (hmem _ ht') (hmem _ ht) (by nlinarith)
      refine mul_pos_of_neg_of_neg ?_ h
      nlinarith [mul_pos hrad (sub_pos.2 this)]
    · have := Real.strictAntiOn_cos (hmem _ ht) (hmem _ ht') (by nlinarith)
      refine mul_pos ?_ h
      nlinarith [mul_pos hrad (sub_pos.2 this)]
  obtain ⟨s, hs, hsx⟩ := exists_arctan_eq_of_abs_lt hb hsign
  refine ⟨s, hs, ?_⟩
  have hz : 0 ≤ sign true * incl (arcBand g k true (t + τ, 0)) 2 := by
    obtain ⟨-, -, hrad', -⟩ := arcPlane_mem hk (t + τ, 0)
    simp only [incl_arcBand hk, arcPoint, Matrix.cons_val, sign, if_true, one_mul]
    exact mul_nonneg (mul_nonneg hrad'.le (Real.sin_nonneg_of_mem_Icc (hmem _ ht')))
      (Real.sqrt_nonneg _)
  show arcBand g k true (t + τ, 0) = _
  rw [← lift_plane hz]
  simp [crossingChart, liftC, crossingPlane, plane, incl_arcBand hk, arcPoint, sign, arcPlane,
    arcAbscissa, hsx, Real.sqrt_sq hr]
  congr 1
  ext <;> simp [y, arcPlane, arcAbscissa]

/-- A point of the circle of a given radius about a hole, on the upper sheet, read backwards from
the top. -/
def handleCircle (g k : ℕ) (r τ : ℝ) : Surface g :=
  liftC g true ⟨holeAbscissa k + r * Real.sin (2 * Real.pi * τ), r * Real.cos (2 * Real.pi * τ)⟩

/-- Near the top the circle runs along the imaginary axis of the chart. -/
theorem eventually_handleCircle_eq (g k : ℕ) (hr : 0 < r) :
    ∀ᶠ τ : ℝ in 𝓝 0, τ ≠ 0 →
      ∃ s : ℝ, 0 < s * τ ∧ handleCircle g k r τ = crossingChart g k r (s * Complex.I) := by
  have h1 : ∀ᶠ τ : ℝ in 𝓝 0, |τ| < 1 / 4 :=
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (Iio_mem_nhds (by norm_num))
  have h2 : ∀ᶠ τ : ℝ in 𝓝 0, |16 * (r * Real.sin (2 * Real.pi * τ))| < Real.pi / 2 :=
    ((show Continuous fun τ : ℝ => |16 * (r * Real.sin (2 * Real.pi * τ))| by fun_prop).tendsto'
      0 0 (by simp)).eventually (Iio_mem_nhds Real.pi_div_two_pos)
  filter_upwards [h1, h2] with τ hτ hb hne
  obtain ⟨hτ1, hτ2⟩ := abs_lt.1 hτ
  have hpi := Real.pi_pos
  have hsign : 0 < 16 * (r * Real.sin (2 * Real.pi * τ)) * τ := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := 2 * Real.pi * τ) (by nlinarith) (by nlinarith)
      exact mul_pos_of_neg_of_neg (by nlinarith) h
    · have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * τ) (by nlinarith) (by nlinarith)
      positivity
  obtain ⟨s, hs, hsx⟩ := exists_arctan_eq_of_abs_lt hb hsign
  refine ⟨s, hs, congrArg (liftC g true) (Complex.ext ?_ ?_)⟩
  · simp [crossingPlane, hsx]
  · have hcos : 0 ≤ Real.cos (2 * Real.pi * τ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    have : r ^ 2 - (r * Real.sin (2 * Real.pi * τ)) ^ 2 = (r * Real.cos (2 * Real.pi * τ)) ^ 2 := by
      linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * τ)
    simp [crossingPlane, hsx, this, Real.sqrt_sq (mul_nonneg hr.le hcos)]

end Canon.StandardSurface

end
