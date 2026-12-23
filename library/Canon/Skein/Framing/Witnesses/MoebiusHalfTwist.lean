/-
Half-twisted bands around the core of the Möbius strip in its twisted thickening.
-/
import Canon.Manifold.Models.MoebiusThickening
import Canon.Skein.Framing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Half-twisted bands around the core of the Möbius strip

The core circle of the open Möbius strip reverses the orientation of the strip, so its
neighbourhood in the zero section of the twisted thickening is a Möbius band, which is no framed
link.  Turning the segments of this band about the core, by `k` half turns while the core is run
through once, gives a band which closes up to an annulus exactly when `k` is odd.  For odd `k`
this annulus is a framed link of the thickening and a framing of the core circle: the framing
obtained from the Möbius band by `k` half twists, `k = 1` and `k = -1` being the single half
twists in the two directions.

The bands are written in the thickened plane `ℝ² × [0, 1]`, which covers the thickening with the
glide reflection `(x, y, z) ↦ (x + 1, -y, 1 - z)` as generator of its deck group: the segment
over the point `(s, 0, 1 / 2)` of the core lies in the plane `x = s` and makes the angle `k π s`
with the zero section `z = 1 / 2`.

## Main definitions

* `Manifold.MoebiusStrip.halfTwistBand k`: the band around the core circle with `k` half twists,
  a map of the plane into the twisted thickening.

## Main results

* `Manifold.MoebiusStrip.halfTwistBand_zero`: without twists the band is the Möbius band of the
  zero section.
* `Manifold.MoebiusStrip.halfTwistBand_add_one_of_odd`,
  `Manifold.MoebiusStrip.halfTwistBand_add_one_of_even`: the band closes up to an annulus for odd
  `k` and to a Möbius band for even `k`.
* `Manifold.MoebiusStrip.isBandFamily_halfTwistBand`: for odd `k` the band is an embedded annulus
  in the interior of the thickening.
* `Manifold.MoebiusStrip.exists_isFramingOf_halfTwistBand`: for odd `k` it is a framing of the
  core circle of the zero section.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

namespace MoebiusStrip

/-- The half-width of the bands at the parameter `u`: the function `u ↦ u / (2 + u ^ 2)`, which
is odd, smooth, bounded by `1 / 2` and increasing on `[-1, 1]`. -/
def bandProfile (u : ℝ) : ℝ := u / (2 + u ^ 2)

/-- The width profile vanishes at `0`. -/
@[simp]
theorem bandProfile_zero : bandProfile 0 = 0 := by simp [bandProfile]

/-- The width profile is an odd function. -/
theorem bandProfile_neg (u : ℝ) : bandProfile (-u) = -bandProfile u := by
  simp [bandProfile, neg_div]

/-- The width profile is smaller than `1 / 2` in absolute value. -/
theorem abs_bandProfile_lt (u : ℝ) : |bandProfile u| < 1 / 2 := by
  have h : (0 : ℝ) < 2 + u ^ 2 := by positivity
  rw [bandProfile, abs_div, abs_of_pos h, div_lt_iff₀ h]
  nlinarith [sq_nonneg (|u| - 1), sq_abs u]

/-- The width profile is a smooth function. -/
theorem contDiff_bandProfile : ContDiff ℝ ∞ bandProfile :=
  contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun u => by positivity

/-- The derivative of the width profile. -/
theorem hasDerivAt_bandProfile (u : ℝ) :
    HasDerivAt bandProfile ((2 - u ^ 2) / (2 + u ^ 2) ^ 2) u := by
  have h : (2 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => 2 + u ^ 2) (2 * u) u := by
    have := ((hasDerivAt_id u).pow 2).const_add (2 : ℝ)
    simpa using this
  have h2 := (hasDerivAt_id u).div h1 h
  have e : (1 * (2 + u ^ 2) - id u * (2 * u)) / (2 + u ^ 2) ^ 2 = (2 - u ^ 2) / (2 + u ^ 2) ^ 2 := by
    simp only [id]
    ring
  rw [← e]
  exact h2

/-- The width profile is injective on `[-1, 1]`. -/
theorem bandProfile_injOn {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : bandProfile t = bandProfile t') : t = t' := by
  have h1 : (0 : ℝ) < 2 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < 2 + t' ^ 2 := by positivity
  rw [bandProfile, bandProfile, div_eq_div_iff h1.ne' h2.ne'] at h
  have h3 : (t - t') * (2 - t * t') = 0 := by linarith
  have h4 : |t * t'| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ ht (abs_nonneg _) ht'
  rcases mul_eq_zero.1 h3 with h5 | h5
  · linarith
  · have := (abs_le.1 h4).2
    linarith

/-- The levels of the half-twisted bands lie strictly inside the interval `[0, 1]`. -/
theorem halfTwistLevel_mem_Ioo (k : ℤ) (x : ℝ × ℝ) :
    1 / 2 + bandProfile x.2 * Real.sin (k * Real.pi * x.1) ∈ Ioo (0 : ℝ) 1 := by
  have h1 := abs_bandProfile_lt x.2
  have h2 := Real.abs_sin_le_one (k * Real.pi * x.1)
  have h3 : |bandProfile x.2 * Real.sin (k * Real.pi * x.1)| < 1 / 2 := by
    rw [abs_mul]
    calc |bandProfile x.2| * |Real.sin (k * Real.pi * x.1)| ≤ |bandProfile x.2| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ < 1 / 2 := by rwa [mul_one]
  have h4 := abs_lt.1 h3
  constructor <;> linarith [h4.1, h4.2]

/-- The band around the core with `k` half twists, in the thickened plane `ℝ² × [0, 1]`: the
point `(s, u)` goes to the point at the signed distance `bandProfile u` from the point
`(s, 0, 1 / 2)` of the core, on the line of the plane `x = s` through it which makes the angle
`k π s` with the zero section `z = 1 / 2`. -/
def halfTwistLift (k : ℤ) (x : ℝ × ℝ) : (ℝ × ℝ) × unitInterval :=
  ((x.1, bandProfile x.2 * Real.cos (k * Real.pi * x.1)),
    ⟨1 / 2 + bandProfile x.2 * Real.sin (k * Real.pi * x.1),
      (halfTwistLevel_mem_Ioo k x).1.le, (halfTwistLevel_mem_Ioo k x).2.le⟩)

/-- The band around the core circle of the Möbius strip with `k` half twists, in the twisted
thickening of the strip: the image of the band `halfTwistLift k` of the thickened plane.  Its
segment over the point of the core at the parameter `s` makes the angle `k π s` with the zero
section, so it turns by `k` half turns about the core while the core is run through once. -/
def halfTwistBand (k : ℤ) (x : ℝ × ℝ) : Thickening := cover (halfTwistLift k x)

/-- The band in the thickened plane is smooth. -/
theorem contMDiff_halfTwistLift (k : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ (halfTwistLift k) := by
  have hf : ContDiff ℝ ∞ (fun x : ℝ × ℝ => bandProfile x.2) := contDiff_bandProfile.comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (k : ℝ) * Real.pi * x.1) :=
    contDiff_const.mul contDiff_fst
  have h1 : ContDiff ℝ ∞
      (fun x : ℝ × ℝ => (x.1, bandProfile x.2 * Real.cos (k * Real.pi * x.1))) :=
    contDiff_fst.prodMk (hf.mul ha.cos)
  have h2 : ContDiff ℝ ∞
      (fun x : ℝ × ℝ => 1 / 2 + bandProfile x.2 * Real.sin (k * Real.pi * x.1)) :=
    contDiff_const.add (hf.mul ha.sin)
  refine h1.contMDiff.prodMk ?_
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨h2.continuous.subtype_mk _, h2.contMDiff⟩

/-- The band with `k` half twists is smooth. -/
theorem contMDiff_halfTwistBand (k : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ (halfTwistBand k) :=
  isLocalDiffeomorph_cover.contMDiff.comp (contMDiff_halfTwistLift k)

/-- The level of a point of the thickened plane after a power of the reflection of the
interval: its distance to the middle level is kept or reversed. -/
theorem coe_flipPow (n : ℤ) (t : unitInterval) :
    ((flipPow n t : unitInterval) : ℝ) = 1 / 2 + (-1 : ℝ) ^ n * ((t : ℝ) - 1 / 2) := by
  unfold flipPow
  rcases Int.even_or_odd n with hn | hn
  · rw [if_pos hn, hn.neg_one_zpow]
    ring
  · rw [if_neg (Int.not_even_iff_odd.2 hn), hn.neg_one_zpow, unitInterval.coe_symm_eq]
    ring

/-- A point of the thickened plane at the level `1 / 2` goes to the zero section. -/
theorem cover_of_coe_eq_half (q : ℝ × ℝ) {t : unitInterval} (ht : (t : ℝ) = 1 / 2) :
    cover (q, t) = Thickening.zero (proj q) := by
  have h : flipPow ⌊q.1⌋ t = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    apply Subtype.ext
    rw [coe_flipPow, ht]
    simp
  show (⟨proj q, flipPow ⌊q.1⌋ t⟩ : Thickening) = Thickening.zero (proj q)
  rw [h]
  rfl

/-- The centre line of each of the bands is the core circle of the zero section. -/
theorem halfTwistBand_core (k : ℤ) (s : ℝ) :
    halfTwistBand k (s, 0) = Thickening.zero (coreLoop (2 * Real.pi * s)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : halfTwistLift k (s, 0) = ((s, 0), (halfTwistLift k (s, 0)).2) := by
    simp [halfTwistLift]
  have h2 : (((halfTwistLift k (s, 0)).2 : unitInterval) : ℝ) = 1 / 2 := by
    simp [halfTwistLift]
  have h3 : coreLoop (2 * Real.pi * s) = proj (s, 0) := by
    show proj (2 * Real.pi * s / (2 * Real.pi), 0 / 2) = proj (s, 0)
    rw [mul_div_cancel_left₀ _ hpi, zero_div]
  rw [halfTwistBand, h1, cover_of_coe_eq_half _ h2, h3]

/-- Without twists the band is the Möbius band of the zero section around the core circle. -/
theorem halfTwistBand_zero (s u : ℝ) :
    halfTwistBand 0 (s, u) = Thickening.band (2 * Real.pi * s, 2 * bandProfile u) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : halfTwistLift 0 (s, u) = ((s, bandProfile u), (halfTwistLift 0 (s, u)).2) := by
    simp [halfTwistLift]
  have h2 : (((halfTwistLift 0 (s, u)).2 : unitInterval) : ℝ) = 1 / 2 := by
    simp [halfTwistLift]
  have h3 : coreStrip (2 * Real.pi * s, 2 * bandProfile u) = proj (s, bandProfile u) := by
    show proj (2 * Real.pi * s / (2 * Real.pi), 2 * bandProfile u / 2) = proj (s, bandProfile u)
    rw [mul_div_cancel_left₀ _ hpi, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  rw [halfTwistBand, h1, cover_of_coe_eq_half _ h2, Thickening.band, h3]

/-- Moving the first variable by an integer `n` moves the band with an odd number of half twists
in the thickened plane by the `n`-th power of the glide reflection. -/
theorem halfTwistLift_add_int {k : ℤ} (hk : Odd k) (n : ℤ) (s u : ℝ) :
    halfTwistLift k (s + n, u) = deck n (halfTwistLift k (s, u)) := by
  have hε : (-1 : ℝ) ^ (k * n) = (-1 : ℝ) ^ n := by
    rw [zpow_mul, hk.neg_one_zpow]
  have ha : (k : ℝ) * Real.pi * (s + n) = k * Real.pi * s + ((k * n : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  refine Prod.ext (Prod.ext rfl ?_) (Subtype.ext ?_)
  · show bandProfile u * Real.cos (k * Real.pi * (s + n)) =
      (-1 : ℝ) ^ n * (bandProfile u * Real.cos (k * Real.pi * s))
    rw [ha, Real.cos_add_int_mul_pi, hε]
    ring
  · show 1 / 2 + bandProfile u * Real.sin (k * Real.pi * (s + n)) =
      ((flipPow n (halfTwistLift k (s, u)).2 : unitInterval) : ℝ)
    rw [coe_flipPow, ha, Real.sin_add_int_mul_pi, hε]
    show _ = 1 / 2 + (-1 : ℝ) ^ n *
      (1 / 2 + bandProfile u * Real.sin (k * Real.pi * s) - 1 / 2)
    ring

/-- A band with an odd number of half twists closes up after one turn around the core: it is
an annulus. -/
theorem halfTwistBand_add_one_of_odd {k : ℤ} (hk : Odd k) (s u : ℝ) :
    halfTwistBand k (s + 1, u) = halfTwistBand k (s, u) := by
  have h := halfTwistLift_add_int hk 1 s u
  rw [Int.cast_one] at h
  rw [halfTwistBand, h, cover_deck]
  rfl

/-- A band with an even number of half twists comes back reversed after one turn around the
core: it is a Möbius band. -/
theorem halfTwistBand_add_one_of_even {k : ℤ} (hk : Even k) (s u : ℝ) :
    halfTwistBand k (s + 1, u) = halfTwistBand k (s, -u) := by
  have ha : (k : ℝ) * Real.pi * (s + 1) = k * Real.pi * s + (k : ℝ) * Real.pi := by ring
  have h : halfTwistLift k (s + 1, u) = deck 1 (halfTwistLift k (s, -u)) := by
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
    · show s + 1 = s + ((1 : ℤ) : ℝ)
      rw [Int.cast_one]
    · show bandProfile u * Real.cos (k * Real.pi * (s + 1)) =
        (-1 : ℝ) ^ (1 : ℤ) * (bandProfile (-u) * Real.cos (k * Real.pi * s))
      rw [ha, Real.cos_add_int_mul_pi, hk.neg_one_zpow, bandProfile_neg]
      simp
    · show 1 / 2 + bandProfile u * Real.sin (k * Real.pi * (s + 1)) =
        ((flipPow 1 (halfTwistLift k (s, -u)).2 : unitInterval) : ℝ)
      rw [coe_flipPow, ha, Real.sin_add_int_mul_pi, hk.neg_one_zpow]
      show _ = 1 / 2 + (-1 : ℝ) ^ (1 : ℤ) *
        (1 / 2 + bandProfile (-u) * Real.sin (k * Real.pi * s) - 1 / 2)
      rw [bandProfile_neg]
      simp
  rw [halfTwistBand, h, cover_deck]
  rfl

/-- The band in the thickened plane is injective on the strip `ℝ × [-1, 1]`. -/
theorem halfTwistLift_injOn (k : ℤ) {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : halfTwistLift k (s, t) = halfTwistLift k (s', t')) : s = s' ∧ t = t' := by
  have h1 : s = s' := congrArg (fun a : (ℝ × ℝ) × unitInterval => a.1.1) h
  subst h1
  refine ⟨rfl, bandProfile_injOn ht ht' ?_⟩
  have h2 : bandProfile t * Real.cos (k * Real.pi * s) =
      bandProfile t' * Real.cos (k * Real.pi * s) :=
    congrArg (fun a : (ℝ × ℝ) × unitInterval => a.1.2) h
  have h3 : 1 / 2 + bandProfile t * Real.sin (k * Real.pi * s) =
      1 / 2 + bandProfile t' * Real.sin (k * Real.pi * s) :=
    congrArg (fun a : (ℝ × ℝ) × unitInterval => (a.2 : ℝ)) h
  have h4 := Real.sin_sq_add_cos_sq (k * Real.pi * s)
  have h5 : (bandProfile t - bandProfile t') * Real.cos (k * Real.pi * s) = 0 := by linarith
  have h6 : (bandProfile t - bandProfile t') * Real.sin (k * Real.pi * s) = 0 := by linarith
  have h7 : bandProfile t - bandProfile t' = (bandProfile t - bandProfile t') *
      (Real.sin (k * Real.pi * s) ^ 2 + Real.cos (k * Real.pi * s) ^ 2) := by
    rw [h4, mul_one]
  have h8 : bandProfile t - bandProfile t' = 0 := by
    rw [h7]
    linear_combination Real.sin (k * Real.pi * s) * h6 + Real.cos (k * Real.pi * s) * h5
  linarith

/-- Two points of the strip `ℝ × [-1, 1]` with the same image under a band with an odd number of
half twists have the same second coordinate, and first coordinates differing by an integer. -/
theorem halfTwistBand_eq_iff_of_odd {k : ℤ} (hk : Odd k) {s t s' t' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (h : halfTwistBand k (s, t) = halfTwistBand k (s', t')) :
    t = t' ∧ ∃ n : ℤ, s' = s + n := by
  obtain ⟨n, hn⟩ := exists_deck_of_cover_eq h
  rw [← halfTwistLift_add_int hk] at hn
  obtain ⟨h1, h2⟩ := halfTwistLift_injOn k ht' ht hn
  exact ⟨h2.symm, n, h1⟩

/-- The points of the bands over the strip `ℝ × [-1, 1]` are interior points of the thickening:
their levels lie strictly between `0` and `1`. -/
theorem isInteriorPoint_halfTwistBand (k : ℤ) (x : ℝ × ℝ) :
    (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)).IsInteriorPoint (halfTwistBand k x) := by
  have h1 : halfTwistLift k x ∈
      (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)).interior ((ℝ × ℝ) × unitInterval) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      Icc_isInteriorPoint_interior (halfTwistLevel_mem_Ioo k x)⟩
  exact ((isLocalDiffeomorph_cover (halfTwistLift k x)).isInteriorPoint_iff (by simp)).1 h1

/-- The differential of the band in the thickened plane, read through the plane coordinates and
the level, is injective at the points of the strip `ℝ × [-1, 1]`. -/
theorem eq_of_fderiv_halfTwist_eq (k : ℤ) {x : ℝ × ℝ} (hx : |x.2| ≤ 1) {v w : ℝ × ℝ}
    (h1 : fderiv ℝ (fun y : ℝ × ℝ => (y.1, bandProfile y.2 * Real.cos (k * Real.pi * y.1))) x v =
      fderiv ℝ (fun y : ℝ × ℝ => (y.1, bandProfile y.2 * Real.cos (k * Real.pi * y.1))) x w)
    (h2 : fderiv ℝ (fun y : ℝ × ℝ => 1 / 2 + bandProfile y.2 * Real.sin (k * Real.pi * y.1)) x v =
      fderiv ℝ (fun y : ℝ × ℝ => 1 / 2 + bandProfile y.2 * Real.sin (k * Real.pi * y.1)) x w) :
    v = w := by
  set G₁ : ℝ × ℝ → ℝ × ℝ := fun y => (y.1, bandProfile y.2 * Real.cos (k * Real.pi * y.1))
    with hG₁def
  set G₂ : ℝ × ℝ → ℝ := fun y => 1 / 2 + bandProfile y.2 * Real.sin (k * Real.pi * y.1)
    with hG₂def
  have hf : ContDiff ℝ ∞ (fun y : ℝ × ℝ => bandProfile y.2) :=
    contDiff_bandProfile.comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (k : ℝ) * Real.pi * y.1) :=
    contDiff_const.mul contDiff_fst
  have hG₁ : ContDiff ℝ ∞ G₁ := contDiff_fst.prodMk (hf.mul ha.cos)
  have hG₂ : ContDiff ℝ ∞ G₂ := contDiff_const.add (hf.mul ha.sin)
  have hd1 : HasFDerivAt G₁ (fderiv ℝ G₁ x) x :=
    (hG₁.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasFDerivAt G₂ (fderiv ℝ G₂ x) x :=
    (hG₂.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  set d : ℝ × ℝ := v - w with hd
  have hL1 : fderiv ℝ G₁ x d = 0 := by rw [hd, map_sub, h1, sub_self]
  have hL2 : fderiv ℝ G₂ x d = 0 := by rw [hd, map_sub, h2, sub_self]
  -- the first coordinate
  have hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ G₁ x) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    hd1.fst.unique hasFDerivAt_fst
  have hd1z : d.1 = 0 := by
    have h : (fderiv ℝ G₁ x d).1 = d.1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L d) hfst
    rw [← h, hL1]
    rfl
  -- the second coordinate: the derivative along the segments of the band
  set D : ℝ := (2 - x.2 ^ 2) / (2 + x.2 ^ 2) ^ 2 with hD
  have hDpos : 0 < D := by
    have h : x.2 ^ 2 ≤ 1 := by
      have := sq_abs x.2
      nlinarith [abs_nonneg x.2]
    have h' : (0 : ℝ) < 2 - x.2 ^ 2 := by linarith
    positivity
  have hγ : HasDerivAt (fun u : ℝ => ((x.1, u) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    HasDerivAt.prodMk (hasDerivAt_const x.2 x.1) (hasDerivAt_id x.2)
  have hc1 : HasDerivAt (fun u : ℝ => G₁ (x.1, u)) (fderiv ℝ G₁ x ((0 : ℝ), (1 : ℝ))) x.2 :=
    HasFDerivAt.comp_hasDerivAt x.2 (show HasFDerivAt G₁ (fderiv ℝ G₁ x) (x.1, x.2) from hd1) hγ
  have hc2 : HasDerivAt (fun u : ℝ => G₂ (x.1, u)) (fderiv ℝ G₂ x ((0 : ℝ), (1 : ℝ))) x.2 :=
    HasFDerivAt.comp_hasDerivAt x.2 (show HasFDerivAt G₂ (fderiv ℝ G₂ x) (x.1, x.2) from hd2) hγ
  have he1 : HasDerivAt
      (fun u : ℝ => ((x.1, bandProfile u * Real.cos (k * Real.pi * x.1)) : ℝ × ℝ))
      ((0 : ℝ), D * Real.cos (k * Real.pi * x.1)) x.2 :=
    HasDerivAt.prodMk (hasDerivAt_const x.2 x.1)
      ((hasDerivAt_bandProfile x.2).mul_const (Real.cos (k * Real.pi * x.1)))
  have he2 : HasDerivAt
      (fun u : ℝ => (1 / 2 : ℝ) + bandProfile u * Real.sin (k * Real.pi * x.1))
      (D * Real.sin (k * Real.pi * x.1)) x.2 :=
    ((hasDerivAt_bandProfile x.2).mul_const (Real.sin (k * Real.pi * x.1))).const_add (1 / 2 : ℝ)
  have hu1 := hc1.unique he1
  have hu2 := hc2.unique he2
  have hdeq : d = d.2 • ((0 : ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [hd1z]
    · simp
  rw [hdeq, map_smul, hu1] at hL1
  rw [hdeq, map_smul, hu2] at hL2
  have h3 : d.2 * (D * Real.cos (k * Real.pi * x.1)) = 0 := by
    have := congrArg Prod.snd hL1
    simpa using this
  have h4 : d.2 * (D * Real.sin (k * Real.pi * x.1)) = 0 := by simpa using hL2
  have h5 := Real.sin_sq_add_cos_sq (k * Real.pi * x.1)
  have h6 : d.2 * D = 0 := by
    have : d.2 * D = d.2 * D *
        (Real.sin (k * Real.pi * x.1) ^ 2 + Real.cos (k * Real.pi * x.1) ^ 2) := by
      rw [h5, mul_one]
    rw [this]
    linear_combination Real.sin (k * Real.pi * x.1) * h4 + Real.cos (k * Real.pi * x.1) * h3
  have hd2z : d.2 = 0 := by
    rcases mul_eq_zero.1 h6 with h | h
    · exact h
    · exact absurd h hDpos.ne'
  have hdz : d = 0 := Prod.ext hd1z hd2z
  exact sub_eq_zero.1 hdz

/-- The differential of the band in the thickened plane is injective at the points of the strip
`ℝ × [-1, 1]`. -/
theorem injective_mfderiv_halfTwistLift (k : ℤ) {x : ℝ × ℝ} (hx : |x.2| ≤ 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistLift k) x) := by
  have hlift : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistLift k) x :=
    (contMDiff_halfTwistLift k x).mdifferentiableAt (by simp)
  have hp1 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : (ℝ × ℝ) × unitInterval → ℝ × ℝ) (halfTwistLift k x) :=
    mdifferentiableAt_fst
  have hp2 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      (fun a : (ℝ × ℝ) × unitInterval => (a.2 : ℝ)) (halfTwistLift k x) :=
    ((contMDiff_subtypeVal_Icc (n := ∞)).comp (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡∂ 1))
      (halfTwistLift k x)).mdifferentiableAt (by simp)
  have e1 := mfderiv_comp x hp1 hlift
  have e2 := mfderiv_comp x hp2 hlift
  intro v w hvw
  refine eq_of_fderiv_halfTwist_eq k hx ?_ ?_
  · rw [← mfderiv_eq_fderiv]
    exact (congrArg (fun L => L v) e1).trans
      ((congrArg _ hvw).trans (congrArg (fun L => L w) e1).symm)
  · rw [← mfderiv_eq_fderiv]
    exact (congrArg (fun L => L v) e2).trans
      ((congrArg _ hvw).trans (congrArg (fun L => L w) e2).symm)

/-- The differential of a band with `k` half twists is injective at the points of the strip
`ℝ × [-1, 1]`. -/
theorem injective_mfderiv_halfTwistBand (k : ℤ) {x : ℝ × ℝ} (hx : |x.2| ≤ 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistBand k) x) := by
  have hlift : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistLift k) x :=
    (contMDiff_halfTwistLift k x).mdifferentiableAt (by simp)
  have hcov : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) cover
      (halfTwistLift k x) := (isLocalDiffeomorph_cover _).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistBand k) x =
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) cover (halfTwistLift k x)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (halfTwistLift k) x) :=
    mfderiv_comp x hcov hlift
  rw [h3]
  exact ((isLocalDiffeomorph_cover (halfTwistLift k x)).bijective_mfderiv (by simp)).1.comp
    (injective_mfderiv_halfTwistLift k hx)

/-- **A band with an odd number of half twists is an annulus.**  For odd `k` the band around the
core circle of the Möbius strip with `k` half twists, with its first variable read modulo `1`, is
a smoothly embedded closed annulus in the interior of the twisted thickening. -/
theorem isBandFamily_halfTwistBand {k : ℤ} (hk : Odd k) :
    Skein.IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (fun _ : Fin 1 => halfTwistBand k) := by
  refine ⟨fun _ => contMDiff_halfTwistBand k, fun _ => halfTwistBand_add_one_of_odd hk,
    fun _ s t ht => injective_mfderiv_halfTwistBand k (x := (s, t)) ht, ?_,
    fun _ s t _ => isInteriorPoint_halfTwistBand k (s, t)⟩
  intro i j s t s' t' ht ht' h
  exact ⟨Subsingleton.elim i j, halfTwistBand_eq_iff_of_odd hk ht ht' h⟩

/-- **The half-twisted band is a framing of the core of the Möbius strip.**  For odd `k` the
band around the core circle with `k` half twists sweeps out a framed link of the twisted
thickening of the Möbius strip, and this framed link is a framing of the core circle of the zero
section.  The core circle reverses the orientation of the strip and its neighbourhood in the
zero section is the Möbius band `halfTwistBand 0`; the cases `k = 1` and `k = -1` are this
Möbius band with one half twist added, in one direction or the other. -/
theorem exists_isFramingOf_halfTwistBand {k : ℤ} (hk : Odd k) :
    ∃ L : Skein.FramedLink (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening,
      (L : Set Thickening) = {x | ∃ s u : ℝ, |u| ≤ 1 ∧ x = halfTwistBand k (s, u)} ∧
      L.IsFramingOf (Thickening.zero '' range coreLoop) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hb := isBandFamily_halfTwistBand hk
  have hset : Skein.bandSet (fun _ : Fin 1 => halfTwistBand k) =
      {x | ∃ s u : ℝ, |u| ≤ 1 ∧ x = halfTwistBand k (s, u)} := by
    ext x
    constructor
    · rintro ⟨-, s, u, hu, rfl⟩
      exact ⟨s, u, hu, rfl⟩
    · rintro ⟨s, u, hu, rfl⟩
      exact ⟨0, s, u, hu, rfl⟩
  refine ⟨⟨_, 1, _, hb, hset.symm⟩, rfl, inferInstance, inferInstance, 1, _, hb, hset.symm, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨0, s / (2 * Real.pi), ?_⟩
    rw [halfTwistBand_core, mul_div_cancel₀ _ hpi]
  · rintro ⟨-, s, rfl⟩
    exact ⟨_, ⟨2 * Real.pi * s, rfl⟩, (halfTwistBand_core k s).symm⟩

end MoebiusStrip

end Manifold
