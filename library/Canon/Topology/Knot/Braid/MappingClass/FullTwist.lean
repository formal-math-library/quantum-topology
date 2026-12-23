import Canon.Topology.Knot.Braid.MappingClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Topology

noncomputable section

namespace Braid

/-- The standard points lie in the closed disc of radius `1/2`.
See more: bigelow-braid-groups-linear, §1.1, p. 1.

Catalogue: qt-def-full-twist-braid. -/
theorem norm_standardPoint_le_half (n : ℕ) (k : Fin n) :
    ‖((standardPoint n k : Disc) : ℂ)‖ ≤ 1 / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  change ‖(((2 * (k : ℝ) - n + 1) / (2 * n) : ℝ) : ℂ)‖ ≤ 1 / 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

/-- The bound asked by `DiscMappingClass.fullTwist`: the standard points lie in `‖z‖ ≤ 3/4`, for
every `n`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem standardPoints_norm_le (n : ℕ) : ∀ z ∈ standardPoints n, ‖(z : ℂ)‖ ≤ 3 / 4 := by
  classical
  intro z hz
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
  linarith [norm_standardPoint_le_half n k]

/-- The full twist `Δ²` in the braid group on `n` strands in geometric form: the class in
`MappingClassBraidGroup n` of the Dehn twist about the collar `3/4 < ‖z‖ < 1` of the boundary
circle (`DiscMappingClass.fullTwist` at the standard points, whose bound is
`standardPoints_norm_le`). The source gives a geometric description of the full twist, which
this definition follows. The source states no direction: the left twist, one full
counter-clockwise turn (`dehnTwist_collar_radialArc`), is this library's choice; no comparison
with the presented group's `Δ²` is declared. For `n ≤ 1` the class is the identity. The
collar's core curve is parallel to `∂D`, not equal to it.
See more: bigelow-braid-groups-linear, §3.3, p. 10.
Catalogue: qt-def-full-twist-braid. -/
def MappingClassBraidGroup.fullTwist (n : ℕ) : MappingClassBraidGroup n :=
  DiscMappingClass.fullTwist (standardPoints n) (standardPoints_norm_le n)

/-- The angle profile of the collar twist, in turns: `κ(r) = clamp((8r - 7) / (8 - 8r), 0, 1)`
for `r < 1`, written with `max (8 - 8r) (1/2)` in the denominator so that it is continuous on all
of `ℝ` (equal to `0` for `r ≤ 7/8`, to `1` for `r ≥ 15/16`). On the collar it is
`clamp(collarRadiusInv r, 0, 1)`, the amount by which `Homeomorph.annulusTwist` turns.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
def collarTwistAngle (r : ℝ) : ℝ := max 0 (min ((8 * r - 7) / max (8 - 8 * r) (1 / 2)) 1)

/-- The denominator of `collarTwistAngle` is positive.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem collarTwistAngle_denom_pos (r : ℝ) : 0 < max (8 - 8 * r) (1 / 2) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- `collarTwistAngle` is continuous.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem continuous_collarTwistAngle : Continuous collarTwistAngle :=
  continuous_const.max (Continuous.min ((by fun_prop : Continuous fun r : ℝ => 8 * r - 7).div
    (by fun_prop) fun r => (collarTwistAngle_denom_pos r).ne') continuous_const)

/-- `collarTwistAngle` vanishes on `r ≤ 7/8`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem collarTwistAngle_of_le {r : ℝ} (hr : r ≤ 7 / 8) : collarTwistAngle r = 0 := by
  unfold collarTwistAngle
  have : (8 * r - 7) / max (8 - 8 * r) (1 / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (collarTwistAngle_denom_pos r).le
  rw [max_eq_left (min_le_of_left_le this)]

/-- `collarTwistAngle` is `1` on `r ≥ 15/16`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem collarTwistAngle_of_ge {r : ℝ} (hr : 15 / 16 ≤ r) : collarTwistAngle r = 1 := by
  unfold collarTwistAngle
  have hd : max (8 - 8 * r) (1 / 2) = 1 / 2 := max_eq_right (by linarith)
  rw [hd, min_eq_right (by rw [le_div_iff₀ (by norm_num)]; linarith), max_eq_right zero_le_one]

/-- On the collar, `collarTwistAngle` is the clamped collar coordinate:
`κ(collarRadius t) = clamp(t, 0, 1)`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem collarTwistAngle_collarRadius (t : ℝ) :
    collarTwistAngle (collarRadius t) = max 0 (min t 1) := by
  have h : 0 < 1 + |t| := by positivity
  unfold collarTwistAngle collarRadius
  rw [show 8 * (7 / 8 + t / (1 + |t|) / 8) - 7 = t / (1 + |t|) by ring,
    show 8 - 8 * (7 / 8 + t / (1 + |t|) / 8) = 1 - t / (1 + |t|) by ring]
  rcases le_total t 0 with ht | ht
  · have hu : t / (1 + |t|) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht h.le
    have : t / (1 + |t|) / max (1 - t / (1 + |t|)) (1 / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hu (le_trans (by norm_num) (le_max_right _ _))
    rw [max_eq_left (min_le_of_left_le this), max_eq_left (min_le_of_left_le ht)]
  · rw [abs_of_nonneg ht]
    have h1 : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
    rw [h1]
    rcases le_total t 1 with ht1 | ht1
    · have h2 : (1 / 2 : ℝ) ≤ 1 / (1 + t) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      rw [max_eq_left h2, show t / (1 + t) / (1 / (1 + t)) = t by field_simp, min_eq_left ht1,
        max_eq_right ht]
    · have h2 : 1 / (1 + t) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h3 : (1 : ℝ) ≤ t / (1 + t) / (1 / 2) := by
        rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by linarith)]
        linarith
      rw [max_eq_right h2, min_eq_right h3, min_eq_right ht1]

/-- A point of the model annulus, read in `ℂ` through the collar map: `r(t) e^{2πiθ}`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_collarHomeo (p : UnitAddCircle × ℝ) :
    (((collarHomeo p : collar) : Disc) : ℂ) =
      (collarRadius p.2 : ℂ) * (AddCircle.toCircle p.1 : ℂ) :=
  rfl

/-- The image under `e^{2πi ·}` of a real number, read through `AddCircle.toCircle`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_toCircle_coe (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

/-- The Dehn twist about the collar turns a point `r(t) e^{2πiθ}` of the collar to
`r(t) e^{2πi(θ + clamp(t, 0, 1))}`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem dehnTwist_collarHomeo (p : UnitAddCircle × ℝ) :
    Homeomorph.dehnTwist isOpenEmbedding_collar ((collarHomeo p : collar) : Disc) =
      ((collarHomeo (p.1 + ((max 0 (min p.2 1) : ℝ) : UnitAddCircle), p.2) : collar) : Disc) :=
  isOpenEmbedding_collar.injective.extend_apply _ _ p

/-- The collar twist in closed form: `T z = z · e^{2πi κ(‖z‖)}` for every point `z` of the disc,
with `κ = collarTwistAngle`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem dehnTwist_collar_eq (z : Disc) :
    ((Homeomorph.dehnTwist isOpenEmbedding_collar z : Disc) : ℂ) =
      z * Complex.exp (((2 * Real.pi * collarTwistAngle ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I) := by
  by_cases hz : z ∈ collar
  · obtain ⟨p, hp⟩ : ∃ p, ((collarHomeo p : collar) : Disc) = z :=
      ⟨collarHomeo.symm ⟨z, hz⟩, by rw [Homeomorph.apply_symm_apply]⟩
    subst hp
    rw [dehnTwist_collarHomeo]
    change (collarRadius p.2 : ℂ) *
        (AddCircle.toCircle (p.1 + ((max 0 (min p.2 1) : ℝ) : UnitAddCircle)) : ℂ) =
      (collarRadius p.2 : ℂ) * (AddCircle.toCircle p.1 : ℂ) * Complex.exp (((2 * Real.pi *
        collarTwistAngle ‖(collarRadius p.2 : ℂ) * (AddCircle.toCircle p.1 : ℂ)‖ : ℝ) : ℂ) *
          Complex.I)
    rw [norm_collarRadius_mul, collarTwistAngle_collarRadius, AddCircle.toCircle_add,
      Circle.coe_mul, coe_toCircle_coe]
    ring
  · rw [DiscMappingClass.dehnTwist_collar_apply z hz]
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h2 : ¬(3 / 4 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1) := hz
    rcases le_or_gt ‖(z : ℂ)‖ (3 / 4) with h | h
    · rw [collarTwistAngle_of_le (by linarith)]
      simp
    · have h' : ‖(z : ℂ)‖ = 1 := le_antisymm h1 (not_lt.1 fun h'' => h2 ⟨h, h''⟩)
      rw [h', collarTwistAngle_of_ge (by norm_num)]
      push_cast
      rw [mul_one, Complex.exp_two_pi_mul_I, mul_one]

/-- The sense and the amount of the full twist: the radial arc `t ↦ r(t) e^{2πiθ}`
(`t ∈ [0, 1]`, `r = collarRadius` increasing) across the twisting band goes to the arc
`t ↦ r(t) e^{2πi(θ + t)}`. Its continuous angle `2π(θ + t)` increases by `+2π` from `t = 0` to
`t = 1`: one full counter-clockwise turn as the arc runs outward, i.e. the left twist for the
counter-clockwise orientation of `ℂ`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem dehnTwist_collar_radialArc (θ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((Homeomorph.dehnTwist isOpenEmbedding_collar
        ((collarHomeo ((θ : UnitAddCircle), t) : collar) : Disc) : Disc) : ℂ) =
      (collarRadius t : ℂ) * Complex.exp (((2 * Real.pi * (θ + t) : ℝ) : ℂ) * Complex.I) := by
  rw [dehnTwist_collarHomeo, coe_collarHomeo, min_eq_left ht1, max_eq_right ht0,
    ← QuotientAddGroup.mk_add, coe_toCircle_coe]

/-- The radial spin `z ↦ z · e^{2πi α(‖z‖)}` of the disc, for a continuous profile `α` (in
turns); its inverse spins by `-α`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
def spinDisc (α : ℝ → ℝ) (hα : Continuous α) : Disc ≃ₜ Disc where
  toFun z := ⟨z * Complex.exp (((2 * Real.pi * α ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_closedBall_zero_iff.1 z.2⟩
  invFun z := ⟨z * Complex.exp (((-(2 * Real.pi * α ‖(z : ℂ)‖) : ℝ) : ℂ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_closedBall_zero_iff.1 z.2⟩
  left_inv z := by
    apply Subtype.ext
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [mul_assoc, ← Complex.exp_add]
    simp [Complex.ofReal_neg]
  right_inv z := by
    apply Subtype.ext
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [mul_assoc, ← Complex.exp_add]
    simp [Complex.ofReal_neg]
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The value of `spinDisc`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_spinDisc_apply (α : ℝ → ℝ) (hα : Continuous α) (z : Disc) :
    ((spinDisc α hα z : Disc) : ℂ) =
      z * Complex.exp (((2 * Real.pi * α ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I) :=
  rfl

/-- The isotopy of the unpunctured disc, relative to `∂D`, from the identity to the collar twist:
`H(s, z) = z · e^{2πi s (κ(‖z‖) - 1)}`, every stage a homeomorphism (`spinDisc`) fixing the
boundary circle (the facts follow below). A point of `‖z‖ ≤ 7/8` moves along
`z e^{-2πis}`. Its reverse (`ContinuousMap.Homotopy.symm`) is the isotopy that undoes the twist.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
def collarTwistIsotopy :
    ContinuousMap.Homotopy ((Homeomorph.refl Disc : Disc ≃ₜ Disc) : C(Disc, Disc))
      ((Homeomorph.dehnTwist isOpenEmbedding_collar : Disc ≃ₜ Disc) : C(Disc, Disc)) where
  toFun p := spinDisc (fun r => (p.1 : ℝ) * (collarTwistAngle r - 1))
    (continuous_const.mul (continuous_collarTwistAngle.sub continuous_const)) p.2
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun p : unitInterval × Disc => collarTwistAngle ‖((p.2 : Disc) : ℂ)‖ :=
      continuous_collarTwistAngle.comp (by fun_prop)
    change Continuous fun p : unitInterval × Disc => ((p.2 : Disc) : ℂ) * Complex.exp
      (((2 * Real.pi * ((p.1 : ℝ) * (collarTwistAngle ‖((p.2 : Disc) : ℂ)‖ - 1)) : ℝ) : ℂ) *
        Complex.I)
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    change (z : ℂ) * Complex.exp (((2 * Real.pi * ((0 : ℝ) * _)) : ℝ) * Complex.I) = z
    simp
  map_one_left z := by
    apply Subtype.ext
    change (z : ℂ) * Complex.exp (((2 * Real.pi * ((1 : ℝ) * (collarTwistAngle ‖(z : ℂ)‖ - 1)) :
      ℝ) : ℂ) * Complex.I) = ((Homeomorph.dehnTwist isOpenEmbedding_collar z : Disc) : ℂ)
    rw [dehnTwist_collar_eq]
    congr 1
    rw [show ((2 * Real.pi * ((1 : ℝ) * (collarTwistAngle ‖(z : ℂ)‖ - 1)) : ℝ) : ℂ) *
        Complex.I = (((2 * Real.pi * collarTwistAngle ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I) -
          2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- The value of `collarTwistIsotopy`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_collarTwistIsotopy_apply (s : unitInterval) (z : Disc) :
    ((collarTwistIsotopy (s, z) : Disc) : ℂ) = z * Complex.exp
      (((2 * Real.pi * ((s : ℝ) * (collarTwistAngle ‖(z : ℂ)‖ - 1)) : ℝ) : ℂ) * Complex.I) :=
  rfl

/-- Every stage of `collarTwistIsotopy` is a homeomorphism of the disc.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem isHomeomorph_collarTwistIsotopy (s : unitInterval) :
    IsHomeomorph fun z => collarTwistIsotopy (s, z) :=
  (spinDisc (fun r => (s : ℝ) * (collarTwistAngle r - 1))
    (continuous_const.mul (continuous_collarTwistAngle.sub continuous_const))).isHomeomorph

/-- Every stage of `collarTwistIsotopy` fixes the boundary circle.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem collarTwistIsotopy_apply_of_norm_eq_one (s : unitInterval) (z : Disc)
    (hz : ‖(z : ℂ)‖ = 1) : collarTwistIsotopy (s, z) = z := by
  apply Subtype.ext
  rw [coe_collarTwistIsotopy_apply, hz, collarTwistAngle_of_ge (by norm_num)]
  simp

/-- Along `collarTwistIsotopy` a point of `‖z‖ ≤ 7/8` moves along `z e^{-2πis}`: the isotopy
from the identity to the twist turns the inner disc once clockwise.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_collarTwistIsotopy_apply_of_norm_le (s : unitInterval) (z : Disc)
    (hz : ‖(z : ℂ)‖ ≤ 7 / 8) :
    ((collarTwistIsotopy (s, z) : Disc) : ℂ) =
      z * Complex.exp (((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I) := by
  rw [coe_collarTwistIsotopy_apply, collarTwistAngle_of_le hz]
  congr 2
  push_cast
  ring

/-- The standard point of one strand is the centre `0`.
See more: bigelow-braid-groups-linear, §1.1, p. 1.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_standardPoint_one (k : Fin 1) : ((standardPoint 1 k : Disc) : ℂ) = 0 := by
  have hk : (k : ℕ) = 0 := Fin.val_eq_zero k
  change (((2 * ((k : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) / (2 * ((1 : ℕ) : ℝ)) : ℝ) : ℂ) = 0
  rw [hk]
  norm_num

/-- For `n ≤ 1` the full twist is the identity class: `collarTwistIsotopy` fixes `∂D` and the
standard points (none, or the centre), so the twist lies in `I(D, P)`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem MappingClassBraidGroup.fullTwist_eq_one {n : ℕ} (hn : n ≤ 1) :
    MappingClassBraidGroup.fullTwist n = 1 := by
  classical
  refine (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ?_)
  refine ⟨collarTwistIsotopy, isHomeomorph_collarTwistIsotopy, fun s z hz => ?_⟩
  rcases hz with hz | hz
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    obtain rfl : n = 1 := le_antisymm hn (Fin.pos k)
    apply Subtype.ext
    rw [coe_collarTwistIsotopy_apply, coe_standardPoint_one, zero_mul]
  · exact collarTwistIsotopy_apply_of_norm_eq_one s z hz

end Braid
