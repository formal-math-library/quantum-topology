import Canon.Topology.Knot.Braid.MappingClass.FullTwist
import Canon.Models.GeometricBraid

noncomputable section

namespace Braid.FullTwistChecks

open Set Braid Braid.DiscMappingClass ConfigBraid

/-- The first standard point of two strands is `-1/4`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_standardPoint_two_zero : ((standardPoint 2 0 : Disc) : ℂ) = -1 / 4 := by
  change (((2 * (((0 : Fin 2) : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = _
  push_cast
  norm_num

/-- The second standard point of two strands is `1/4`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_standardPoint_two_one : ((standardPoint 2 1 : Disc) : ℂ) = 1 / 4 := by
  change (((2 * (((1 : Fin 2) : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = _
  push_cast
  norm_num

/-- The standard points of two strands have norm `1/4`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem norm_standardPoint_two (k : Fin 2) : ‖((standardPoint 2 k : Disc) : ℂ)‖ = 1 / 4 := by
  fin_cases k
  · change ‖((standardPoint 2 0 : Disc) : ℂ)‖ = 1 / 4
    rw [coe_standardPoint_two_zero]
    norm_num
  · change ‖((standardPoint 2 1 : Disc) : ℂ)‖ = 1 / 4
    rw [coe_standardPoint_two_one]
    norm_num

/-- Distinct indices give distinct standard points.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem standardPoint_injective (n : ℕ) : Function.Injective (standardPoint n) := by
  intro a b h
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos a)
  have h' := congrArg (fun z : Disc => (z : ℂ).re) h
  change (2 * ((a : ℕ) : ℝ) - n + 1) / (2 * n) = (2 * ((b : ℕ) : ℝ) - n + 1) / (2 * n) at h'
  rw [div_left_inj' (by positivity)] at h'
  exact Fin.ext (by exact_mod_cast (by linarith : ((a : ℕ) : ℝ) = b))

/-- The standard points, as a set, are the range of `standardPoint`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_standardPoints (n : ℕ) :
    ((standardPoints n : Finset Disc) : Set Disc) = range (standardPoint n) := by
  classical
  unfold standardPoints
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

/-- The bound at three strands, at the outermost point `-1/3`: inside `3/4`, and the standing
bound `1/2` of the module is attained only in the limit (here `1/3 < 1/2`).
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem standardPoint_three_zero :
    ((standardPoint 3 0 : Disc) : ℂ) = -1 / 3 ∧ ‖((standardPoint 3 0 : Disc) : ℂ)‖ ≤ 3 / 4 := by
  have h : ((standardPoint 3 0 : Disc) : ℂ) = -1 / 3 := by
    change (((2 * (((0 : Fin 3) : ℕ) : ℝ) - ((3 : ℕ) : ℝ) + 1) / (2 * ((3 : ℕ) : ℝ)) : ℝ) : ℂ) = _
    push_cast
    norm_num
  refine ⟨h, ?_⟩
  exact standardPoints_norm_le 3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- With no strand the full twist is the identity class.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem fullTwist_zero : MappingClassBraidGroup.fullTwist 0 = 1 :=
  MappingClassBraidGroup.fullTwist_eq_one (Nat.zero_le 1)

/-- With one strand the full twist is the identity class.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem fullTwist_one : MappingClassBraidGroup.fullTwist 1 = 1 :=
  MappingClassBraidGroup.fullTwist_eq_one le_rfl

/-- The full twist fixes the standard points: its permutation of them is trivial (it is a pure
braid), for every `n`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem perm_fullTwist (n : ℕ) : perm _ (MappingClassBraidGroup.fullTwist n) = 1 := by
  refine Equiv.ext fun x => Subtype.ext ?_
  exact dehnTwist_collar_apply x fun h => absurd (standardPoints_norm_le n x x.2) (not_le.2 h.1)

/-- The profile at `r = 29/32` is `1/3` of a turn (not the linear `1/4` of `8r - 7`, and not
`0` or `1`): the twist is spread non-linearly across `7/8 ≤ r ≤ 15/16`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem collarTwistAngle_values :
    collarTwistAngle (29 / 32) = 1 / 3 ∧ collarTwistAngle (1 / 2) = 0 ∧
      collarTwistAngle 1 = 1 := by
  refine ⟨?_, collarTwistAngle_of_le (by norm_num), collarTwistAngle_of_ge (by norm_num)⟩
  unfold collarTwistAngle
  rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 8 - 8 * (29 / 32))]
  norm_num

/-- A spin by a quarter turn sends `1/2` to `i/2`: `spinDisc` turns counter-clockwise.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem spinDisc_quarter :
    ((spinDisc (fun _ => 1 / 4) continuous_const ⟨1 / 2, by norm_num⟩ : Disc) : ℂ) =
      Complex.I / 2 := by
  rw [coe_spinDisc_apply]
  change (1 / 2 : ℂ) * Complex.exp (((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I) = _
  rw [show ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  ring

/-- Spins compose by adding their profiles.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem spinDisc_apply_spinDisc (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (z : Disc) :
    spinDisc α hα (spinDisc β hβ z) = spinDisc (fun r => α r + β r) (hα.add hβ) z := by
  apply Subtype.ext
  simp only [coe_spinDisc_apply]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Profiles that differ by a whole turn give the same spin.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem spinDisc_sub_one (α β : ℝ → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (h : ∀ r, β r = α r - 1) (z : Disc) : spinDisc β hβ z = spinDisc α hα z := by
  apply Subtype.ext
  rw [coe_spinDisc_apply, coe_spinDisc_apply, h]
  congr 1
  rw [show (((2 * Real.pi * (α ‖(z : ℂ)‖ - 1)) : ℝ) : ℂ) * Complex.I =
      (((2 * Real.pi * α ‖(z : ℂ)‖) : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I by
        push_cast; ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- The collar twist is the spin with profile `collarTwistAngle`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem dehnTwist_collar_eq_spinDisc :
    Homeomorph.dehnTwist isOpenEmbedding_collar =
      spinDisc collarTwistAngle continuous_collarTwistAngle :=
  Homeomorph.ext fun z => Subtype.ext (dehnTwist_collar_eq z)

/-- A spin whose profile vanishes at `1` and at the norms of the points of `P`, and which lies in
`H(D, P)`, is isotopic to the identity relative to `P ∪ ∂D` (scale the profile down to `0`).
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem mk_spinDisc_eq_one {P : Finset Disc} (β : ℝ → ℝ) (hβ : Continuous β) (h1 : β 1 = 0)
    (hP : ∀ z ∈ P, β ‖(z : ℂ)‖ = 0) (hmem : spinDisc β hβ ∈ discHomeo P) :
    (QuotientGroup.mk ⟨spinDisc β hβ, hmem⟩ : DiscMappingClass P) = 1 := by
  refine (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ?_)
  have hc : Continuous fun p : unitInterval × Disc => β ‖((p.2 : Disc) : ℂ)‖ :=
    hβ.comp (by fun_prop)
  refine ⟨{ toFun := fun p => spinDisc (fun r => (p.1 : ℝ) * β r) (continuous_const.mul hβ) p.2
            continuous_toFun := ?_
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ },
    fun s => (spinDisc (fun r => (s : ℝ) * β r) (continuous_const.mul hβ)).isHomeomorph,
    fun s z hz => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    change Continuous fun p : unitInterval × Disc => ((p.2 : Disc) : ℂ) * Complex.exp
      (((2 * Real.pi * ((p.1 : ℝ) * β ‖((p.2 : Disc) : ℂ)‖) : ℝ) : ℂ) * Complex.I)
    fun_prop
  · apply Subtype.ext
    change (z : ℂ) * Complex.exp (((2 * Real.pi * ((0 : ℝ) * β ‖(z : ℂ)‖) : ℝ) : ℂ) *
      Complex.I) = z
    simp
  · apply Subtype.ext
    change (z : ℂ) * Complex.exp (((2 * Real.pi * ((1 : ℝ) * β ‖(z : ℂ)‖) : ℝ) : ℂ) *
      Complex.I) = ((spinDisc β hβ z : Disc) : ℂ)
    rw [coe_spinDisc_apply, one_mul]
  · apply Subtype.ext
    change (z : ℂ) * Complex.exp (((2 * Real.pi * ((s : ℝ) * β ‖(z : ℂ)‖) : ℝ) : ℂ) *
      Complex.I) = z
    rcases hz with hz | hz
    · rw [hP z hz]
      simp
    · rw [hz, h1]
      simp

/-- The half-turn profile, in turns: `1/2` for `r ≤ 1/2`, falling linearly to `0` at `r = 3/4`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
def halfProfile (r : ℝ) : ℝ := min 1 (max 0 (3 - 4 * r)) / 2

/-- `halfProfile` is continuous.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem continuous_halfProfile : Continuous halfProfile :=
  (continuous_const.min (continuous_const.max (by fun_prop))).div_const _

/-- `halfProfile` is `1/2` on `r ≤ 1/2`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem halfProfile_of_le {r : ℝ} (hr : r ≤ 1 / 2) : halfProfile r = 1 / 2 := by
  unfold halfProfile
  rw [min_eq_left (le_max_of_le_right (by linarith))]

/-- `halfProfile` vanishes at `1`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem halfProfile_one : halfProfile 1 = 0 := by
  unfold halfProfile
  norm_num

/-- The counter-clockwise half turn: the spin by `halfProfile`; on `‖z‖ ≤ 1/2` it is `z ↦ -z`,
reached through `z e^{πis}` (`s ∈ [0, 1]`), i.e. counter-clockwise.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
def ccwHalfTurn : Disc ≃ₜ Disc := spinDisc halfProfile continuous_halfProfile

/-- On `‖z‖ ≤ 1/2` the half turn is `z ↦ -z`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem ccwHalfTurn_apply_of_le (z : Disc) (hz : ‖(z : ℂ)‖ ≤ 1 / 2) :
    ((ccwHalfTurn z : Disc) : ℂ) = -z := by
  change (z : ℂ) * Complex.exp (((2 * Real.pi * halfProfile ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I) = _
  rw [halfProfile_of_le hz, show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I]
  ring

/-- The half turn fixes the boundary circle.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem ccwHalfTurn_apply_of_norm_eq_one (z : Disc) (hz : ‖(z : ℂ)‖ = 1) : ccwHalfTurn z = z := by
  apply Subtype.ext
  change (z : ℂ) * Complex.exp (((2 * Real.pi * halfProfile ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I) = _
  rw [hz, halfProfile_one]
  simp

/-- The half turn exchanges the two standard points.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem ccwHalfTurn_standardPoint_two (k : Fin 2) :
    ccwHalfTurn (standardPoint 2 k) = standardPoint 2 k.rev := by
  apply Subtype.ext
  rw [ccwHalfTurn_apply_of_le _ (by rw [norm_standardPoint_two]; norm_num)]
  fin_cases k
  · change -((standardPoint 2 0 : Disc) : ℂ) = ((standardPoint 2 1 : Disc) : ℂ)
    rw [coe_standardPoint_two_zero, coe_standardPoint_two_one]
    ring
  · change -((standardPoint 2 1 : Disc) : ℂ) = ((standardPoint 2 0 : Disc) : ℂ)
    rw [coe_standardPoint_two_zero, coe_standardPoint_two_one]
    ring

/-- The half turn lies in `H(D, P)` at the two standard points.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem ccwHalfTurn_mem : ccwHalfTurn ∈ discHomeo (standardPoints 2) := by
  refine ⟨?_, ccwHalfTurn_apply_of_norm_eq_one⟩
  rw [coe_standardPoints, ← range_comp]
  have : (ccwHalfTurn ∘ standardPoint 2) = standardPoint 2 ∘ Fin.revPerm := by
    funext k
    exact ccwHalfTurn_standardPoint_two k
  rw [this, range_comp, Fin.revPerm.range_eq_univ, image_univ]

/-- The class of the counter-clockwise half turn in the braid group on two strands.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
def ccwHalfTurnClass : MappingClassBraidGroup 2 :=
  QuotientGroup.mk ⟨ccwHalfTurn, ccwHalfTurn_mem⟩

/-- The forward push: along the isotopy `s ↦ spin by s · halfProfile` from the identity to
`ccwHalfTurn`, the two standard points, read through the chart `z ↦ 2z + 1/2`, trace exactly the
counter-clockwise half turn `g_1 = halfTurnTwo` of the braid group's side.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem halfTurnTwo_eq_chart_push (s : unitInterval) :
    ∃ h : Function.Injective fun k : Fin 2 => 2 * ((spinDisc (fun r => (s : ℝ) * halfProfile r)
        (continuous_const.mul continuous_halfProfile) (standardPoint 2 k) : Disc) : ℂ) + 1 / 2,
      halfTurnTwo s = Quot.mk _ ⟨_, h⟩ := by
  have hv : ∀ k : Fin 2, 2 * ((spinDisc (fun r => (s : ℝ) * halfProfile r)
      (continuous_const.mul continuous_halfProfile) (standardPoint 2 k) : Disc) : ℂ) + 1 / 2 =
        halfTurnPoints 2 0 s k := by
    intro k
    rw [coe_spinDisc_apply, norm_standardPoint_two, halfProfile_of_le (by norm_num),
      show ((2 * Real.pi * ((s : ℝ) * (1 / 2)) : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I * (s : ℝ) by push_cast; ring]
    fin_cases k
    · change 2 * (((standardPoint 2 0 : Disc) : ℂ) * _) + 1 / 2 = halfTurnPoints 2 0 s 0
      rw [coe_standardPoint_two_zero, (halfTurnPoints_two s).1]
      ring
    · change 2 * (((standardPoint 2 1 : Disc) : ℂ) * _) + 1 / 2 = halfTurnPoints 2 0 s 1
      rw [coe_standardPoint_two_one, (halfTurnPoints_two s).2]
      ring
  have hf : (fun k : Fin 2 => 2 * ((spinDisc (fun r => (s : ℝ) * halfProfile r)
      (continuous_const.mul continuous_halfProfile) (standardPoint 2 k) : Disc) : ℂ) + 1 / 2) =
        halfTurnPoints 2 0 s := funext hv
  refine ⟨hf ▸ halfTurnPoints_two_injective s, ?_⟩
  change Quot.mk _ (⟨halfTurnPoints 2 0 s, halfTurnPoints_two_injective s⟩ :
    {f : Fin 2 → ℂ // Function.Injective f}) = _
  exact congrArg (Quot.mk _) (Subtype.ext hf.symm)

/-- The forward push ends at the half turn: at `s = 1` the spin is `ccwHalfTurn`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem spinDisc_one_halfProfile :
    spinDisc (fun r => ((1 : unitInterval) : ℝ) * halfProfile r)
      (continuous_const.mul continuous_halfProfile) = ccwHalfTurn :=
  Homeomorph.ext fun z => Subtype.ext (by
    rw [coe_spinDisc_apply]
    change _ = (z : ℂ) * Complex.exp (((2 * Real.pi * halfProfile ‖(z : ℂ)‖ : ℝ) : ℂ) *
      Complex.I)
    simp)

/-- The sense: the representative of the full twist turns the collar point `r(1/4) > 0` by a
quarter turn counter-clockwise, to `r(1/4) · i` (the clockwise reading would give `-r(1/4) i`).
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem dehnTwist_collar_quarter :
    ((Homeomorph.dehnTwist isOpenEmbedding_collar
        ((collarHomeo (((0 : ℝ) : UnitAddCircle), 1 / 4) : collar) : Disc) : Disc) : ℂ) =
      (collarRadius (1 / 4) : ℂ) * Complex.I := by
  rw [dehnTwist_collar_radialArc 0 (by norm_num) (by norm_num),
    show ((2 * Real.pi * (0 + 1 / 4) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- In the braid group on two strands the full twist is the inverse square of the class of the
counter-clockwise half turn: `[T] · [H]² = 1`. (The product `H ∘ H ∘ T` is the spin by
`2 · halfProfile + κ - 1`, whose profile vanishes at the standard points and at `1`.)
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem ccwHalfTurnClass_sq_mul_fullTwist :
    ccwHalfTurnClass * ccwHalfTurnClass * MappingClassBraidGroup.fullTwist 2 = 1 := by
  set β : ℝ → ℝ := fun r => halfProfile r + halfProfile r + collarTwistAngle r - 1 with hβdef
  have hβ : Continuous β :=
    (((continuous_halfProfile.add continuous_halfProfile).add continuous_collarTwistAngle).sub
      continuous_const)
  have e : ((⟨ccwHalfTurn, ccwHalfTurn_mem⟩ * ⟨ccwHalfTurn, ccwHalfTurn_mem⟩ *
      ⟨Homeomorph.dehnTwist isOpenEmbedding_collar,
        dehnTwist_collar_mem (standardPoints_norm_le 2)⟩ : discHomeo (standardPoints 2)) :
          Disc ≃ₜ Disc) = spinDisc β hβ := by
    refine Homeomorph.ext fun z => ?_
    change ccwHalfTurn (ccwHalfTurn (Homeomorph.dehnTwist isOpenEmbedding_collar z)) = _
    rw [dehnTwist_collar_eq_spinDisc]
    unfold ccwHalfTurn
    rw [spinDisc_apply_spinDisc, spinDisc_apply_spinDisc]
    exact (spinDisc_sub_one _ β _ hβ (fun r => rfl) z).symm
  have hmem : spinDisc β hβ ∈ discHomeo (standardPoints 2) := e ▸ Subtype.prop _
  have h1 : β 1 = 0 := by
    simp only [hβdef, halfProfile_one, collarTwistAngle_of_ge (by norm_num : (15 / 16 : ℝ) ≤ 1)]
    norm_num
  have hP : ∀ z ∈ standardPoints 2, β ‖(z : ℂ)‖ = 0 := by
    classical
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hβdef, norm_standardPoint_two, halfProfile_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
      collarTwistAngle_of_le (by norm_num : (1 / 4 : ℝ) ≤ 7 / 8)]
    norm_num
  rw [← mk_spinDisc_eq_one β hβ h1 hP hmem]
  unfold ccwHalfTurnClass MappingClassBraidGroup.fullTwist DiscMappingClass.fullTwist
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  exact congrArg _ (Subtype.ext e)

/-- The same, solved: the full twist on two strands is `[H]⁻²`, `H` the counter-clockwise half
turn.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem fullTwist_two_eq : MappingClassBraidGroup.fullTwist 2 = (ccwHalfTurnClass ^ 2)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [pow_two]
  exact ccwHalfTurnClass_sq_mul_fullTwist

/-- At two strands the full twist commutes with the class of the half turn (a partial check of
centrality: the general statement is not proved here).
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem fullTwist_two_commute :
    Commute (MappingClassBraidGroup.fullTwist 2) ccwHalfTurnClass := by
  rw [fullTwist_two_eq]
  exact ((Commute.refl ccwHalfTurnClass).pow_left 2).inv_left

/-- Along the isotopy that undoes the twist, a standard point of two strands moves along
`p e^{2πis}`: counter-clockwise, once.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem coe_untwist_standardPoint_two (s : unitInterval) (k : Fin 2) :
    ((collarTwistIsotopy.symm (s, standardPoint 2 k) : Disc) : ℂ) =
      ((standardPoint 2 k : Disc) : ℂ) *
        Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
  change ((collarTwistIsotopy (unitInterval.symm s, standardPoint 2 k) : Disc) : ℂ) = _
  rw [coe_collarTwistIsotopy_apply_of_norm_le _ _ (by rw [norm_standardPoint_two]; norm_num),
    unitInterval.coe_symm_eq]
  congr 1
  rw [show ((-(2 * Real.pi * (1 - (s : ℝ))) : ℝ) : ℂ) * Complex.I =
      (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) - 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- The comparison with the braid group's side, in the page's convention (the push of the points
along the isotopy that undoes the twist, in the unpunctured disc): read through the chart
`z ↦ 2z + 1/2`, the two standard points trace `g_1 · g_1 = halfTurnTwo.trans halfTurnTwo`, the
square of the counter-clockwise half turn to which `toFundamentalGroupTwo` sends `σ_1`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem trans_halfTurnTwo_eq_chart_untwist (s : unitInterval) :
    ∃ h : Function.Injective fun k : Fin 2 =>
        2 * ((collarTwistIsotopy.symm (s, standardPoint 2 k) : Disc) : ℂ) + 1 / 2,
      (halfTurnTwo.trans halfTurnTwo) s = Quot.mk _ ⟨_, h⟩ := by
  have hinj : Function.Injective fun k : Fin 2 =>
      2 * ((collarTwistIsotopy.symm (s, standardPoint 2 k) : Disc) : ℂ) + 1 / 2 := by
    intro a b hab
    have hab' : ((collarTwistIsotopy.symm (s, standardPoint 2 a) : Disc) : ℂ) =
        ((collarTwistIsotopy.symm (s, standardPoint 2 b) : Disc) : ℂ) := by
      have := hab
      simp only at this
      linear_combination this / 2
    have hs := (isHomeomorph_collarTwistIsotopy (unitInterval.symm s)).injective
      (Subtype.ext hab')
    exact standardPoint_injective 2 hs
  refine ⟨hinj, ?_⟩
  set e := Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) with he
  have v0 : 2 * ((collarTwistIsotopy.symm (s, standardPoint 2 0) : Disc) : ℂ) + 1 / 2 =
      1 / 2 - e / 2 := by
    rw [coe_untwist_standardPoint_two, coe_standardPoint_two_zero]
    ring
  have v1 : 2 * ((collarTwistIsotopy.symm (s, standardPoint 2 1) : Disc) : ℂ) + 1 / 2 =
      1 / 2 + e / 2 := by
    rw [coe_untwist_standardPoint_two, coe_standardPoint_two_one]
    ring
  rw [Path.trans_apply]
  split_ifs with h
  · change Quot.mk _ (⟨halfTurnPoints 2 0 _, halfTurnPoints_two_injective _⟩ :
      {f : Fin 2 → ℂ // Function.Injective f}) = _
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun k => ?_))
    have hE : Complex.exp (Real.pi * Complex.I * ((2 * (s : ℝ) : ℝ) : ℂ)) = e := by
      rw [he]
      congr 1
      push_cast
      ring
    fin_cases k
    · change halfTurnPoints 2 0 _ 0 =
        2 * ((collarTwistIsotopy.symm (s, standardPoint 2 0) : Disc) : ℂ) + 1 / 2
      rw [v0, (halfTurnPoints_two _).1]
      change 1 / 2 - Complex.exp (Real.pi * Complex.I * ((2 * (s : ℝ) : ℝ) : ℂ)) / 2 = _
      rw [hE]
    · change halfTurnPoints 2 0 _ 1 =
        2 * ((collarTwistIsotopy.symm (s, standardPoint 2 1) : Disc) : ℂ) + 1 / 2
      rw [v1, (halfTurnPoints_two _).2]
      change 1 / 2 + Complex.exp (Real.pi * Complex.I * ((2 * (s : ℝ) : ℝ) : ℂ)) / 2 = _
      rw [hE]
  · change Quot.mk _ (⟨halfTurnPoints 2 0 _, halfTurnPoints_two_injective _⟩ :
      {f : Fin 2 → ℂ // Function.Injective f}) = _
    apply Quot.sound
    refine ⟨Equiv.swap 0 1, funext fun k => ?_⟩
    have hE : Complex.exp (Real.pi * Complex.I * ((2 * (s : ℝ) - 1 : ℝ) : ℂ)) = -e := by
      rw [he, show Real.pi * Complex.I * ((2 * (s : ℝ) - 1 : ℝ) : ℂ) =
          ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    fin_cases k
    · change 2 * ((collarTwistIsotopy.symm (s, standardPoint 2 0) : Disc) : ℂ) + 1 / 2 =
        halfTurnPoints 2 0 _ 1
      rw [v0, (halfTurnPoints_two _).2]
      change _ = 1 / 2 + Complex.exp (Real.pi * Complex.I * ((2 * (s : ℝ) - 1 : ℝ) : ℂ)) / 2
      rw [hE]
      ring
    · change 2 * ((collarTwistIsotopy.symm (s, standardPoint 2 1) : Disc) : ℂ) + 1 / 2 =
        halfTurnPoints 2 0 _ 0
      rw [v1, (halfTurnPoints_two _).1]
      change _ = 1 / 2 - Complex.exp (Real.pi * Complex.I * ((2 * (s : ℝ) - 1 : ℝ) : ℂ)) / 2
      rw [hE]
      ring

/-- On the braid group's side, the loop `g_1 · g_1` traced along the undoing isotopy is the image
of the word `Δ² = halfTwist 2 ^ 2 = σ_1²` under `toFundamentalGroupTwo`.
See more: bigelow-braid-groups-linear, §3.3, p. 10.

Catalogue: qt-def-full-twist-braid. -/
theorem toFundamentalGroupTwo_fullTwist :
    toFundamentalGroupTwo (BraidGroup.fullTwist 2) =
      FundamentalGroup.fromPath ⟦halfTurnTwo.trans halfTurnTwo⟧ := by
  have hΔ : BraidGroup.halfTwist 2 = BraidGroup.sigma (n := 2) 0 := by
    simp [BraidGroup.halfTwist, List.finRange_succ]
  rw [BraidGroup.fullTwist, hΔ, map_pow, toFundamentalGroupTwo_sigma, pow_two]
  rfl

end Braid.FullTwistChecks
