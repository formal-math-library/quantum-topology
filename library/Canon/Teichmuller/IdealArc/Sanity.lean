/-
Tests for ideal arcs up to isotopy, ideal triangulations and Ptolemy moves.
-/
import Canon.Teichmuller.IdealArc
import Canon.Teichmuller.Decorated.Sanity
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Models.InvarianceOfDomain.Final
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Teichmuller.Penner.IsotopyArcs
import Canon.Lemmas.Teichmuller.Penner.IsotopyEdge
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassAction
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Lemmas.Teichmuller.PtolemyInverse

/-!
# Tests for ideal arcs and Ptolemy moves

Examples: the negative real axis is an ideal arc of the plane without `0` and `1`, one of the edges
of its triangulation by two half-planes; the two diagonals of a square, whose opposite sides have
the values `2, 2` and `1, 1`, are related by a Ptolemy move that gives the new diagonal the value
`5` when the old one has `1`; the triangulations on the Farey set of the universal cover give the
same ideal triangulations up to isotopy.  Failures: a circle through one puncture that bounds a disc
without punctures is no ideal arc, a surface without punctures has none, arcs with other ends are
not isotopic, the value `3` is no Ptolemy value, and neither is the sum of the products of adjacent
sides.
-/

noncomputable section

namespace Teichmuller.IdealArcSanity

open UpperHalfPlane Topology Filter
open scoped MatrixGroups
open Hyperbolic.Pleated Surface.IdealTriangulation Surface.PointPush FareySet.Modular
open DecoratedSanity
open Surface hiding axisPoint

/-! ### Ideal arcs -/

/-- The arc runs to `0` and to `∞`. -/
theorem tendsto_axisArc :
    Tendsto (fun t => incl (axisArc t)) atBot (𝓝 zeroPuncture.1) ∧
      Tendsto (fun t => incl (axisArc t)) atTop (𝓝 inftyPuncture.1) := by
  constructor
  · have h : Tendsto (fun s => zeroCoord⁻¹ • axisPoint s) atBot atImInfty :=
      tendsto_comap_iff.2 (((Real.tendsto_exp_atTop.comp
        tendsto_neg_atBot_atTop).atTop_div_const two_pos).congr fun s => (zero_im s).symm)
    have h' := isCuspCoordinate_zero.1.comp h
    simp only [Function.comp_def, smul_inv_smul] at h'
    exact h'
  · have h : Tendsto (fun s => inftyCoord⁻¹ • axisPoint s) atTop atImInfty :=
      tendsto_comap_iff.2
        ((Real.tendsto_exp_atTop.atTop_div_const two_pos).congr fun s => (infty_im s).symm)
    have h' := isCuspCoordinate_infty.1.comp h
    simp only [Function.comp_def, smul_inv_smul] at h'
    exact h'

/-- The two punctures are adherent to the negative real axis. -/
theorem mem_closure_axis :
    ((0 : ℂ) : OnePoint ℂ) ∈ closure (incl '' negativeAxis) ∧
      OnePoint.infty ∈ closure (incl '' negativeAxis) := by
  have hm : ∀ t, incl (axisArc t) ∈ incl '' negativeAxis := fun t =>
    ⟨_, range_axisArc ▸ ⟨t, rfl⟩, rfl⟩
  exact ⟨mem_closure_of_tendsto tendsto_axisArc.1 (.of_forall hm),
    mem_closure_of_tendsto tendsto_axisArc.2 (.of_forall hm)⟩

/-- The unit circle of the closed disc without one of its points is connected. -/
theorem isPreconnected_circle_diff (z₀ : Metric.closedBall (0 : ℂ) 1) (h₀ : ‖(z₀ : ℂ)‖ = 1) :
    IsPreconnected ({z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {z₀}) := by
  set θ₀ := Complex.arg z₀
  have hn : ∀ θ : ℝ, ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  let e : ℝ → Metric.closedBall (0 : ℂ) 1 := fun θ =>
    ⟨Complex.exp (θ * Complex.I), by simp [hn]⟩
  have he : Continuous e := by fun_prop
  have hz₀ : e θ₀ = z₀ := Subtype.ext <| by
    have := Complex.norm_mul_exp_arg_mul_I (z₀ : ℂ)
    rw [h₀, Complex.ofReal_one, one_mul] at this
    exact this
  have himg : e '' Set.Ioo θ₀ (θ₀ + 2 * Real.pi) =
      {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {z₀} := by
    ext z
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      refine ⟨hn θ, fun (hz : e θ = z₀) => ?_⟩
      rw [← hz₀] at hz
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Subtype.val hz)
      have hre : θ = θ₀ + n * (2 * Real.pi) := by
        have := congrArg Complex.im hn'
        simpa using this
      have h3 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
      have h4 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      norm_cast at h3 h4
      omega
    · rintro ⟨hz, hne⟩
      set θ := toIcoMod Real.two_pi_pos θ₀ (Complex.arg z)
      have hθ := toIcoMod_mem_Ico Real.two_pi_pos θ₀ (Complex.arg z)
      have hez : e θ = z := Subtype.ext <| by
        have h' := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
        rw [show ‖(z : ℂ)‖ = 1 from hz, Complex.ofReal_one, one_mul] at h'
        refine Eq.trans ?_ h'
        refine Complex.exp_eq_exp_iff_exists_int.2
          ⟨-toIcoDiv Real.two_pi_pos θ₀ (Complex.arg z), ?_⟩
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos θ₀ (Complex.arg z)
        have hc : ((Complex.arg z : ℝ) : ℂ) =
            (θ : ℂ) + (toIcoDiv Real.two_pi_pos θ₀ (Complex.arg z) : ℂ) * (2 * Real.pi) := by
          conv_lhs => rw [← this]
          rw [zsmul_eq_mul]; push_cast; rfl
        rw [hc]
        push_cast
        ring
      refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun h => hne ?_, hθ.2⟩, hez⟩
      rw [Set.mem_singleton_iff, ← hez, show θ = θ₀ from h.symm, hz₀]
  rw [← himg]
  exact isPreconnected_Ioo.image e he.continuousOn

/-- **An example**: the negative real axis is an ideal arc; with its two ends it bounds no
disc. -/
theorem isIdealArc_negativeAxis : IsIdealArc incl negativeAxis := by
  refine ⟨axisArc, isEmbedding_axisArc, range_axisArc, ⟨_, zeroPuncture.2, tendsto_axisArc.1⟩,
    ⟨_, inftyPuncture.2, tendsto_axisArc.2⟩, ?_⟩
  rintro ⟨d, hd, hbd, -⟩
  set C : Set (OnePoint ℂ) := ((↑) '' {w : ℂ | w.im = 0 ∧ w.re ≤ 0}) ∪ {OnePoint.infty}
  have hsub : closure (incl '' negativeAxis) ⊆ C := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact Or.inl ⟨_, ⟨hw.1, hw.2.le⟩, rfl⟩
    · rw [← isOpen_compl_iff]
      have : Cᶜ = (↑) '' {w : ℂ | w.im ≠ 0 ∨ 0 < w.re} := by
        ext x
        induction x using OnePoint.rec with
        | infty => simp [C, OnePoint.coe_ne_infty]
        | coe w => simp [C, OnePoint.coe_ne_infty, imp_iff_not_or]
      rw [this]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _
        ((isOpen_ne_fun Complex.continuous_im continuous_const).union
          (isOpen_lt continuous_const Complex.continuous_re))
  -- the point `-1` cuts this set
  have hm : ((-1 : ℂ) : OnePoint ℂ) ∈ closure (incl '' negativeAxis) := by
    refine subset_closure ⟨axisArc 0, range_axisArc ▸ ⟨0, rfl⟩, ?_⟩
    show ((axisArc 0 : ℂ) : OnePoint ℂ) = _
    rw [coe_axisArc]; norm_num
  obtain ⟨z₀, hz₀, hdz₀⟩ := hbd.symm ▸ hm
  have hP := (isPreconnected_circle_diff z₀ hz₀).image d d.continuous.continuousOn
  rw [Set.image_sdiff hd.injective, hbd, Set.image_singleton, hdz₀] at hP
  set K₁ : Set (OnePoint ℂ) := (↑) '' Metric.closedBall (0 : ℂ) 1
  set K₂ : Set (OnePoint ℂ) := ((↑) '' Metric.ball (0 : ℂ) 1)ᶜ
  have h₁ : IsClosed K₁ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h₂ : IsClosed K₂ :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl
  have hcov : closure (incl '' negativeAxis) \ {((-1 : ℂ) : OnePoint ℂ)} ⊆ K₁ ∪ K₂ := fun x _ => by
    by_cases hx : x ∈ (↑) '' Metric.ball (0 : ℂ) 1
    · exact Or.inl (Set.image_mono Metric.ball_subset_closedBall hx)
    · exact Or.inr hx
  have hn₁ : ((closure (incl '' negativeAxis) \ {((-1 : ℂ) : OnePoint ℂ)}) ∩ K₁).Nonempty :=
    ⟨_, ⟨mem_closure_axis.1, by simp⟩, ⟨0, by simp, rfl⟩⟩
  have hn₂ : ((closure (incl '' negativeAxis) \ {((-1 : ℂ) : OnePoint ℂ)}) ∩ K₂).Nonempty :=
    ⟨_, ⟨mem_closure_axis.2, by simp [OnePoint.infty_ne_coe]⟩, by
      rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw⟩
  obtain ⟨x, ⟨hxC, hxne⟩, ⟨w, hw, rfl⟩, hxK₂⟩ :=
    isPreconnected_closed_iff.1 hP K₁ K₂ h₁ h₂ hcov hn₁ hn₂
  obtain ⟨w', ⟨hi, hr⟩, hww⟩ | h := hsub hxC
  · obtain rfl := OnePoint.coe_injective hww
    have h1 : ‖w'‖ = 1 := by
      refine le_antisymm (by simpa using hw) (not_lt.1 fun h => hxK₂ ⟨w', by simpa using h, rfl⟩)
    refine hxne (congrArg _ (Complex.ext ?_ (by simpa using hi)))
    have : ‖w'‖ = |w'.re| := by
      conv_lhs => rw [show w' = (w'.re : ℂ) from Complex.ext rfl (by simpa using hi)]
      exact Complex.norm_real _
    rw [h1, abs_of_nonpos hr] at this
    simp; linarith
  · exact OnePoint.coe_ne_infty _ h

/-- The circle of radius `1/2` about `-1/2` without the puncture `0`. -/
def smallLoop : Set twicePuncturedPlane :=
  {w | ‖(w : ℂ) + 1 / 2‖ = 1 / 2}

/-- **A failure**: a loop at one puncture around no puncture is no ideal arc. -/
theorem not_isIdealArc_smallLoop : ¬ IsIdealArc incl smallLoop := by
  rintro ⟨-, -, -, -, -, hess⟩
  refine hess ⟨⟨fun z => ((-(1 / 2) + (z : ℂ) / 2 : ℂ) : OnePoint ℂ),
    OnePoint.continuous_coe.comp (by fun_prop)⟩, ?_, ?_, ?_⟩
  · have : IsClosedEmbedding fun z : ℂ => -(1 / 2) + z / 2 :=
      ((Homeomorph.mulRight₀ (2⁻¹ : ℂ) (by norm_num)).trans
        (Homeomorph.addLeft (-(1 / 2)))).isClosedEmbedding
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.comp (this.isEmbedding.comp .subtypeVal)
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz : ‖(z : ℂ)‖ = 1, rfl⟩
      by_cases h1 : (z : ℂ) = 1
      · -- the puncture is a limit of the loop
        have hne : ∀ t : ℝ, (1 : ℂ) + t * Complex.I ≠ 0 := fun t h => by
          simpa using congrArg Complex.re h
        have hmem : ∀ t : ℝ, ((-(1 / (1 + t * Complex.I)) : ℂ) : OnePoint ℂ) ∈
            incl '' smallLoop := by
          intro t
          set w : ℂ := -(1 / (1 + t * Complex.I)) with hw
          have hre : w.re = -(1 / (1 + t * t)) := by
            simp [hw, Complex.normSq_apply]
          have hw2 : w ∈ twicePuncturedPlane := mem_twicePuncturedPlane.2
            ⟨neg_ne_zero.2 (one_div_ne_zero (hne t)), fun h => by
              rw [h, Complex.one_re] at hre
              have : 0 < 1 / (1 + t * t) := div_pos one_pos (by nlinarith)
              linarith⟩
          refine ⟨⟨w, hw2⟩, ?_, rfl⟩
          show ‖w + 1 / 2‖ = 1 / 2
          rw [show w + 1 / 2 = (-1 + t * Complex.I) / (2 * (1 + t * Complex.I)) by
            rw [hw]; field_simp [hne t]; ring]
          rw [norm_div, norm_mul, Complex.norm_def, Complex.norm_def]
          simp [Complex.normSq_apply]
          have : 0 < √(1 + t * t) := Real.sqrt_pos.2 (by nlinarith)
          have e : ‖(1 : ℂ) + t * Complex.I‖ = √(1 + t ^ 2) := by
            rw [Complex.norm_def]; simp [Complex.normSq_apply, pow_two]
          field_simp
          rw [e, div_self (Real.sqrt_pos.2 (by nlinarith)).ne']
        refine mem_closure_of_tendsto (b := (atTop : Filter ℝ)) ?_ (.of_forall hmem)
        show Tendsto _ (atTop : Filter ℝ) (𝓝 ((-(1 / 2) + (z : ℂ) / 2 : ℂ) : OnePoint ℂ))
        rw [h1, show -(1 / 2) + (1 : ℂ) / 2 = 0 by ring]
        refine (OnePoint.continuous_coe.tendsto 0).comp (squeeze_zero_norm' ?_
          tendsto_inv_atTop_zero)
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [norm_neg, one_div, norm_inv]
        refine inv_anti₀ ht (le_trans ?_ (Complex.abs_im_le_norm _))
        simp [le_abs_self]
      · refine subset_closure ⟨⟨-(1 / 2) + (z : ℂ) / 2, mem_twicePuncturedPlane.2 ⟨?_, ?_⟩⟩,
          ?_, rfl⟩
        · exact fun h => h1 (by linear_combination 2 * h)
        · intro h
          have : (z : ℂ) = 3 := by linear_combination 2 * h
          rw [this] at hz
          norm_num at hz
        · show ‖-(1 / 2) + (z : ℂ) / 2 + 1 / 2‖ = 1 / 2
          rw [show -(1 / 2) + (z : ℂ) / 2 + 1 / 2 = (z : ℂ) / 2 by ring, norm_div, hz]
          norm_num
    · have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      refine closure_minimal ?_ (((isClosed_eq (by fun_prop) continuous_const).isCompact.image
        (OnePoint.continuous_coe.comp (by fun_prop))).isClosed)
      rintro _ ⟨w, hw : ‖(w : ℂ) + 1 / 2‖ = 1 / 2, rfl⟩
      have hn : ‖2 * ((w : ℂ) + 1 / 2)‖ = 1 := by rw [norm_mul, hw]; norm_num
      refine ⟨⟨2 * ((w : ℂ) + 1 / 2), mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
      exact congrArg (fun c : ℂ => (c : OnePoint ℂ))
        (show -(1 / 2) + 2 * ((w : ℂ) + 1 / 2) / 2 = (w : ℂ) by ring)
  · rintro _ ⟨z, hz : ‖(z : ℂ)‖ < 1, rfl⟩
    refine ⟨⟨-(1 / 2) + (z : ℂ) / 2, mem_twicePuncturedPlane.2 ⟨?_, ?_⟩⟩, rfl⟩
    · intro h
      have : (z : ℂ) = 1 := by linear_combination 2 * h
      rw [this] at hz; norm_num at hz
    · intro h
      have : (z : ℂ) = 3 := by linear_combination 2 * h
      rw [this] at hz; norm_num at hz

/-- The empty set is no ideal arc. -/
theorem not_isIdealArc_empty : ¬ IsIdealArc incl (∅ : Set twicePuncturedPlane) := by
  rintro ⟨a, -, ha, -⟩
  exact Set.eq_empty_iff_forall_notMem.1 ha _ ⟨0, rfl⟩

/-- A segment that ends inside the surface is no ideal arc. -/
theorem not_isIdealArc_segment :
    ¬ IsIdealArc Surface.TwicePuncturedPlane.toSphere
      {w : Surface.TwicePuncturedPlane.opens |
        (w : ℂ).im = 0 ∧ 2 < (w : ℂ).re ∧ (w : ℂ).re < 3} := by
  rintro ⟨a, -, ha, ⟨q, hq, hlim⟩, -⟩
  have hK : IsClosed ((↑) '' ((fun x : ℝ => (x : ℂ)) '' Set.Icc 2 3) : Set (OnePoint ℂ)) :=
    ((isCompact_Icc.image Complex.continuous_ofReal).image OnePoint.continuous_coe).isClosed
  have hmem : q ∈ ((↑) '' ((fun x : ℝ => (x : ℂ)) '' Set.Icc 2 3) : Set (OnePoint ℂ)) := by
    refine hK.mem_of_tendsto hlim (.of_forall fun t => ?_)
    obtain ⟨hi, h2, h3⟩ : a t ∈ {w : Surface.TwicePuncturedPlane.opens |
        (w : ℂ).im = 0 ∧ 2 < (w : ℂ).re ∧ (w : ℂ).re < 3} := ha ▸ Set.mem_range_self t
    exact ⟨_, ⟨((a t : Surface.TwicePuncturedPlane.opens) : ℂ).re, ⟨h2.le, h3.le⟩,
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hi.symm)⟩, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hmem
  exact hq ⟨⟨(x : ℂ), mem_twicePuncturedPlane.2
    ⟨by exact_mod_cast (by linarith [hx.1] : x ≠ 0),
      by exact_mod_cast (by linarith [hx.1] : x ≠ 1)⟩⟩, rfl⟩

/-- **A failure**: in the positive half-line, whose only puncture in the line is `0`, the
interval from `0` to the point `1` is no ideal arc: an arc must end at a puncture on both
sides. -/
theorem not_isIdealArc_unitInterval :
    ¬ IsIdealArc (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) {x | (x : ℝ) < 1} := by
  rintro ⟨a, ha, har, ⟨p, hp, hbot⟩, ⟨q, hq, htop⟩, -⟩
  have hpos : ∀ t, 0 < (a t : ℝ) := fun t => (a t).2
  have hle : ∀ {r : ℝ}, r ∉ Set.range (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) → r ≤ 0 := fun hr =>
    not_lt.1 fun h => hr ⟨⟨_, h⟩, rfl⟩
  rcases Continuous.strictMono_of_inj (continuous_subtype_val.comp a.continuous)
    (Subtype.val_injective.comp ha.injective) with hmono | hanti
  · have h : (a 0 : ℝ) ≤ q :=
      ge_of_tendsto htop ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => hmono.monotone hs)
    linarith [hpos 0, hle hq]
  · have h : (a 0 : ℝ) ≤ p :=
      ge_of_tendsto hbot ((eventually_le_atBot (0 : ℝ)).mono fun s hs => hanti.antitone hs)
    linarith [hpos 0, hle hp]

/-- **A failure**: an ideal arc is simple. In the plane with the puncture `0`, the way from the
puncture along the real axis to the point `1` and back is none. -/
theorem not_isIdealArc_spike :
    ¬ IsIdealArc (Subtype.val : {z : ℂ // z ≠ 0} → ℂ)
      {w | (w : ℂ).im = 0 ∧ 0 < (w : ℂ).re ∧ (w : ℂ).re ≤ 1} := by
  rintro ⟨a, ha, har, -⟩
  have hmem : ∀ t, ((a t : {z : ℂ // z ≠ 0}) : ℂ).im = 0 ∧ 0 < ((a t : {z : ℂ // z ≠ 0}) : ℂ).re ∧
      ((a t : {z : ℂ // z ≠ 0}) : ℂ).re ≤ 1 := fun t => har.le ⟨t, rfl⟩
  obtain ⟨t, ht⟩ := har.ge (show (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0}) ∈ _ from by simp)
  have h1 : ((a t : {z : ℂ // z ≠ 0}) : ℂ).re = 1 := by rw [ht]; rfl
  rcases Continuous.strictMono_of_inj (f := fun t => ((a t : {z : ℂ // z ≠ 0}) : ℂ).re)
    (Complex.continuous_re.comp (continuous_subtype_val.comp a.continuous))
    (fun s s' h => ha.injective (Subtype.ext (Complex.ext h ((hmem s).1.trans (hmem s').1.symm))))
    with hmono | hanti
  · exact absurd (hmono (lt_add_one t)) (by simpa [h1] using (hmem (t + 1)).2.2)
  · exact absurd (hanti (sub_one_lt t)) (by simpa [h1] using (hmem (t - 1)).2.2)

/-- **A failure**: two arcs together, here the two segments between the punctures `0`, `1` and `2`
of the plane, are not one ideal arc. -/
theorem not_isIdealArc_two_segments :
    ¬ IsIdealArc (Subtype.val : {z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2} → ℂ)
      {w | (w : ℂ).im = 0 ∧ 0 < (w : ℂ).re ∧ (w : ℂ).re < 2} := by
  rintro ⟨a, -, har, -⟩
  have hc : Continuous fun t => ((a t : {z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2}) : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp a.continuous)
  have hval : ∀ r : ℝ, 0 < r → r ≠ 1 → r < 2 →
      ∃ t, ((a t : {z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2}) : ℂ).re = r := fun r h0 h1 h2 => by
    obtain ⟨t, ht⟩ := har.ge (show (⟨r, by exact_mod_cast h0.ne', by exact_mod_cast h1,
      by exact_mod_cast h2.ne⟩ : {z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2}) ∈ _ from
        ⟨by simp, by simpa, by simpa⟩)
    exact ⟨t, by rw [ht]; simp⟩
  obtain ⟨s, hs⟩ := hval (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s', hs'⟩ := hval (3 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc
    ⟨s, hs.le.trans (by norm_num : _ ≤ (1 : ℝ))⟩ ⟨s', (by norm_num : (1 : ℝ) ≤ 3 / 2).trans hs'.ge⟩
  exact (a t).2.2.1 (Complex.ext (by simpa using ht) (by simpa using (har.le ⟨t, rfl⟩).1))

/-- The circle of radius `1` about the puncture `1` without the puncture `0`. -/
def bigLoop : Set twicePuncturedPlane :=
  {w | ‖(w : ℂ) - 1‖ = 1}

/-- The values of the parametrisation `t ↦ 2 / (1 + t i)` avoid `0` and `1`. -/
theorem bigArc_mem (t : ℝ) : 2 / (1 + (t : ℂ) * Complex.I) ∈ twicePuncturedPlane := by
  refine mem_twicePuncturedPlane.2 ⟨div_ne_zero two_ne_zero fun h => ?_, fun h => ?_⟩
  · simpa using congrArg Complex.re h
  · have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] at h1 h2
    rcases h2 with h2 | h2
    · rw [h2] at h1; norm_num at h1
    · nlinarith

/-- **An example**: a loop at one puncture around another puncture is an ideal arc. -/
theorem isIdealArc_bigLoop :
    IsIdealArc Surface.TwicePuncturedPlane.toSphere
      {w : Surface.TwicePuncturedPlane.opens | ‖(w : ℂ) - 1‖ = 1} := by
  show IsIdealArc incl bigLoop
  have hne : ∀ t : ℝ, (1 : ℂ) + t * Complex.I ≠ 0 := fun t h => by
    simpa using congrArg Complex.re h
  have hc : Continuous fun t : ℝ => 2 / (1 + (t : ℂ) * Complex.I) :=
    continuous_const.div (by fun_prop) hne
  let a : C(ℝ, twicePuncturedPlane) := ⟨_, hc.subtype_mk bigArc_mem⟩
  have hre : ∀ w : bigLoop, (w.1 : ℂ).re ≠ 0 := by
    rintro ⟨w, hw : ‖(w : ℂ) - 1‖ = 1⟩ (h : (w : ℂ).re = 0)
    have h2 := congrArg (· ^ 2) hw
    simp [Complex.sq_norm, Complex.normSq_apply, h] at h2
    exact (mem_twicePuncturedPlane.1 w.2).1 (Complex.ext h (by simpa using h2))
  have ha : ∀ t, a t ∈ bigLoop := by
    intro t
    show ‖2 / (1 + (t : ℂ) * Complex.I) - 1‖ = 1
    rw [div_sub_one (hne t), norm_div, Complex.norm_def, Complex.norm_def]
    have : 0 < 1 + t * t := by nlinarith
    simp [Complex.normSq_apply]
    rw [show (2 - 1 : ℝ) * (2 - 1) + t * t = 1 + t * t by norm_num,
      div_self (Real.sqrt_pos.2 this).ne']
  have hf : Continuous fun w : bigLoop => -(w.1 : ℂ).im / (w.1 : ℂ).re :=
    Continuous.div (by fun_prop) (by fun_prop) hre
  have he : IsEmbedding fun t => (⟨a t, ha t⟩ : bigLoop) :=
    .of_leftInverse (f := fun w : bigLoop => -(w.1 : ℂ).im / (w.1 : ℂ).re) (fun t => by
      have : (1 + t * t) ≠ 0 := by nlinarith
      show -(2 / (1 + (t : ℂ) * Complex.I)).im / (2 / (1 + (t : ℂ) * Complex.I)).re = t
      simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
      field_simp) hf (a.continuous.subtype_mk ha)
  have hrange : Set.range a = bigLoop := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 ha) fun w hw => ?_
    refine ⟨-(w : ℂ).im / (w : ℂ).re, Subtype.ext ?_⟩
    have hr := hre ⟨w, hw⟩
    have h2 := congrArg (· ^ 2) (show ‖(w : ℂ) - 1‖ = 1 from hw)
    simp [Complex.sq_norm, Complex.normSq_apply] at h2
    show 2 / (1 + ((-(w : ℂ).im / (w : ℂ).re : ℝ) : ℂ) * Complex.I) = (w : ℂ)
    rw [div_eq_iff (hne _)]
    refine Complex.ext ?_ ?_
    · simp; field_simp; linarith
    · simp; field_simp; ring
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop →
      Tendsto (fun t => incl (a t)) l (𝓝 ((0 : ℂ) : OnePoint ℂ)) := fun {l} hl => by
    refine (OnePoint.continuous_coe.tendsto 0).comp (squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hl))
    filter_upwards [hl.eventually_gt_atTop 0] with t ht
    show ‖2 / (1 + (t : ℂ) * Complex.I)‖ ≤ 2 / |t|
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left two_pos.le ht
      (le_trans (le_of_eq (by simp)) (Complex.abs_im_le_norm _))
  refine ⟨a, IsEmbedding.subtypeVal.comp he, hrange,
    ⟨_, zeroPuncture.2, hlim tendsto_abs_atBot_atTop⟩,
    ⟨_, zeroPuncture.2, hlim tendsto_abs_atTop_atTop⟩, ?_⟩
  rintro ⟨d, hd, hbd, hint⟩
  have hcirc : closure (incl '' bigLoop) ⊆ (↑) '' Metric.sphere (1 : ℂ) 1 :=
    closure_minimal
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, by simpa [dist_eq_norm, bigLoop] using hw, rfl⟩)
      ((isCompact_sphere _ _).image OnePoint.continuous_coe).isClosed
  classical
  let f : ℂ → ℂ := fun z => if hz : ‖z‖ ≤ 1 then (d ⟨z, mem_closedBall_zero_iff.2 hz⟩).getD 0 else 0
  have hcoe : ∀ (z : ℂ) (hz : ‖z‖ ≤ 1), ((f z : ℂ) : OnePoint ℂ) =
      d ⟨z, mem_closedBall_zero_iff.2 hz⟩ := by
    intro z hz
    set u : Metric.closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 hz⟩
    have hu : d u ≠ OnePoint.infty := by
      rcases hz.lt_or_eq with h | h
      · obtain ⟨w, hw⟩ := hint ⟨u, h, rfl⟩
        exact hw ▸ OnePoint.coe_ne_infty _
      · have hmem : d u ∈ closure (incl '' bigLoop) := hbd ▸ ⟨u, h, rfl⟩
        obtain ⟨w, -, hw⟩ := hcirc hmem
        exact hw ▸ OnePoint.coe_ne_infty _
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hu
    simp only [f, dif_pos hz, u] at hw ⊢
    rw [← hw]; rfl
  have hfc : ContinuousOn f (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict,
      OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact d.continuous.congr fun u => (hcoe u.1 (mem_closedBall_zero_iff.1 u.2)).symm
  have hfi : Set.InjOn f (Metric.closedBall 0 1) := fun z hz w hw h => by
    have := congrArg (fun c : ℂ => (c : OnePoint ℂ)) h
    rw [hcoe z (mem_closedBall_zero_iff.1 hz), hcoe w (mem_closedBall_zero_iff.1 hw)] at this
    exact congrArg Subtype.val (hd.injective this)
  have hcirc' : ∀ z : ℂ, ‖z‖ = 1 → ‖f z - 1‖ = 1 := fun z hz => by
    have hmem : d ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ ∈ closure (incl '' bigLoop) :=
      hbd ▸ ⟨_, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hcirc hmem
    rw [← hcoe z hz.le, OnePoint.coe_eq_coe] at e
    rw [← e]; simpa [dist_eq_norm] using hw
  have hone : ∀ z : ℂ, ‖z‖ < 1 → f z ≠ 1 := fun z hz h => by
    obtain ⟨w, hw⟩ := hint ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, hz, rfl⟩
    have e : ((w : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      hw.trans ((hcoe z hz.le).symm.trans (congrArg _ h))
    exact (mem_twicePuncturedPlane.1 w.2).2 (OnePoint.coe_injective e)
  -- the image of the open disc is open, and relatively closed away from the circle
  set U := f '' Metric.ball 0 1
  have hU : IsOpen U := InvarianceOfDomain.invarianceOfDomain 2 ℂ ℂ (by simp) (by simp) _ f
    Metric.isOpen_ball (hfc.mono Metric.ball_subset_closedBall)
    (hfi.mono Metric.ball_subset_closedBall)
  set K := f '' Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hfc
  have hside : ∀ A : Set ℂ, IsPreconnected A → (∀ c ∈ A, ‖c - 1‖ ≠ 1) → (A ∩ U).Nonempty →
      A ⊆ U := by
    intro A hA hA' hne
    refine hA.subset_left_of_subset_union hU hK.isClosed.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 (Set.image_mono Metric.ball_subset_closedBall))
      (fun c hc => ?_) hne
    by_cases h : c ∈ K
    · obtain ⟨z, hz, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact Or.inl ⟨z, mem_ball_zero_iff.2 h, rfl⟩
      · exact absurd (hcirc' z h) (hA' _ hc)
    · exact Or.inr h
  have h0 : f 0 ∈ U := ⟨0, by simp, rfl⟩
  have hnc : ‖f 0 - 1‖ ≠ 1 := fun h => by
    have hsph : ((f 0 : ℂ) : OnePoint ℂ) ∈ d '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hbd]
      by_cases hz : f 0 = 0
      · rw [hz]
        exact mem_closure_of_tendsto (hlim tendsto_abs_atTop_atTop)
          (.of_forall fun t => ⟨_, ha t, rfl⟩)
      · refine subset_closure ⟨⟨f 0, mem_twicePuncturedPlane.2 ⟨hz, hone 0 (by simp)⟩⟩, h, rfl⟩
    obtain ⟨u, hu, e⟩ := hsph
    have := hd.injective (e.trans (hcoe 0 (by simp)))
    rw [this] at hu
    simp at hu
  rcases hnc.lt_or_gt with h | h
  · -- inside: the disc would contain the puncture `1`
    obtain ⟨z, hz, h1⟩ := hside (Metric.ball 1 1) (convex_ball _ _).isPreconnected
      (fun c hc => by rw [Metric.mem_ball, dist_eq_norm] at hc; exact hc.ne)
      ⟨f 0, by rwa [Metric.mem_ball, dist_eq_norm], h0⟩ (show (1 : ℂ) ∈ Metric.ball 1 1 by simp)
    exact hone z (mem_ball_zero_iff.1 hz) h1
  · -- outside: the disc would be unbounded
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 1
    have hA : IsPreconnected ((fun s : ℝ => 1 + (s : ℂ) * (f 0 - 1)) '' Set.Ici 1) :=
      isPreconnected_Ici.image _
        (by fun_prop : Continuous fun s : ℝ => 1 + (s : ℂ) * (f 0 - 1)).continuousOn
    have hsub := hside _ hA (by
      rintro _ ⟨s, hs : 1 ≤ s, rfl⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      nlinarith [norm_nonneg (f 0 - 1)]) ⟨f 0, ⟨1, Set.self_mem_Ici, by push_cast; ring⟩, h0⟩
    have hfar := hR (Set.image_mono Metric.ball_subset_closedBall
      (hsub ⟨|R| + 1, by simp, rfl⟩))
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |R| + 1)] at hfar
    nlinarith [le_abs_self R, abs_nonneg R]

/-- Homeomorphisms of the surface that extend to the closed surface send ideal arcs to ideal
arcs, and only them. -/
theorem isIdealArc_image_iff {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (h : S ≃ₜ S) (hbar : Sbar ≃ₜ Sbar) (hc : ∀ s, ι (h s) = hbar (ι s))
    (A : Set S) : IsIdealArc ι (h '' A) ↔ IsIdealArc ι A := by
  have key : ∀ (k : S ≃ₜ S) (kbar : Sbar ≃ₜ Sbar) (B : Set S), (∀ s, ι (k s) = kbar (ι s)) →
      IsIdealArc ι B → IsIdealArc ι (k '' B) := by
    intro k kbar B hk ⟨a, ha, hr, ⟨q₀, hq₀, hl₀⟩, ⟨q₁, hq₁, hl₁⟩, hd⟩
    have hout : ∀ q, q ∉ Set.range ι → kbar q ∉ Set.range ι := fun q hq ⟨s, hs⟩ =>
      hq ⟨k.symm s, kbar.injective (by rw [← hk, k.apply_symm_apply, hs])⟩
    have himg : ι '' (k '' B) = kbar '' (ι '' B) := by
      rw [← Set.image_comp, ← Set.image_comp]
      exact Set.image_congr fun s _ => hk s
    refine ⟨⟨k ∘ a, k.continuous.comp a.continuous⟩, k.isEmbedding.comp ha,
      by rw [← hr, ← Set.range_comp]; rfl,
      ⟨_, hout q₀ hq₀, ((kbar.continuous.tendsto q₀).comp hl₀).congr fun t => (hk _).symm⟩,
      ⟨_, hout q₁ hq₁, ((kbar.continuous.tendsto q₁).comp hl₁).congr fun t => (hk _).symm⟩, ?_⟩
    rintro ⟨d, hd', hb, hi⟩
    refine hd ⟨⟨kbar.symm ∘ d, kbar.symm.continuous.comp d.continuous⟩,
      kbar.symm.isEmbedding.comp hd', ?_, ?_⟩
    · show (kbar.symm ∘ d) '' _ = _
      rw [Set.image_comp, hb, kbar.symm.image_closure, himg, ← Set.image_comp]
      simp
    · show (kbar.symm ∘ d) '' _ ⊆ _
      rw [Set.image_comp]
      rintro _ ⟨_, hw, rfl⟩
      obtain ⟨s, rfl⟩ := hi hw
      exact ⟨k.symm s, kbar.injective (by simp [← hk])⟩
  refine ⟨fun hA => ?_, key h hbar A hc⟩
  have := key h.symm hbar.symm _ (fun s => hbar.injective (by simp [← hc])) hA
  simpa [← Set.image_comp, Function.comp_def] using this

/-! ### Classes of arcs -/

/-- Isotopic arcs give one class. -/
theorem mk_image_eq {S : Type*} [TopologicalSpace S] (h : S ≃ₜ S)
    (hh : h.IsotopicB (Homeomorph.refl S)) (A : Set S) :
    IsotopyClass.mk (h '' A) = IsotopyClass.mk A :=
  (Quot.sound ⟨h, hh, rfl⟩).symm

/-- The action on classes is the action on arcs, and it is an action. -/
theorem map_mk {S : Type*} [TopologicalSpace S] (h h' : S ≃ₜ S) (A : Set S) (c : IsotopyClass S) :
    IsotopyClass.map h (IsotopyClass.mk A) = IsotopyClass.mk (h '' A) ∧
      IsotopyClass.map (Homeomorph.refl S) c = c ∧
      IsotopyClass.map (h.trans h') c = IsotopyClass.map h' (IsotopyClass.map h c) := by
  induction c using Quot.ind with
  | mk B =>
    exact ⟨rfl, congrArg (Quot.mk _) (Set.image_id B),
      congrArg (Quot.mk _) (Set.image_comp h' h B)⟩

/-- **A failure**: an isotopy cannot exchange two points, though a homeomorphism can. -/
theorem mk_singleton_ne : IsotopyClass.mk ({true} : Set Bool) ≠ IsotopyClass.mk {false} := by
  intro h
  have key : ∀ A B : Set Bool, IsotopicArcs A B → A = B := by
    rintro A _ ⟨k, ⟨F⟩, rfl⟩
    have hk : ∀ x, k x = x := fun x => by
      have hc : Continuous fun t => F (t, x) := by fun_prop
      have := PreconnectedSpace.constant inferInstance hc (x := (0 : unitInterval)) (y := 1)
      rw [F.apply_zero, F.apply_one] at this
      exact this
    ext x
    simp [hk]
  have h' : ({true} : Set Bool) = {false} := congrArg (Quot.lift id key) h
  simp at h'

/-- Points far out come from high points. -/
theorem exists_high (w : twicePuncturedPlane) :
    ∃ z : ℍ, planeProj z = w ∧ ‖(w : ℂ)‖ - 1 ≤ z.im * z.im := by
  obtain ⟨z, hz⟩ := (show Function.Surjective planeProj from
    spherePlaneHomeo.surjective.comp isQuotientMap_sphereProjFun.surjective) w
  obtain ⟨γ, i, hi⟩ := exists_smul_mem_sphereTile z
  have hγ : planeProj (γ • z) = w :=
    (congrArg spherePlaneHomeo (sphereProjFun_smul γ z)).trans hz
  refine ⟨γ • z, hγ, ?_⟩
  obtain ⟨h0, h1, h2⟩ := hi
  set u := γ • z
  have hre : |u.re| ≤ 1 ∧ |u.re| ≤ u.re * u.re + u.im * u.im := by
    fin_cases i <;> simp at h0 h1 h2
    · rw [abs_of_nonneg h0]
      exact ⟨h1, by nlinarith⟩
    · rw [abs_of_nonpos (by linarith : u.re ≤ 0)]
      exact ⟨by linarith, by nlinarith⟩
  rw [← hγ, norm_planeProj hre.1 hre.2]
  nlinarith [abs_le.1 hre.1]

/-- A homeomorphism with a lift that keeps the cusp keeps the puncture at infinity. -/
theorem mem_closure_of_lift {h : twicePuncturedPlane → twicePuncturedPlane} {G : ℍ → ℍ}
    {p : ℍ → twicePuncturedPlane}
    (hhigh : ∀ w : twicePuncturedPlane, ∃ z : ℍ, p z = w ∧ ‖(w : ℂ)‖ - 1 ≤ z.im * z.im)
    (hc : IsCuspCoordinate incl p inftyPuncture inftyCoord)
    (hG : ∀ z, p (G z) = h (p z))
    (hm : map G (top (IsometryEquiv.constSMul inftyCoord : ℍ ≃ᵢ ℍ)) =
      top (IsometryEquiv.constSMul inftyCoord : ℍ ≃ᵢ ℍ))
    {A : Set twicePuncturedPlane} (hA : (OnePoint.infty : OnePoint ℂ) ∈ closure (incl '' A)) :
    (OnePoint.infty : OnePoint ℂ) ∈ closure (incl '' (h '' A)) := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have h1 : Tendsto (fun z => incl (p z)) (top (IsometryEquiv.constSMul inftyCoord :
      ℍ ≃ᵢ ℍ)) (𝓝 (OnePoint.infty : OnePoint ℂ)) := tendsto_map'_iff.2 hc.1
  have h2 : (fun z => incl (p z)) ⁻¹' N ∈
      map G (top (IsometryEquiv.constSMul inftyCoord : ℍ ≃ᵢ ℍ)) := by rw [hm]; exact h1 hN
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 h2
  have hY' : ∀ z : ℍ, 2 * Y ≤ z.im → incl (p (G z)) ∈ N := by
    intro z hz
    have e := hY (inftyCoord⁻¹ • z) (by
      have := coe_inftyCoord_smul (inftyCoord⁻¹ • z)
      rw [smul_inv_smul] at this
      have := congrArg Complex.im this
      simp at this
      linarith)
    simp only [Set.mem_preimage, IsometryEquiv.constSMul_apply, smul_inv_smul] at e
    exact e
  set R := max (2 * Y) 0
  have hN' : ((↑) '' Metric.closedBall (0 : ℂ) (R * R + 1))ᶜ ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
    (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds
      (by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw)
  obtain ⟨_, hy, w, hwA, rfl⟩ := mem_closure_iff_nhds.1 hA _ hN'
  have hw : R * R + 1 < ‖(w : ℂ)‖ := not_le.1 fun h => hy ⟨_, by simpa using h, rfl⟩
  obtain ⟨z, rfl, hz⟩ := hhigh w
  refine ⟨incl (h (p z)), ?_, h (p z), ⟨_, hwA, rfl⟩, rfl⟩
  rw [← hG z]
  refine hY' z ((le_max_left (2 * Y) 0).trans ?_)
  nlinarith [z.im_pos, le_max_right (2 * Y) 0]

/-- Isotopic sets reach the same puncture at infinity. -/
theorem mem_closure_iff_of_mk_eq {A B : Set twicePuncturedPlane}
    (hAB : IsotopyClass.mk A = IsotopyClass.mk B) :
    OnePoint.infty ∈ closure (incl '' A) ↔ OnePoint.infty ∈ closure (incl '' B) := by
  induction Quot.eqvGen_exact hAB with
  | rel A B hr =>
    obtain ⟨h, hh, rfl⟩ := hr
    obtain ⟨G, hG, hGm⟩ := exists_lift_of_isotopic
      FiniteAreaSanity.isFiniteAreaUniformization_planeProj hh
    have hm := hGm (IsometryEquiv.constSMul inftyCoord) isCuspCoordinate_infty.2.1
    refine ⟨mem_closure_of_lift exists_high isCuspCoordinate_infty hG hm, fun hB => ?_⟩
    have := mem_closure_of_lift (h := h.symm) (G := G.symm) exists_high isCuspCoordinate_infty
      (fun z => h.injective (by rw [← hG, G.apply_symm_apply, h.apply_symm_apply]))
      (by conv_lhs => rw [← hm]
          rw [Filter.map_map, G.symm_comp_self, Filter.map_id]) hB
    simpa [← Set.image_comp, Function.comp_def] using this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans _ _ _ h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ (Quot.eqvGen_sound h₁)).trans (ih₂ (Quot.eqvGen_sound h₂))

/-- **A failure**: arcs with other ends are not isotopic. -/
theorem mk_negativeAxis_ne :
    IsotopyClass.mk negativeAxis ≠ IsotopyClass.mk (cycle '' negativeAxis) := by
  intro h
  have hinf := (mem_closure_iff_of_mk_eq h).1 mem_closure_axis.2
  have hsub : closure (incl '' (cycle '' negativeAxis)) ⊆
      (↑) '' Metric.closedBall (0 : ℂ) 1 := by
    refine closure_minimal ?_ ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    show (1 - (w : ℂ))⁻¹ ∈ _
    have h1 : 1 ≤ ‖1 - (w : ℂ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [hw.2.le]
    simpa using inv_le_one_of_one_le₀ h1
  obtain ⟨w, -, hw⟩ := hsub hinf
  exact OnePoint.coe_ne_infty _ hw

/-- **A failure**: in the plane with the puncture `1` the unit circle without `1` bounds a disc
without punctures. -/
theorem not_isIdealArc_unitCircle :
    ¬ IsIdealArc (Subtype.val : {z : ℂ // z ≠ 1} → ℂ) {w | ‖(w : ℂ)‖ = 1} := by
  rintro ⟨a, -, ha, ⟨q, hq, hlim⟩, -, hess⟩
  refine hess ⟨⟨fun z => (z : ℂ), by fun_prop⟩, IsEmbedding.subtypeVal, ?_, ?_⟩
  · have hq1 : q = 1 := by simpa using hq
    subst hq1
    refine Set.Subset.antisymm ?_ (closure_minimal ?_ ?_)
    · rintro _ ⟨z, hz : ‖(z : ℂ)‖ = 1, rfl⟩
      by_cases h1 : (z : ℂ) = 1
      · show (z : ℂ) ∈ _
        rw [h1]
        exact mem_closure_of_tendsto hlim (.of_forall fun t => ⟨a t, ha ▸ ⟨t, rfl⟩, rfl⟩)
      · exact subset_closure ⟨⟨(z : ℂ), h1⟩, hz, rfl⟩
    · rintro _ ⟨w, hw : ‖(w : ℂ)‖ = 1, rfl⟩
      exact ⟨⟨(w : ℂ), mem_closedBall_zero_iff.2 hw.le⟩, hw, rfl⟩
    · have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      exact ((isClosed_eq (by fun_prop) continuous_const).isCompact.image (by fun_prop)).isClosed
  · rintro _ ⟨z, hz : ‖(z : ℂ)‖ < 1, rfl⟩
    exact ⟨⟨(z : ℂ), fun h => by rw [h, norm_one] at hz; exact lt_irrefl _ hz⟩, rfl⟩

/-- Without punctures there is no ideal arc. -/
theorem not_isIdealArc_of_forall_mem_range {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] (ι : S → Sbar) (hι : ∀ q, q ∈ Set.range ι) (A : Set S) :
    ¬ IsIdealArc ι A := fun ⟨_, _, _, ⟨q, hq, _⟩, _⟩ => hq (hι q)

/-- A nonempty set is isotopic to no empty one. -/
theorem mk_ne_mk_empty {S : Type*} [TopologicalSpace S] {A : Set S} (hA : A.Nonempty) :
    IsotopyClass.mk A ≠ IsotopyClass.mk ∅ := by
  intro h
  have key : ∀ B C : Set S, Relation.EqvGen IsotopicArcs B C → (B.Nonempty ↔ C.Nonempty) := by
    intro B C hBC
    induction hBC with
    | rel B C hr =>
      obtain ⟨k, -, rfl⟩ := hr
      exact Set.image_nonempty.symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Set.not_nonempty_empty ((key _ _ (Quot.eqvGen_exact h)).1 hA)

/-! ### Ideal triangulations -/

/-- The negative real axis is the edge `2` of the triangulation by two half-planes. -/
theorem planeTriangulation_edgeSet : planeTriangulation.edgeSet 2 = negativeAxis := by
  rw [planeTriangulation, IdealTriangulation.congr_edgeSet]
  ext w
  constructor
  · rintro ⟨_, ⟨f, k, x, hs, hx, rfl⟩, rfl⟩
    show ((facesToPlane ⟨f, x⟩ : twicePuncturedPlane) : ℂ).im = 0 ∧
      ((facesToPlane ⟨f, x⟩ : twicePuncturedPlane) : ℂ).re < 0
    obtain ⟨-, -, -, hsum, ha', hb', hc'⟩ := idealCoord_facts x
    have key : ∀ x : idealTriangle, x.1 1 = 0 →
        (upperPoint x).im = 0 ∧ (upperPoint x).re < 0 := by
      intro x hx
      obtain ⟨-, -, -, hsum, ha', hb', hc'⟩ := idealCoord_facts x
      refine ⟨upperPoint_im_eq_zero (k := 2) hx, ?_⟩
      show planeRe x < 0
      have hd : distOne x = distZero x + 1 := by
        simp only [distOne, distZero, hx]; field_simp; linarith
      have := (dist_triangle_facts x).1
      rw [planeRe, hd]; nlinarith
    change sphereSide f k = 2 at hs
    fin_cases f
    · obtain rfl : k = 2 := by simpa [sphereSide] using hs
      exact key x hx
    · obtain rfl : k = 1 := by revert hs; fin_cases k <;> decide
      have := key (idealSwap x) (by simpa [idealSwap] using hx)
      exact ⟨by simp [facesToPlane, this.1], by simpa [facesToPlane] using this.2⟩
  · rintro ⟨hi, hr⟩
    refine ⟨IdealRealization.mk sphereSide 0 (planeCoord w),
      ⟨0, 2, planeCoord w, rfl, ?_, rfl⟩, ?_⟩
    · show (‖(w : ℂ)‖ + 1 - ‖(w : ℂ) - 1‖) / _ = 0
      have e : (w : ℂ) = ((w : ℂ).re : ℂ) := Complex.ext rfl (by simpa using hi)
      rw [show ‖(w : ℂ) - 1‖ = ‖(w : ℂ)‖ + 1 by
        conv_lhs => rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        conv_rhs => rw [e]
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_neg hr, abs_of_neg (by linarith)]
        ring]
      simp
    · refine Subtype.ext ((upperPoint_planeCoord w).trans (Complex.ext rfl ?_))
      simp [hi]

/-- **An example**: the classes of the edges of the triangulation by two half-planes, among them
the class of the negative real axis. -/
theorem exists_isIdealTriangulation :
    ∃ τ : Set (IsotopyClass twicePuncturedPlane),
      IsotopyClass.IsIdealTriangulation τ ∧ IsotopyClass.mk negativeAxis ∈ τ :=
  ⟨_, ⟨_, _, planeTriangulation, rfl⟩, 2, by simp [planeTriangulation_edgeSet]⟩

/-- The empty family is no ideal triangulation. -/
theorem not_isIdealTriangulation_empty :
    ¬ IsotopyClass.IsIdealTriangulation (∅ : Set (IsotopyClass twicePuncturedPlane)) := by
  rintro ⟨F, E, T, hτ⟩
  have : IsEmpty E := Set.range_eq_empty_iff.1 hτ.symm
  have : IsEmpty F := ⟨fun f => isEmptyElim (T.side f 0)⟩
  have hw : (-1 : ℂ) ∈ twicePuncturedPlane :=
    mem_twicePuncturedPlane.2 ⟨by norm_num, by norm_num⟩
  induction T.toHomeomorph.symm ⟨-1, hw⟩ using Quot.ind with
  | mk p => exact isEmptyElim p.1

/-! ### Ptolemy moves in the square -/

/-- The square without corners. -/
abbrev Square : Type := ↥(squareCornersᶜ : Set (unitInterval × unitInterval))

/-- The coordinates. -/
def coords (p : Square) : ℝ × ℝ := ((p.1.1 : ℝ), (p.1.2 : ℝ))

/-- The coordinates are continuous. -/
theorem continuous_coords : Continuous coords := by unfold coords; fun_prop

/-- The open square. -/
def openSquare : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- A homeomorphism of the square keeps its open part. -/
theorem coords_mem_openSquare (h : Square ≃ₜ Square) (p : Square) (hp : coords p ∈ openSquare) :
    coords (h p) ∈ openSquare := by
  classical
  have hU : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  let pt : ↥openSquare → Square := fun q =>
    ⟨(⟨q.1.1, q.2.1.1.le, q.2.1.2.le⟩, ⟨q.1.2, q.2.2.1.le, q.2.2.2.le⟩), by
      rintro ⟨h1 | h1, -⟩
      · exact q.2.1.1.ne' h1
      · exact q.2.1.2.ne h1⟩
  have hpt : Continuous pt := by fun_prop
  let f : ℝ × ℝ → ℝ × ℝ := fun q => if hq : q ∈ openSquare then coords (h (pt ⟨q, hq⟩)) else q
  have hfc : ContinuousOn f openSquare := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : openSquare.domRestrict f = fun q => coords (h (pt q)) := funext fun q => by
      simp [f, q.2]
    rw [this]
    exact continuous_coords.comp (h.continuous.comp hpt)
  have hfi : Set.InjOn f openSquare := by
    intro a ha b hb hab
    simp only [f, dif_pos ha, dif_pos hb] at hab
    have := h.injective (square_ext_real (congrArg Prod.fst hab) (congrArg Prod.snd hab))
    exact congrArg coords this
  have hopen := InvarianceOfDomain.invarianceOfDomain 2 (ℝ × ℝ) (ℝ × ℝ) (by simp) (by simp)
    openSquare f hU hfc hfi
  have hsub : f '' openSquare ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [f, dif_pos hq]
    exact ⟨(h (pt ⟨q, hq⟩)).1.1.2, (h (pt ⟨q, hq⟩)).1.2.2⟩
  have := hopen.subset_interior_iff.2 hsub
  rw [interior_prod_eq, interior_Icc] at this
  refine this ⟨coords p, hp, ?_⟩
  simp only [f, dif_pos hp]
  exact congrArg (fun x => coords (h x)) (square_ext_real rfl rfl)

/-- Outside the open square lie exactly the four sides. -/
theorem notMem_openSquare_iff (q : Square) :
    coords q ∉ openSquare ↔ ∃ j : Fin 5, j ≠ 0 ∧ q ∈ square.edgeSet j := by
  obtain ⟨h0, h1⟩ := q.1.1.2
  obtain ⟨h2, h3⟩ := q.1.2.2
  simp only [square_edgeSet, Set.mem_ofPred_eq, squareEdgeCond, openSquare, coords, Set.mem_prod,
    Set.mem_Ioo]
  constructor
  · intro hq
    by_contra hc
    push Not at hc
    exact hq ⟨⟨h0.lt_of_ne' (hc 4 (by decide)), h1.lt_of_ne (hc 2 (by decide))⟩,
      h2.lt_of_ne' (hc 1 (by decide)), h3.lt_of_ne (hc 3 (by decide))⟩
  · rintro ⟨j, hj, hjq⟩ ⟨⟨a, b⟩, c, d⟩
    fin_cases j <;> simp_all

/-- The sides are disjoint. -/
theorem side_unique {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) {q : Square}
    (h1 : q ∈ square.edgeSet i) (h2 : q ∈ square.edgeSet j) : i = j := by
  simp only [square_edgeSet, Set.mem_ofPred_eq, squareEdgeCond] at h1 h2
  fin_cases i <;> fin_cases j <;> simp_all <;>
    exact q.2 ⟨by simp [h1, h2], by simp [h1, h2]⟩

/-- A homeomorphism isotopic to the identity keeps each of the four sides. -/
theorem mapsTo_side {h : Square ≃ₜ Square} (hh : h.IsotopicB (Homeomorph.refl Square)) (e : Fin 5)
    (he : e ≠ 0) : Set.MapsTo h (square.edgeSet e) (square.edgeSet e) := by
  intro p hp
  obtain ⟨F⟩ := hh
  have hstay : ∀ t, coords (F (t, p)) ∉ openSquare := by
    intro t ht
    have := coords_mem_openSquare ((F.prop' t).homeomorph).symm _ ht
    rw [show ((F.prop' t).homeomorph).symm (F (t, p)) = p from
      ((F.prop' t).homeomorph).symm_apply_apply p] at this
    exact (notMem_openSquare_iff p).2 ⟨e, he, hp⟩ this
  set Q : Fin 5 → Set unitInterval := fun j => (fun t => F (t, p)) ⁻¹' square.edgeSet j
  have hclosed : ∀ j, IsClosed (Q j) := fun j => by
    refine IsClosed.preimage (by fun_prop) ?_
    rw [square_edgeSet]
    fin_cases j <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  have hcompl : (Q e)ᶜ = ⋃ j ∈ {j : Fin 5 | j ≠ 0 ∧ j ≠ e}, Q j := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro ht
      obtain ⟨j, hj, hjt⟩ := (notMem_openSquare_iff _).1 (hstay t)
      exact ⟨j, ⟨hj, fun hje => ht (hje ▸ hjt)⟩, hjt⟩
    · rintro ⟨j, ⟨hj, hje⟩, hjt⟩ ht
      exact hje (side_unique hj he hjt ht)
  have hclopen : IsClopen (Q e) :=
    ⟨hclosed e,
      isClosed_compl_iff.1 (hcompl ▸ (Set.toFinite _).isClosed_biUnion fun j _ => hclosed j)⟩
  have h1 : (1 : unitInterval) ∈ Q e := by
    show F (1, p) ∈ square.edgeSet e
    rw [F.apply_one]; exact hp
  have h0 : (0 : unitInterval) ∈ Q e := by
    rcases isClopen_iff.1 hclopen with h | h
    · rw [h] at h1; exact h1.elim
    · rw [h]; trivial
  have := h0
  simp only [Q, Set.mem_preimage, F.apply_zero] at this
  exact this

/-- Being part of one side depends only on the class. -/
theorem subset_side_iff {A B : Set Square} (hAB : IsotopyClass.mk A = IsotopyClass.mk B) (e : Fin 5)
    (he : e ≠ 0) : A ⊆ square.edgeSet e ↔ B ⊆ square.edgeSet e := by
  induction Quot.eqvGen_exact hAB with
  | rel A B hr =>
    obtain ⟨h, hh, rfl⟩ := hr
    refine ⟨fun hA => ((mapsTo_side hh e he).mono hA subset_rfl).image_subset, fun hB p hp => ?_⟩
    have hp' : h p ∈ square.edgeSet e := hB ⟨p, hp, rfl⟩
    by_cases hq : coords p ∈ openSquare
    · exact absurd (coords_mem_openSquare h p hq) ((notMem_openSquare_iff _).2 ⟨e, he, hp'⟩)
    · obtain ⟨j, hj, hjp⟩ := (notMem_openSquare_iff p).1 hq
      rwa [← side_unique hj he (mapsTo_side hh j hj hjp) hp']
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans _ _ _ h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ (Quot.eqvGen_sound h₁)).trans (ih₂ (Quot.eqvGen_sound h₂))

/-- The number on a member is the one given there. -/
theorem weightValue_mk {S : Type*} [TopologicalSpace S]
    (a : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r})
    {c : IsotopyClass S} (hc : c ∈ a.1) : IsotopyClass.weightValue a c = (a.2 ⟨c, hc⟩ : ℝ) :=
  dif_pos hc

/-- The weights: `s` on the bottom and the top, `1` on the right and the left, `d` on a
diagonal. -/
def weight (s d : {r : ℝ // 0 < r}) : Fin 5 → {r : ℝ // 0 < r} :=
  ![d, s, ⟨1, one_pos⟩, s, ⟨1, one_pos⟩]

/-- A point of the four sides and the centre. -/
def mark : Fin 5 → unitInterval × unitInterval :=
  ![(⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩), (⟨1 / 2, by norm_num⟩, 0),
    (1, ⟨1 / 2, by norm_num⟩), (⟨1 / 2, by norm_num⟩, 1), (0, ⟨1 / 2, by norm_num⟩)]

/-- The marks are no corners. -/
theorem mark_mem (j : Fin 5) : mark j ∈ squareCornersᶜ := by
  rintro ⟨h1, h2⟩
  fin_cases j <;> simp [mark] at h1 h2

/-- The classes of the edges of either cut square are five. -/
theorem mk_edgeSet_injective {T : IdealTriangulation Square (Fin 2) (Fin 5)}
    (hside : ∀ e, e ≠ 0 → T.edgeSet e = square.edgeSet e)
    (hmark : ⟨mark 0, mark_mem 0⟩ ∈ T.edgeSet 0) :
    Function.Injective fun e => IsotopyClass.mk (T.edgeSet e) := by
  have hm : ∀ j, j ≠ 0 → (⟨mark j, mark_mem j⟩ : Square) ∈ square.edgeSet j := by
    intro j hj
    rw [square_edgeSet]
    fin_cases j <;> simp [mark, squareEdgeCond] at hj ⊢
  have key : ∀ i, i ≠ 0 → ∀ j,
      IsotopyClass.mk (T.edgeSet i) = IsotopyClass.mk (T.edgeSet j) → i = j := by
    intro i hi j hij
    have hsub := (subset_side_iff hij i hi).1 (hside i hi).le
    by_cases hj : j = 0
    · subst hj
      have := (notMem_openSquare_iff _).2 ⟨i, hi, hsub hmark⟩
      exact absurd (by simp [coords, openSquare, mark]; norm_num) this
    · exact (side_unique hj hi (hm j hj) (hsub ((hside j hj).symm ▸ hm j hj))).symm
  intro i j hij
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · rw [hi, hj]
    · exact (key j hj i hij.symm).symm
  · exact key i hi j hij

/-- The weights of the edges of a triangulation, on the classes. -/
def weightsOn (T : IdealTriangulation Square (Fin 2) (Fin 5)) (w : Fin 5 → {r : ℝ // 0 < r}) :
    Σ τ : Set (IsotopyClass Square), τ → {r : ℝ // 0 < r} :=
  ⟨Set.range fun e => IsotopyClass.mk (T.edgeSet e), fun c => w c.2.choose⟩

/-- The weight of a class. -/
theorem weightsOn_apply {T : IdealTriangulation Square (Fin 2) (Fin 5)}
    (hT : Function.Injective fun e => IsotopyClass.mk (T.edgeSet e)) (w : Fin 5 → {r : ℝ // 0 < r})
    (e : Fin 5) : ((weightsOn T w).2 ⟨_, e, rfl⟩ : ℝ) = w e :=
  congrArg (fun i => (w i : ℝ)) (hT (Exists.choose_spec (⟨e, rfl⟩ :
    ∃ i, IsotopyClass.mk (T.edgeSet i) = IsotopyClass.mk (T.edgeSet e))))

/-- The edges of the first cut square are five. -/
theorem injective_square : Function.Injective fun e => IsotopyClass.mk (square.edgeSet e) :=
  mk_edgeSet_injective (fun _ _ => rfl) <| by
    rw [square_edgeSet]; simp [mark, squareEdgeCond]

/-- The edges of the second cut square are five. -/
theorem injective_squareFlip :
    Function.Injective fun e => IsotopyClass.mk (squareFlip.edgeSet e) := by
  refine mk_edgeSet_injective (fun e he => ?_) ?_
  · rw [squareFlip_edgeSet, square_edgeSet]
    fin_cases e
    · exact absurd rfl he
    all_goals rfl
  · rw [squareFlip_edgeSet]; simp [mark, squareFlipEdgeCond]; norm_num

/-- **An example with values**: with `2` on bottom and top and `1` on right and left, a diagonal
of value `1` is replaced by one of value `(2 * 2 + 1 * 1) / 1 = 5`. -/
theorem isPtolemyMove_square :
    IsotopyClass.IsPtolemyMove (weightsOn square (weight ⟨2, two_pos⟩ ⟨1, one_pos⟩))
      (weightsOn squareFlip (weight ⟨2, two_pos⟩ ⟨5, by norm_num⟩)) := by
  refine ⟨Fin 2, Fin 5, square, squareFlip, 0, 1, 2, 0,
    fun e => weight ⟨2, two_pos⟩ ⟨1, one_pos⟩ e,
    fun e => weight ⟨2, two_pos⟩ ⟨5, by norm_num⟩ e, by decide,
    (by convert Surface.IdealTriangulationMovesSanity.isDiagonalExchange_square.1), rfl, rfl,
    fun e => (dif_pos ⟨e, rfl⟩).trans (weightsOn_apply injective_square _ e),
    fun e => (dif_pos ⟨e, rfl⟩).trans (weightsOn_apply injective_squareFlip _ e),
    fun e he => ?_, ?_⟩
  · change e ≠ 0 at he
    fin_cases e
    · exact absurd rfl he
    all_goals rfl
  · show ((weight _ _ 0 : {r : ℝ // 0 < r}) : ℝ) =
      (weight _ _ (1 : Fin 5) * weight _ _ (3 : Fin 5) +
        weight _ _ (2 : Fin 5) * weight _ _ (4 : Fin 5)) / weight _ _ (0 : Fin 5)
    simp [weight]
    norm_num

/-- With `1` on all sides and `7` on the old diagonal the new diagonal gets `2 / 7`. -/
theorem isPtolemyMove_square_seven :
    IsotopyClass.IsPtolemyMove (weightsOn square (weight ⟨1, one_pos⟩ ⟨7, by norm_num⟩))
      (weightsOn squareFlip (weight ⟨1, one_pos⟩ ⟨2 / 7, by norm_num⟩)) := by
  refine ⟨Fin 2, Fin 5, square, squareFlip, 0, 1, 2, 0,
    fun e => weight ⟨1, one_pos⟩ ⟨7, by norm_num⟩ e,
    fun e => weight ⟨1, one_pos⟩ ⟨2 / 7, by norm_num⟩ e, by decide,
    (by convert Surface.IdealTriangulationMovesSanity.isDiagonalExchange_square.1), rfl, rfl,
    fun e => (dif_pos ⟨e, rfl⟩).trans (weightsOn_apply injective_square _ e),
    fun e => (dif_pos ⟨e, rfl⟩).trans (weightsOn_apply injective_squareFlip _ e),
    fun e he => ?_, ?_⟩
  · change e ≠ 0 at he
    fin_cases e
    · exact absurd rfl he
    all_goals rfl
  · show ((weight _ _ 0 : {r : ℝ // 0 < r}) : ℝ) =
      (weight _ _ (1 : Fin 5) * weight _ _ (3 : Fin 5) +
        weight _ _ (2 : Fin 5) * weight _ _ (4 : Fin 5)) / weight _ _ (0 : Fin 5)
    simp [weight]
    norm_num

/-- A move can lead from values of at least `1` to one of `2 / 7`. -/
theorem exists_isPtolemyMove_small :
    ∃ (S : Type) (_ : TopologicalSpace S)
      (a b : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}),
      IsotopyClass.IsPtolemyMove a b ∧ (∀ c, 1 ≤ (a.2 c : ℝ)) ∧ ∃ c, (b.2 c : ℝ) = 2 / 7 := by
  refine ⟨Square, inferInstance, _, _, isPtolemyMove_square_seven, ?_,
    ⟨_, 0, rfl⟩, weightsOn_apply injective_squareFlip _ 0⟩
  rintro ⟨_, e, rfl⟩
  rw [weightsOn_apply injective_square]
  fin_cases e <;> simp [weight]

/-- The numbers on the classes are never negative, -/
theorem weighted_value_nonneg :
    ∀ (a : Σ τ : Set (IsotopyClass Bool), τ → {r : ℝ // 0 < r}) (c : IsotopyClass Bool),
      0 ≤ IsotopyClass.weightValue a c := fun a c => by
  rw [IsotopyClass.weightValue]
  split_ifs with h
  · exact (a.2 ⟨c, h⟩).2.le
  · exact le_rfl

/-- and the empty family gives the number `0` everywhere. -/
theorem weighted_value_empty (c : IsotopyClass Bool) :
    IsotopyClass.weightValue
      (⟨∅, fun d => d.2.elim⟩ : Σ τ : Set (IsotopyClass Bool), τ → {r : ℝ // 0 < r}) c = 0 :=
  dif_neg (Set.notMem_empty c)

/-- **A failure**: from all values `1` no move gives a new arc the value `3`, as
`(1 + 1) / 1 = 2`. -/
theorem not_isPtolemyMove_three :
    ¬ IsotopyClass.IsPtolemyMove (weightsOn square fun _ => ⟨1, one_pos⟩)
      (weightsOn squareFlip fun e => if e = 0 then ⟨3, three_pos⟩ else ⟨1, one_pos⟩) := by
  rintro ⟨F, E, T, T', f₁, f₂, k₁, k₂, x, y, hne, -, ha, hb, hx, hy, hother, hnew⟩
  have hx1 : ∀ e, x e = 1 := fun e => by
    have he : IsotopyClass.mk (T.edgeSet e) ∈
        Set.range fun i => IsotopyClass.mk (square.edgeSet i) :=
      ha.ge ⟨e, rfl⟩
    rw [← hx e, weightValue_mk _ he]
    rfl
  have h0 : IsotopyClass.mk (squareFlip.edgeSet 0) ∈
      Set.range (fun e => IsotopyClass.mk (T'.edgeSet e)) := hb ▸ ⟨0, rfl⟩
  obtain ⟨e₀, he₀ : IsotopyClass.mk (T'.edgeSet e₀) = _⟩ := h0
  have he : IsotopyClass.mk (T'.edgeSet e₀) ∈
      Set.range fun i => IsotopyClass.mk (squareFlip.edgeSet i) := he₀ ▸ ⟨0, rfl⟩
  have e' := hy e₀
  rw [weightValue_mk _ he] at e'
  have hy3 : y e₀ = 3 := by
    rw [← e']
    refine (congrArg (fun c => (((weightsOn squareFlip fun e =>
      if e = 0 then (⟨3, three_pos⟩ : {r : ℝ // 0 < r}) else ⟨1, one_pos⟩).2 c :
        {r : ℝ // 0 < r}) : ℝ)) (Subtype.ext he₀ :
          (⟨_, he⟩ : (weightsOn squareFlip _).1) = ⟨_, 0, rfl⟩)).trans ?_
    exact (weightsOn_apply injective_squareFlip _ 0).trans (by simp)
  by_cases hee : e₀ = T.side f₁ k₁
  · subst hee
    rw [hy3, hx1, hx1, hx1, hx1, hx1] at hnew
    norm_num at hnew
  · rw [hother e₀ hee, hx1] at hy3
    norm_num at hy3

/-! ### Punctured surfaces without boundary -/

/-- Distinct edges of a triangulated punctured surface are not isotopic: their lambda lengths are
independent. -/
theorem injective_mk_edgeSet {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) :
    Function.Injective fun e => IsotopyClass.mk (T.edgeSet e) := by
  classical
  intro e e' h
  obtain ⟨-, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
  by_contra hne
  let v : E → {r : ℝ // 0 < r} := fun i => if i = e then ⟨2, two_pos⟩ else ⟨1, one_pos⟩
  have h' := DecoratedSpace.signedLength_eq_of_mk_eq hS (Φ.symm v) h
  have he := hΦ (Φ.symm v) e
  rw [h', ← hΦ (Φ.symm v) e', Φ.apply_symm_apply] at he
  simp [v, Ne.symm hne] at he

/-- On a punctured surface the members of an ideal triangulation are classes of ideal arcs. -/
theorem exists_isIdealArc_of_mem {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {τ : Set (IsotopyClass S)}
    (hτ : IsotopyClass.IsIdealTriangulation τ) {c : IsotopyClass S} (hc : c ∈ τ) :
    ∃ A, IsIdealArc ι A ∧ IsotopyClass.mk A = c := by
  obtain ⟨F, E, T, rfl⟩ := hτ
  obtain ⟨e, rfl⟩ := hc
  obtain ⟨a, ha, hr, h0, h1⟩ := T.exists_embedding_edgeSet hS e
  exact ⟨T.edgeSet e, ⟨a, ha, hr, h0, h1, T.not_exists_disc_edgeSet hS e⟩, rfl⟩

/-- Homeomorphisms send ideal triangulations to ideal triangulations. -/
theorem isIdealTriangulation_image {S : Type*} [TopologicalSpace S] (h : S ≃ₜ S)
    {τ : Set (IsotopyClass S)} (hτ : IsotopyClass.IsIdealTriangulation τ) :
    IsotopyClass.IsIdealTriangulation (IsotopyClass.map h '' τ) := by
  obtain ⟨F, E, T, rfl⟩ := hτ
  refine ⟨F, E, T.congr h, ?_⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun e => by rw [Surface.IdealTriangulation.congr_edgeSet]; rfl)

/-- **Triangulations on the Farey set.**  On a punctured surface the ideal triangulations up to
isotopy are those that the triangulations on the Farey set of its universal cover lift: their
members are the classes of the edges under the lifted ones. -/
theorem isIdealTriangulation_iff_fareySet {S Sbar E G C : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [TopologicalSpace E] [Group G] [CircularOrder C] [MulAction G C]
    [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {κ : Type}
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (T : FareySet.IdealTriangulation G p cusp κ) {τ : Set (IsotopyClass S)} :
    IsotopyClass.IsIdealTriangulation τ ↔
      ∃ (U : FareySet.IdealTriangulation G p cusp κ) (m : ℕ)
        (U₀ : Surface.IdealTriangulation S (Fin m) κ) (π : C × C × C → Fin m × Fin 3),
        FareySet.IdealTriangulation.IsCornerMap G U.label U₀.side π ∧
        FareySet.HasFaceLifts p cusp U.label U₀ π ∧
        τ = Set.range fun e => IsotopyClass.mk (U₀.edgeSet e) := by
  constructor
  · rintro ⟨F, E', T₁, rfl⟩
    obtain ⟨U, m, U₀, π, σ, hπ, hL, h⟩ := T.exists_isotopic_edgeSet hS T₁
    refine ⟨U, m, U₀, π, hπ, hL, (σ.surjective.range_comp _).symm.trans ?_⟩
    exact congrArg Set.range (funext fun e => (Quot.sound (h e)).symm)
  · rintro ⟨U, m, U₀, π, -, -, rfl⟩
    exact ⟨Fin m, κ, U₀, rfl⟩

/-- The inclusion of the once-punctured torus in the torus. -/
theorem isPuncturedSurface_torus :
    Surface.IsPuncturedSurface (Subtype.val : Surface.puncturedTorus → Circle × Circle) 1 1 := by
  have hrange : (Set.range (Subtype.val : Surface.puncturedTorus → Circle × Circle))ᶜ = {1} := by
    ext z
    simp [Surface.puncturedTorus]
  exact ⟨Surface.isOfType_of_homeomorph_standard Surface.torusHomeomorphStandard,
    Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
    by rw [hrange]; exact Set.finite_singleton _, by rw [hrange, Set.ncard_singleton]⟩

/-- **An example**: the sphere with three punctures and the once-punctured torus have ideal
triangulations with `6g - 6 + 3n = 3` classes of arcs. -/
theorem exists_isIdealTriangulation_ncard :
    (∃ τ : Set (IsotopyClass twicePuncturedPlane),
        IsotopyClass.IsIdealTriangulation τ ∧ τ.ncard = 3) ∧
      ∃ τ : Set (IsotopyClass Surface.puncturedTorus),
        IsotopyClass.IsIdealTriangulation τ ∧ τ.ncard = 3 :=
  ⟨⟨_, ⟨_, _, planeTriangulation, rfl⟩, by
      rw [Set.ncard_range_of_injective (injective_mk_edgeSet isPuncturedSurface_incl _)]; simp⟩,
    ⟨_, ⟨_, _, IdealTriangulation.puncturedTorus, rfl⟩, by
      rw [Set.ncard_range_of_injective (injective_mk_edgeSet isPuncturedSurface_torus _)]; simp⟩⟩

/-- **An example without boundary, with coinciding sides**: on the once-punctured torus the arc of
value `1` between two arcs of values `2` and `3` is replaced by one of value `2² + 3² = 13`. -/
theorem exists_isPtolemyMove_torus :
    ∃ a b : Σ τ : Set (IsotopyClass Surface.puncturedTorus), τ → {x : ℝ // 0 < x},
      IsotopyClass.IsPtolemyMove a b ∧ IsotopyClass.IsIdealTriangulation b.1 ∧
        ∃ c ∈ b.1, ∃ hc : c ∈ b.1, (b.2 ⟨c, hc⟩ : ℝ) = 13 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  let T := IdealTriangulation.puncturedTorus
  have he : T.side 0 0 = T.side 1 1 := rfl
  let T' := T.diagonalExchange hne he
  let x : Fin 3 → {r : ℝ // 0 < r} := ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]
  let y : Fin 3 → {r : ℝ // 0 < r} := ![⟨13, by norm_num⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]
  let weigh :
      IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3) → (Fin 3 → {r : ℝ // 0 < r}) →
      Σ τ : Set (IsotopyClass Surface.puncturedTorus), τ → {r : ℝ // 0 < r} :=
    fun U w => ⟨Set.range fun e => IsotopyClass.mk (U.edgeSet e), fun c => w c.2.choose⟩
  have hw : ∀ U w e, ((weigh U w).2 ⟨_, e, rfl⟩ : ℝ) = w e := fun U w e =>
    congrArg (fun i => (w i : ℝ)) (injective_mk_edgeSet isPuncturedSurface_torus U
      (Exists.choose_spec (⟨e, rfl⟩ :
        ∃ i, IsotopyClass.mk (U.edgeSet i) = IsotopyClass.mk (U.edgeSet e))))
  refine ⟨weigh T x, weigh T' y, ⟨Fin 2, Fin 3, T, T', 0, 1, 0, 1, fun e => x e, fun e => y e,
    hne, by convert T.isDiagonalExchange_diagonalExchange hne he, rfl, rfl,
    fun e => (dif_pos ⟨e, rfl⟩).trans (hw T x e),
    fun e => (dif_pos ⟨e, rfl⟩).trans (hw T' y e), fun e h => ?_, ?_⟩,
    ⟨_, _, T', rfl⟩, _, ⟨0, rfl⟩, ⟨0, rfl⟩, hw T' y 0⟩
  · change e ≠ 0 at h
    fin_cases e
    · exact absurd rfl h
    all_goals rfl
  · show (y 0 : ℝ) = ((x (T.side 0 1) : ℝ) * x (T.side 1 2) + x (T.side 0 2) * x (T.side 1 0)) /
      x (T.side 0 0)
    rw [show T.side 0 1 = 1 from rfl, show T.side 1 2 = 1 from rfl, show T.side 0 2 = 2 from rfl,
      show T.side 1 0 = 2 from rfl, show T.side 0 0 = 0 from rfl]
    simp [x, y]
    norm_num

/-- **A failure, the opposite sides are multiplied**: on the sphere with three punctures the flip
at an arc of value `1`, the others having `2` and `3`, puts these two in turn around the
quadrilateral `2, 3, 3, 2`; the new value is `2 * 3 + 3 * 2 = 12`, not `2 * 2 + 3 * 3 = 13`. -/
theorem not_isPtolemyMove_adjacent :
    ∀ (T' : IdealTriangulation twicePuncturedPlane (Fin 2) (Fin 3))
      (a b : Σ τ : Set (IsotopyClass twicePuncturedPlane), τ → {r : ℝ // 0 < r}),
      planeTriangulation.IsDiagonalExchange T' 0 0 1 0 →
      a.1 = Set.range (fun e => IsotopyClass.mk (planeTriangulation.edgeSet e)) →
      b.1 = Set.range (fun e => IsotopyClass.mk (T'.edgeSet e)) →
      (∀ e he, (a.2 ⟨IsotopyClass.mk (planeTriangulation.edgeSet e), he⟩ : ℝ) = ![1, 2, 3] e) →
      (∀ e he, (b.2 ⟨IsotopyClass.mk (T'.edgeSet e), he⟩ : ℝ) = ![13, 2, 3] e) →
      ¬ IsotopyClass.IsPtolemyMove a b := by
  intro T' a b hex ha hb hva hvb
  rintro ⟨F, E, T, T'', f₁, f₂, k₁, k₂, x, y, hne, hex', hTa, hTb, hx, hy, hother, hnew⟩
  have hS : Surface.IsPuncturedSurface incl 0 3 := isPuncturedSurface_incl
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  obtain ⟨-, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS planeTriangulation
  obtain ⟨p, hp⟩ := Φ.surjective fun e => ⟨![1, 2, 3] e / Real.sqrt 2,
    div_pos (by fin_cases e <;> norm_num) h2⟩
  let lam : Set twicePuncturedPlane → ℝ := fun A =>
    Real.sqrt 2 * Real.exp (DecoratedSpace.signedLength p A / 2)
  have hval : ∀ e, lam (planeTriangulation.edgeSet e) = ![1, 2, 3] e := fun e => by
    simp only [lam, ← hΦ, hp]
    exact mul_div_cancel₀ _ h2.ne'
  have hclass : ∀ {A B : Set twicePuncturedPlane}, IsotopyClass.mk A = IsotopyClass.mk B →
      lam A = lam B := fun h => by
    simp only [lam, DecoratedSpace.signedLength_eq_of_mk_eq hS p h]
  have hxl : ∀ e, x e = lam (T.edgeSet e) := fun e => by
    have he : IsotopyClass.mk (T.edgeSet e) ∈ a.1 := hTa.ge ⟨e, rfl⟩
    obtain ⟨j, hj⟩ := ha.le he
    rw [← hx e, weightValue_mk _ he, ← hclass hj, hval,
      ← hva j (ha.ge ⟨j, rfl⟩)]
    exact congrArg (fun c => ((a.2 c : {r : ℝ // 0 < r}) : ℝ)) (Subtype.ext hj.symm)
  have hyl : ∀ e, y e = lam (T''.edgeSet e) := fun e => by
    classical
    obtain ⟨hprod, hkeep⟩ := DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T'' hne hex' p
    by_cases h : e = T.side f₁ k₁
    · rw [h, hnew, hxl, hxl, hxl, hxl, hxl, div_eq_iff (mul_pos h2 (Real.exp_pos _)).ne',
        mul_comm (lam (T''.edgeSet _))]
      exact hprod.symm
    · rw [hother e h, hxl]
      exact (hkeep e h).symm
  have hm : IsotopyClass.mk (T'.edgeSet 0) ∈ b.1 := hb.ge ⟨0, rfl⟩
  obtain ⟨e, he : IsotopyClass.mk (T''.edgeSet e) = _⟩ := hTb.le hm
  have h13 : lam (T'.edgeSet 0) = 13 := by
    rw [← hclass he, ← hyl e, ← hy e, he, weightValue_mk _ hm, hvb 0 hm]
    rfl
  have key : lam (planeTriangulation.edgeSet 0) * lam (T'.edgeSet 0) =
      lam (planeTriangulation.edgeSet 1) * lam (planeTriangulation.edgeSet 2) +
        lam (planeTriangulation.edgeSet 2) * lam (planeTriangulation.edgeSet 1) :=
    (DecoratedSpace.ptolemy_of_isDiagonalExchange hS planeTriangulation T'
      (show (0 : Fin 2) ≠ 1 by decide) hex p).1
  rw [hval, hval, hval, h13] at key
  simp at key
  norm_num at key

/-! ### Properties of Ptolemy moves -/

/-- **A move can be undone**: flipping the new diagonal back restores the old triangulation and
all its weights, `(a c + b d) / ((a c + b d) / e) = e`. -/
theorem isPtolemyMove_symm {S : Type*} [TopologicalSpace S]
    {a b : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}}
    (h : IsotopyClass.IsPtolemyMove a b) : IsotopyClass.IsPtolemyMove b a :=
  h.symm

/-- **Lambda lengths move by Ptolemy moves**: the lambda lengths of one decorated metric on two
triangulations that differ by a flip are related by a move. -/
theorem isPtolemyMove_lambdaLength {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {N : ℕ} {E : Type}
    {T T' : IdealTriangulation S (Fin N) E} {f₁ f₂ : Fin N} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (p : DecoratedSpace ι) :
    ∃ a b : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r},
      IsotopyClass.IsPtolemyMove a b ∧
      ∀ e, IsotopyClass.weightValue a (IsotopyClass.mk (T.edgeSet e)) =
          Real.sqrt 2 * Real.exp (DecoratedSpace.signedLength p (T.edgeSet e) / 2) ∧
        IsotopyClass.weightValue b (IsotopyClass.mk (T'.edgeSet e)) =
          Real.sqrt 2 * Real.exp (DecoratedSpace.signedLength p (T'.edgeSet e) / 2) := by
  refine ⟨_, _, DecoratedSpace.isPtolemyMove_of_isDiagonalExchange hS
    (fun F E _ T T' f₁ f₂ k₁ k₂ hne hex h =>
      DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hex h) hne hex p, fun e => ?_⟩
  exact ⟨(dif_pos ⟨e, rfl⟩).trans (DecoratedSpace.coe_lambdaCoord hS
      (Set.range fun e => IsotopyClass.mk (T.edgeSet e)) p (A := T.edgeSet e) ⟨e, rfl⟩),
    (dif_pos ⟨e, rfl⟩).trans (DecoratedSpace.coe_lambdaCoord hS
      (Set.range fun e => IsotopyClass.mk (T'.edgeSet e)) p (A := T'.edgeSet e) ⟨e, rfl⟩)⟩

/-- **Moves are consistent**: on a punctured surface two chains of moves between the same two
triangulations send the same numbers to the same numbers; in particular a chain of flips that
returns, such as the five flips of a pentagon, changes no number. -/
theorem eq_of_reflTransGen_isPtolemyMove {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    {σ τ : Set (IsotopyClass S)} (hσ : IsotopyClass.IsIdealTriangulation σ)
    {x : σ → {r : ℝ // 0 < r}} {y y' : τ → {r : ℝ // 0 < r}}
    (h : Relation.ReflTransGen IsotopyClass.IsPtolemyMove ⟨σ, x⟩ ⟨τ, y⟩)
    (h' : Relation.ReflTransGen IsotopyClass.IsPtolemyMove ⟨σ, x⟩ ⟨τ, y'⟩) : y = y' := by
  have hptol : DecoratedSpace.HasPtolemyRelation ι := fun F E _ T T' f₁ f₂ k₁ k₂ hne hex p =>
    DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hex p
  have hcoord : DecoratedSpace.HasLambdaCoordinates ι := fun F E T => by
    obtain ⟨hfin, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
    refine ⟨hfin, ?_⟩
    have hfun : (fun (p : DecoratedSpace ι) e =>
        (⟨Real.exp (DecoratedSpace.signedLength p (T.edgeSet e) / 2), Real.exp_pos _⟩ :
          {r : ℝ // 0 < r})) = Φ := funext fun p => funext fun e => Subtype.ext (hΦ p e).symm
    exact hfun ▸ Φ.bijective
  obtain ⟨p, rfl⟩ := (DecoratedSpace.lambdaCoord_bijective hS hcoord hσ).2 x
  exact (DecoratedSpace.lambdaPoint_of_reflTransGen hS hptol h rfl).trans
    (DecoratedSpace.lambdaPoint_of_reflTransGen hS hptol h' rfl).symm

end Teichmuller.IdealArcSanity

end
