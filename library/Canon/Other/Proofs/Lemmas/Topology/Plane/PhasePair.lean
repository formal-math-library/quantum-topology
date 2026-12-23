import Canon.Other.Proofs.Lemmas.Topology.MovePoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A map to the circle that winds around two given points

A manifold with charts in the plane has, for two points `p` and `q` that a connected open set
joins away from `p`, a map to the circle on the complement of the two points that reads `t ↦
exp (2πit)` on loops as close to either point as we like.

## Main results

* `Canon.exists_circleMap_winding_pair`
-/

noncomputable section

open Set Metric Topology Filter Function Real
open scoped unitInterval

namespace Canon

namespace PhasePair

/-- The weight with which the outside value is mixed in. -/
private def weight (z : ℂ) : ℝ := max 0 (min 1 (‖z‖ - 2))

/-- The quotient of the distances from `0` and `1`, mixed with `1` far away. -/
private def ratio (z : ℂ) : ℂ := (1 - (weight z : ℂ)) * (z / (z - 1)) + weight z

private theorem weight_of_le {z : ℂ} (h : ‖z‖ ≤ 2) : weight z = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem ratio_of_le {z : ℂ} (h : ‖z‖ ≤ 2) : ratio z = z / (z - 1) := by
  simp [ratio, weight_of_le h]

private theorem ratio_of_three_le {z : ℂ} (h : 3 ≤ ‖z‖) : ratio z = 1 := by
  have : weight z = 1 := by
    rw [weight, min_eq_left (by linarith), max_eq_right zero_le_one]
  simp [ratio, this]

private theorem continuousOn_ratio : ContinuousOn ratio {1}ᶜ := by
  have hw : Continuous weight := by unfold weight; fun_prop
  refine ((continuous_const.sub (Complex.continuous_ofReal.comp hw)).continuousOn.mul
    (continuousOn_id.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_)).add
    (Complex.continuous_ofReal.comp hw).continuousOn
  exact sub_ne_zero.2 hz

private theorem ratio_ne_zero {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ratio z ≠ 0 := by
  rcases le_or_gt ‖z‖ 2 with h | h
  · rw [ratio_of_le h]
    exact div_ne_zero h0 (sub_ne_zero.2 h1)
  intro hz
  have hre : 0 < (z / (z - 1)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 h1))
    have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hle : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith [norm_nonneg z]
  have hμ0 : 0 ≤ weight z := le_max_left _ _
  have hμ1 : weight z ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have := congrArg Complex.re hz
  simp only [ratio, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, sub_self,
    Complex.zero_re] at this
  rcases hμ1.lt_or_eq with hlt | heq
  · nlinarith [mul_pos (sub_pos.2 hlt) hre]
  · rw [heq] at this; linarith

/-- The direction of the ratio, `1` at the two poles. -/
private def phase (z : ℂ) : Circle :=
  if h : ratio z = 0 then 1
  else ⟨ratio z / ‖ratio z‖, mem_sphere_zero_iff_norm.2 (by simp [h])⟩

private theorem coe_phase {z : ℂ} (h : ratio z ≠ 0) :
    (phase z : ℂ) = ratio z / ‖ratio z‖ := by simp [phase, h]

private theorem phase_of_three_le {z : ℂ} (h : 3 ≤ ‖z‖) : phase z = 1 :=
  Subtype.ext (by rw [coe_phase] <;> simp [ratio_of_three_le h])

private theorem continuousOn_phase : ContinuousOn phase ({0, 1} : Set ℂ)ᶜ := by
  have hne : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, ratio z ≠ 0 := fun z hz => by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact ratio_ne_zero hz.1 hz.2
  have hr : ContinuousOn ratio ({0, 1} : Set ℂ)ᶜ :=
    continuousOn_ratio.mono (compl_subset_compl.2 (by simp))
  refine (IsEmbedding.subtypeVal.continuousOn_iff).2 ?_
  refine (hr.div (Complex.continuous_ofReal.comp_continuousOn hr.norm) fun z hz => ?_).congr
    fun z hz => coe_phase (hne z hz)
  simp [hne z hz]

/-- The point where the ratio has a given value. -/
private def root (w : ℂ) : ℂ := w / (w - 1)

private theorem phase_root {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hr : ‖root w‖ ≤ 2) :
    root w ≠ 0 ∧ root w ≠ 1 ∧ (phase (root w) : ℂ) = w / ‖w‖ := by
  have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  have hsub : root w - 1 = 1 / (w - 1) := by rw [root]; field_simp; ring
  have hrat : ratio (root w) = w := by
    rw [ratio_of_le hr, hsub, root]
    field_simp
  refine ⟨div_ne_zero hw0 h1, fun h => ?_, by rw [coe_phase (hrat.symm ▸ hw0), hrat]⟩
  rw [h, sub_self] at hsub
  exact one_div_ne_zero h1 hsub.symm

end PhasePair

open PhasePair

variable {Y : Type*} [TopologicalSpace Y]

/-- Off two points `p` and `q` of a plane manifold, with the complement of `p` connected, a map
to the circle reads `t ↦ exp (2πit)` on some loop in every neighbourhood of `p` and of `q`. -/
theorem exists_circleMap_winding_pair [T2Space Y] [ChartedSpace ℂ Y] {p q : Y} (hpq : p ≠ q)
    (hc : IsPreconnected ({p}ᶜ : Set Y)) :
    ∃ g : C(({p, q}ᶜ : Set Y), Circle), ∀ a ∈ ({p, q} : Set Y), ∀ U ∈ 𝓝 a,
      ∃ (y : ({p, q}ᶜ : Set Y)) (l : Path y y), (∀ t, (l t : Y) ∈ U) ∧
        ∀ t : I, g (l t) = Circle.exp (2 * π * t) := by
  classical
  set c := chartAt ℂ p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 c.open_target _ (c.map_source (mem_chart_source ℂ p))
  let u : OpenPartialHomeomorph ℂ Y := (OpenPartialHomeomorph.univBall (c p) ε).trans c.symm
  have hus : u.source = univ := eq_univ_of_forall fun z => ⟨by simp, hball (by
    rw [← OpenPartialHomeomorph.univBall_target (c p) hε]
    exact OpenPartialHomeomorph.map_source _ (by simp))⟩
  have hu : IsOpenEmbedding u := u.isOpenEmbedding hus
  have hu0 : u 0 = p := by simp [u, c.left_inv (mem_chart_source ℂ p)]
  obtain ⟨h, hh, hfix⟩ := exists_homeomorph_move ℂ isOpen_compl_singleton hc
    (x := u 1) (y := q) (fun h1 => one_ne_zero (hu.injective ((mem_singleton_iff.1 h1).trans
      hu0.symm))) hpq.symm
  let j : ℂ → Y := fun z => h (u z)
  have hj : IsOpenEmbedding j := h.isOpenEmbedding.comp hu
  have hj0 : j 0 = p := by simp [j, hu0, hfix p (by simp)]
  have hj1 : j 1 = q := hh
  have hval : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 → j z ∈ ({p, q}ᶜ : Set Y) := fun {z} h0 h1 => by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun e => h0 (hj.injective (e.trans hj0.symm)),
      fun e => h1 (hj.injective (e.trans hj1.symm))⟩
  let g : Y → Circle := extend j phase fun _ => 1
  have hgj : ∀ z, g (j z) = phase z := fun z => hj.injective.extend_apply _ _ z
  have hg : ContinuousOn g ({p, q}ᶜ : Set Y) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxr : x ∈ range j
    · obtain ⟨z, rfl⟩ := hxr
      refine hj.continuousAt_iff.1 ?_
      refine (continuousOn_phase.continuousAt
        ((toFinite _).isClosed.isOpen_compl.mem_nhds ?_)).congr
        (Eventually.of_forall fun w => (hgj w).symm)
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx ⊢
      exact ⟨fun e => hx.1 (e ▸ hj0), fun e => hx.2 (e ▸ hj1)⟩
    · have hK : IsCompact (j '' closedBall 0 3) :=
        (isCompact_closedBall _ _).image hj.continuous
      refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
        fun hh => hxr (image_subset_range _ _ hh)] with w hw
      by_cases hwr : w ∈ range j
      · obtain ⟨z, rfl⟩ := hwr
        rw [hgj, phase_of_three_le]
        exact le_of_not_ge fun hle => hw ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩
      · exact (extend_apply' phase (fun _ => (1 : Circle)) w fun ⟨z, hz⟩ => hwr ⟨z, hz⟩).symm
  refine ⟨⟨fun x => g x, hg.comp_continuous continuous_subtype_val fun x => x.2⟩,
    fun a ha U hU => ?_⟩
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≠ 1 →
      (∀ w : ℂ, ‖w‖ = ρ → ‖root w‖ ≤ 2 ∧ j (root w) ∈ U) →
      ∃ (y : ({p, q}ᶜ : Set Y)) (l : Path y y), (∀ t, (l t : Y) ∈ U) ∧
        ∀ t : I, g (l t) = Circle.exp (2 * π * t) := by
    intro ρ hρ hρ1 hρU
    let w : I → ℂ := fun t => (ρ : ℂ) * (Circle.exp (2 * π * t) : ℂ)
    have hwn : ∀ t, ‖w t‖ = ρ := fun t => by
      simp only [w, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ]
    have hw0 : ∀ t, w t ≠ 0 := fun t e => hρ.ne' (by rw [← hwn t, e, norm_zero])
    have hw1 : ∀ t, w t ≠ 1 := fun t e => hρ1 (by rw [← hwn t, e, norm_one])
    have hp := fun t => phase_root (hw0 t) (hw1 t) (hρU _ (hwn t)).1
    have hcont : Continuous fun t => j (root (w t)) := by
      refine hj.continuous.comp ((show Continuous w by fun_prop).div ?_ fun t => sub_ne_zero.2
        (hw1 t))
      exact (show Continuous w by fun_prop).sub continuous_const
    refine ⟨⟨j (root (w 0)), hval (hp 0).1 (hp 0).2.1⟩,
      { toFun := fun t => ⟨j (root (w t)), hval (hp t).1 (hp t).2.1⟩
        continuous_toFun := hcont.subtype_mk _
        source' := rfl
        target' := Subtype.ext (congrArg (fun v => j (root v)) (by simp [w])) },
      fun t => (hρU _ (hwn t)).2, fun t => ?_⟩
    show g (j (root (w t))) = _
    rw [hgj]
    refine Subtype.ext ((hp t).2.2.trans ?_)
    rw [hwn]
    simp [w, hρ.ne']
  rcases ha with rfl | ha
  · obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hj.continuous.continuousAt.preimage_mem_nhds
      (x := (0 : ℂ)) (hj0.symm ▸ hU))
    refine key (min (r / 4) (1 / 4)) (by positivity) (by linarith [min_le_right (r / 4) (1 / 4)])
      fun w hw => ?_
    have hwb : ‖w‖ ≤ r / 4 ∧ ‖w‖ ≤ 1 / 4 := le_min_iff.1 hw.le
    have h1 : 3 / 4 ≤ ‖w - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, norm_sub_rev] at this
      linarith
    have hle : ‖root w‖ ≤ 2 * ‖w‖ := by
      rw [root, norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg w]
    exact ⟨by linarith, hrU (mem_ball_zero_iff.2 (by linarith))⟩
  · rw [mem_singleton_iff] at ha; subst ha
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hj.continuous.continuousAt.preimage_mem_nhds
      (x := (1 : ℂ)) (hj1.symm ▸ hU))
    have hρ : (4 : ℝ) ≤ 4 + 4 / r := by have : 0 < 4 / r := (by positivity); linarith
    refine key (4 + 4 / r) (by linarith) (by linarith) fun w hw => ?_
    have h1 : 3 + 4 / r ≤ ‖w - 1‖ := by
      have := norm_sub_norm_le w (1 : ℂ)
      rw [norm_one] at this
      linarith
    have hpos : 0 < 4 / r := by positivity
    have hne : w - 1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have hsub : root w - 1 = (w - 1)⁻¹ := by rw [root]; field_simp; ring
    have hsmall : ‖root w - 1‖ ≤ (3 + 4 / r)⁻¹ := by
      rw [hsub, norm_inv]
      exact inv_anti₀ (by linarith) h1
    have hinv : (3 + 4 / r)⁻¹ < r := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith), mul_add]
      have : r * (4 / r) = 4 := mul_div_cancel₀ _ hr.ne'
      linarith
    have hone : (3 + 4 / r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨?_, hrU (mem_ball_iff_norm.2 (by linarith))⟩
    have := norm_le_norm_sub_add (root w) 1
    rw [norm_one] at this
    linarith

end Canon
