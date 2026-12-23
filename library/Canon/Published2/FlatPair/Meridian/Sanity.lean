/-
Tests for the meridians of a flat chart.
-/
import Canon.Lemmas.Topology.BranchedCover.Simple
import Canon.Published2.FlatPair.Meridian
import Canon.Topology.BranchedCover.Simple
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Tests for meridians in a flat chart

* In `ℂ × ℝ` the meridian of the axis cannot be contracted in the complement of the axis.
* A meridian is the boundary of a disc that meets the subset in one point, with the sense of the
  unit circle.
* The class of a meridian is a meridian in the sense of `IsMeridianAt`.
-/

namespace Published2.FlatPairMeridianSanity

open Complex Set Topology FlatPair

variable {X H : Type*} [TopologicalSpace X] [TopologicalSpace H] {D : Set X}

/-- A meridian is the boundary of a disc which meets the subset in its centre only. -/
theorem exists_disc {e : OpenPartialHomeomorph X (ℂ × H)} (he : IsFlatChart D e) (p : H) {r : ℝ}
    (hr : 0 < r) (hp : ∀ z : ℂ, ‖z‖ ≤ r → (z, p) ∈ e.target) :
    ∃ d : ℂ → X, ContinuousOn d (Metric.closedBall 0 1) ∧ (∀ z, ‖z‖ ≤ 1 → (d z ∈ D ↔ z = 0)) ∧
      ∀ u : Circle, (meridian he p hr hp u : X) = d u := by
  have hm : ∀ z : ℂ, ‖z‖ ≤ 1 → ((r * z : ℂ), p) ∈ e.target := fun z hz => hp _ (by
    simpa [abs_of_pos hr] using mul_le_mul_of_nonneg_left hz hr.le)
  refine ⟨fun z => e.symm (r * z, p), e.continuousOn_symm.comp (by fun_prop)
    fun z hz => hm z (mem_closedBall_zero_iff.1 hz),
    fun z hz => (he.symm_apply_mem_iff (hm z hz)).trans ?_, fun u => rfl⟩
  simp [hr.ne']

/-- The meridian of radius one of the axis of `ℂ × ℝ` is the unit circle, run counterclockwise. -/
theorem meridian_axis_apply (u : Circle) :
    (meridian (D := {0} ×ˢ univ) (e := OpenPartialHomeomorph.refl (ℂ × ℝ)) (fun _ _ => Iff.rfl) 0
      one_pos (fun _ _ => mem_univ _) u : ℂ × ℝ) = ((u : ℂ), 0) := by
  simp [meridian]

/-- The axis of `ℂ × ℝ` in the identity chart. -/
theorem isFlatChart_axis :
    IsFlatChart (({0} : Set ℂ) ×ˢ (univ : Set ℝ)) (OpenPartialHomeomorph.refl (ℂ × ℝ)) :=
  fun _ _ => Iff.rfl

/-- The meridian of the axis of `ℂ × ℝ` is not contractible in the complement of the axis. -/
theorem not_homotopic_refl {r : ℝ} (hr : 0 < r) (t : ℝ) {y : ↥((({0} : Set ℂ) ×ˢ (univ : Set ℝ))ᶜ)}
    {m : Path y y} (hm : ∀ s, m s = meridian isFlatChart_axis t hr (fun _ _ => mem_univ _)
      (Circle.exp (2 * Real.pi * s))) : ¬ m.Homotopic (Path.refl y) := by
  intro h
  let q : C(↥((({0} : Set ℂ) ×ˢ (univ : Set ℝ))ᶜ), {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨x.1.1, fun h => x.2 ⟨h, mem_univ _⟩⟩, by fun_prop⟩
  have h0 : exp (Real.log r) = r := by rw [← ofReal_exp, Real.exp_log hr]
  -- the two loops have the lifts `log r + 2πis` and `log r` along the exponential map
  have hl : ∀ s : unitInterval, (⟨exp (Real.log r + 2 * Real.pi * (s : ℝ) * I), exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) = q (m s) := fun s => Subtype.ext (by
    change exp _ = (m s).1.1
    rw [exp_add, h0, hm]
    simp [meridian, Circle.coe_exp])
  have hy : q y = ⟨exp (Real.log r), exp_ne_zero _⟩ := by simpa using (hl 0).symm
  have h1 := isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel (h.map q) (Real.log r)
    (by simpa using hy) (by simpa using hy)
  rw [← (isCoveringMap_exp.eq_liftPath_iff' (γ := (m.map q.continuous).1) _
      (Γ := ⟨fun s => Real.log r + 2 * Real.pi * (s : ℝ) * I, by fun_prop⟩)).2 ⟨funext hl, by simp⟩,
    ← (isCoveringMap_exp.eq_liftPath_iff' _ (Γ := .const _ (Real.log r : ℂ))).2 ?_] at h1
  · simp at h1
  · exact ⟨funext fun s => hy.symm, rfl⟩

/-- In a chart onto `ℂ × ℝ`, every meridian represents a meridian in the sense of branched
coverings. -/
theorem isMeridianAt {e : OpenPartialHomeomorph X (ℂ × ℝ)} (he : IsFlatChart D e)
    (ht : e.target = univ) (p : ℝ) {r : ℝ} (hr : 0 < r) {y : ↥Dᶜ} {m : Path y y}
    (hm : ∀ s, m s = meridian he p hr (fun _ _ => ht ▸ mem_univ _) (Circle.exp (2 * Real.pi * s))) :
    IsMeridianAt D (FundamentalGroup.fromPath (.mk m)) := by
  have hr0 : (r : ℂ) ≠ 0 := by simpa using hr.ne'
  let a : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero hr0)).prodCongr
    (Homeomorph.subRight p)
  refine ⟨e.transHomeomorph a, _, _, Path.refl _, ?_, fun z hz => ?_, fun s => ?_,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  · simp [ht]
  · rw [← he hz]
    simp [a, hr0]
  · simp [a, hm, meridian, Circle.coe_exp]

end Published2.FlatPairMeridianSanity
