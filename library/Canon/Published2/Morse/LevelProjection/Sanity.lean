import Canon.Published2.Dynamics.GradientLike
import Canon.Published2.Morse.LevelProjection
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for the projection along trajectories

If a function is strictly monotone along the trajectory of a point, the crossing time with one of
its levels is unique; so it is for strict Lyapunov functions. The radial flow `exp t • v` projects
the non-zero vectors to the unit sphere by normalising them. Two surfaces that the trajectories
cross once are identified by the projections.
-/

namespace Published2.LevelProjectionSanity

open Published2.Morse Published2.Dynamics Set

variable {M : Type*} {φ : ℝ → M → M} {S S' : Set M} {x : M}

/-- If the trajectory crosses the surface only at the time `t`, this is the crossing time. -/
theorem crossingTime_eq {t : ℝ} (ht : φ t x ∈ S) (h : ∀ s, φ s x ∈ S → s = t) :
    crossingTime φ S x = t := by
  rw [crossingTime, dif_pos ⟨t, ht⟩]
  exact h _ (Exists.choose_spec (⟨t, ht⟩ : ∃ t, φ t x ∈ S))

/-- If the trajectory meets the surface, it is projected to a point of the surface. -/
theorem levelProjection_mem (h : ∃ t, φ t x ∈ S) : levelProjection φ S x ∈ S := by
  rw [levelProjection, crossingTime, dif_pos h]
  exact h.choose_spec

/-- The trajectory of a point along which a function is strictly monotone crosses the levels of this
function at one time at most. -/
theorem crossingTime_level {f : M → ℝ} (hf : StrictMono fun t => f (φ t x)) {t c : ℝ}
    (ht : f (φ t x) = c) : crossingTime φ {y | f y = c} x = t :=
  crossingTime_eq ht fun _ hs => hf.injective (hs.trans ht.symm)

/-- The same for the strict Lyapunov functions of gradient-like flows, which decrease. -/
theorem levelProjection_of_isStrictLyapunov {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M}
    {f : M → ℝ} (hf : IsStrictLyapunov φ f) {x : M} (hx : x ∉ restPoints φ) {t c : ℝ}
    (ht : f (φ t x) = c) : levelProjection φ {y | f y = c} x = φ t x :=
  congrArg (φ · x) (crossingTime_eq ht fun _ hs =>
    (hf.strictAnti x hx).injective (hs.trans ht.symm))

/-- A point whose trajectory misses the surface stays where it is. -/
theorem levelProjection_of_forall_notMem (h0 : φ 0 x = x) (h : ∀ t, φ t x ∉ S) :
    levelProjection φ S x = x := by
  rw [levelProjection, crossingTime, dif_neg (not_exists.2 h), h0]

/-- For the radial flow the projection to the unit sphere normalises the vectors. -/
theorem levelProjection_radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) :
    levelProjection (fun t v => Real.exp t • v) (Metric.sphere 0 1) v = ‖v‖⁻¹ • v := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h : Real.exp (-Real.log ‖v‖) = ‖v‖⁻¹ := by rw [Real.exp_neg, Real.exp_log hv']
  have h' : crossingTime (fun t v => Real.exp t • v) (Metric.sphere 0 1) v = -Real.log ‖v‖ := by
    refine crossingTime_eq ?_ fun s hs => ?_
    · simp [h, norm_smul, hv'.ne']
    · have hs' : Real.exp s * ‖v‖ = 1 := by simpa [norm_smul] using hs
      rw [← Real.log_exp s, eq_inv_of_mul_eq_one_left hs', Real.log_inv]
  simp only [levelProjection, h', h]

/-- If each trajectory of a flow crosses the surface `S` once, then going from `S` to another
surface and back is the identity. -/
theorem levelProjection_levelProjection (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (hS : ∀ x, ∃! t, φ t x ∈ S) (hx : x ∈ S) :
    levelProjection φ S (levelProjection φ S' x) = x := by
  have h : crossingTime φ S (φ (crossingTime φ S' x) x) = -crossingTime φ S' x := by
    refine crossingTime_eq ?_ fun s hs => (hS _).unique hs ?_ <;>
      rwa [← hadd, neg_add_cancel, h0]
  rw [levelProjection, levelProjection, h, ← hadd, neg_add_cancel, h0]

end Published2.LevelProjectionSanity
