import Canon.Lemmas.Links3.Topology.TurnMotion
import Canon.Published3.Topology.Motion

/-!
# Tests for the motions of a manifold

* The composite of two motions has done the first at the time `1 / 2` and both at the end.
* The reverse of a motion takes every point back along its way, and reversing is an involution that
  exchanges the factors of a composite.
* The motions that bring every point of a subset back are closed under both operations.
* The half turn of the unit disc of the plane is a motion that is not at rest.
-/

namespace Published3.Motion

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The constant motion is the one during which no point moves. -/
theorem eq_rest_iff (φ : Motion I M) : φ = rest I M ↔ ∀ t x, φ.stage t x = x := by
  refine ⟨fun h t x => by rw [h]; rfl, fun h => ?_⟩
  ext t x
  exact h t x

/-- At the time `1 / 2` a composite has carried out the first of its two motions. -/
theorem trans_stage_half (φ ψ : Motion I M) : (φ.trans ψ).stage (1 / 2) = φ.stage 1 := by
  ext x
  change ψ.stage (2 * (1 / 2) - 1) (φ.stage (2 * (1 / 2)) x) = φ.stage 1 x
  rw [ψ.stage_of_le_zero _ (by norm_num), φ.stage_of_one_le _ (by norm_num)]
  rfl

/-- At the end a composite has carried out both of its motions. -/
theorem trans_stage_one (φ ψ : Motion I M) :
    (φ.trans ψ).stage 1 = (φ.stage 1).trans (ψ.stage 1) := by
  change (φ.stage (2 * 1)).trans (ψ.stage (2 * 1 - 1)) = _
  rw [φ.stage_of_one_le _ (by norm_num), ψ.stage_of_one_le (2 * 1 - 1) (by norm_num)]

/-- The reverse of a motion takes every point back along its way. -/
theorem reverse_stage_apply (φ : Motion I M) (t : ℝ) (x : M) :
    φ.reverse.stage t (φ.stage 1 x) = φ.stage (1 - t) x := by
  change φ.stage (1 - t) ((φ.stage 1).symm (φ.stage 1 x)) = _
  rw [Diffeomorph.symm_apply_apply]

/-- A motion followed by its reverse ends at the identity. -/
theorem trans_reverse_stage_one (φ : Motion I M) :
    (φ.trans φ.reverse).stage 1 = Diffeomorph.refl I M ∞ := by
  ext x
  rw [trans_stage_one]
  change φ.reverse.stage 1 (φ.stage 1 x) = x
  rw [reverse_stage_apply, φ.stage_of_le_zero _ (by norm_num)]
  rfl

/-- The motions of a subset `N`, that is, the motions at the end of which every point of `N` is back
at its place, can be carried out one after the other and run backwards. -/
theorem trans_and_reverse_fix {N : Set M} {φ ψ : Motion I M} (hφ : ∀ x ∈ N, φ.stage 1 x = x)
    (hψ : ∀ x ∈ N, ψ.stage 1 x = x) :
    (∀ x ∈ N, (φ.trans ψ).stage 1 x = x) ∧ ∀ x ∈ N, φ.reverse.stage 1 x = x := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [trans_stage_one, Diffeomorph.coe_trans, Function.comp_apply, hφ x hx, hψ x hx]
  · have h := reverse_stage_apply φ 1 x
    rwa [hφ x hx, sub_self, φ.stage_of_le_zero _ le_rfl] at h

/-- The reverse of the reverse of a motion is the motion. -/
theorem reverse_reverse (φ : Motion I M) : φ.reverse.reverse = φ := by
  ext t x
  have h : φ.reverse.stage 1 (φ.stage 1 x) = x := by
    rw [reverse_stage_apply, φ.stage_of_le_zero _ (by norm_num)]
    rfl
  have h1 := reverse_stage_apply φ.reverse t (φ.stage 1 x)
  rw [h, reverse_stage_apply, sub_sub_cancel] at h1
  exact h1

/-- The reverse of a composite is the composite of the reverses in the other order. -/
theorem reverse_trans (φ ψ : Motion I M) :
    (φ.trans ψ).reverse = ψ.reverse.trans φ.reverse := by
  ext t x
  obtain ⟨y, rfl⟩ := ((φ.trans ψ).stage 1).surjective x
  refine (reverse_stage_apply (φ.trans ψ) t y).trans ?_
  rw [trans_stage_one]
  change ψ.stage (2 * (1 - t) - 1) (φ.stage (2 * (1 - t)) y) =
    φ.reverse.stage (2 * t - 1) (ψ.reverse.stage (2 * t) (ψ.stage 1 (φ.stage 1 y)))
  rw [reverse_stage_apply]
  rcases le_total (2 * t) 1 with h | h
  · rw [φ.stage_of_one_le _ (by linarith), φ.reverse.stage_of_le_zero _ (by linarith),
      show 2 * (1 - t) - 1 = 1 - 2 * t by ring]
    rfl
  · rw [ψ.stage_of_le_zero _ (by linarith), ψ.stage_of_le_zero _ (by linarith)]
    change φ.stage (2 * (1 - t)) y = φ.reverse.stage (2 * t - 1) (φ.stage 1 y)
    rw [reverse_stage_apply, show 1 - (2 * t - 1) = 2 * (1 - t) by ring]

end General

section Plane

/-- The motion that turns the disc of radius `1` about the point `c` of the plane by half a turn. -/
noncomputable abbrev halfTurn (c : ℂ) : Motion 𝓘(ℝ, ℂ) ℂ where
  stage := halfTurnStage c
  isCompactlySupportedIsotopy := isCompactlySupportedIsotopy_halfTurnStage c
  stage_of_le_zero := halfTurnStage_of_le_zero c
  stage_of_one_le := halfTurnStage_of_one_le c

/-- No point of the plane moves during the constant motion. -/
theorem rest_stage_plane (t : ℝ) (z : ℂ) : (rest 𝓘(ℝ, ℂ) ℂ).stage t z = z :=
  rfl

/-- A half turn about the origin followed by rest has taken `1` to `-1` at the time `1 / 2`. -/
theorem halfTurn_trans_rest :
    ((halfTurn 0).trans (rest 𝓘(ℝ, ℂ) ℂ)).stage (1 / 2) 1 = -1 := by
  rw [trans_stage_half]
  exact (halfTurnStage_one_apply 0 1 (by simp)).trans (by norm_num)

/-- A half turn about the origin followed by a half turn about the point `2` takes `-1` to `3`. -/
theorem halfTurn_trans_halfTurn : ((halfTurn 0).trans (halfTurn 2)).stage 1 (-1) = 3 := by
  rw [trans_stage_one]
  change halfTurnStage 2 1 (halfTurnStage 0 1 (-1)) = 3
  rw [halfTurnStage_one_apply 0 (-1) (by simp), halfTurnStage_one_apply 2 _ (by norm_num)]
  norm_num

/-- The reverse of this motion takes `3` back to `-1`, and on the way it brings it to `1` at the
time `1 / 2`, where the motion had brought `-1` at that time. -/
theorem reverse_halfTurn_trans_halfTurn :
    ((halfTurn 0).trans (halfTurn 2)).reverse.stage (1 / 2) 3 = 1 := by
  have h := reverse_stage_apply ((halfTurn 0).trans (halfTurn 2)) (1 / 2) (-1)
  rw [halfTurn_trans_halfTurn, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, trans_stage_half] at h
  exact h.trans ((halfTurnStage_one_apply 0 (-1) (by simp)).trans (by norm_num))

end Plane

end Published3.Motion
