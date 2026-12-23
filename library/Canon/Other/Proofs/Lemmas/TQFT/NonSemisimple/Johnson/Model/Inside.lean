import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Surface

/-!
# The inside of the model surface is connected

The open rounded handlebody is the image of the standard one under unsqueezing.

## Main results

* `Canon.JohnsonModel.isPreconnected_level_neg`
-/

noncomputable section

open Set
open scoped Topology

namespace Canon.JohnsonModel

open HandlebodyProfile SphereThree

/-- The points where the level is negative are connected. -/
theorem isPreconnected_level_neg (g : ℕ) : IsPreconnected {q : SphereThree | level g q < 0} := by
  have hH : IsPreconnected ((standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isPreconnected_iff_preconnectedSpace.2
      (inferInstanceAs (PreconnectedSpace (standardHandlebodyUnion [g])))
  have hu : ContinuousOn (unsqueeze g) (standardHandlebodyUnion [g] : Set _) := fun p hp =>
    (contDiffAt_unsqueeze hp).continuousAt.continuousWithinAt
  convert (hH.image _ hu).image (fun p => toSphereThree (turn p))
    ((continuous_toSphereThree.comp turn.continuous).continuousOn) using 1
  ext q
  constructor
  · intro (hq : level g q < 0)
    have hne : q ≠ northPole := fun h => by
      rw [h, level_northPole] at hq
      linarith
    obtain ⟨p, rfl⟩ : q ∈ range toSphereThree := by rw [range_toSphereThree]; exact hne
    have hp : 0 < rounded g (turn.symm p) := by
      have := (level_toSphereThree_neg_iff g).1 hq
      simpa [spaceLevel] using this
    exact ⟨turn.symm p, ⟨_, squeeze_mem hp, unsqueeze_squeeze hp⟩, by simp⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine (level_toSphereThree_neg_iff g).2 ?_
    simpa [spaceLevel] using rounded_unsqueeze_pos hp

end Canon.JohnsonModel

end
