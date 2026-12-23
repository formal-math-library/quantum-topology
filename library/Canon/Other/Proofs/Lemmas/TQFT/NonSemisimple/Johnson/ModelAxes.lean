import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderTwistPair
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.DiscGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelColours

/-!
# The twist axes of the model of a bounding pair

The charts round the two edges of the pair in the model graph are copies of space that meet it in
their axis, a strand of colour `V_a` or `V_{-(a+2s)}`: twist axes with the twist scalars of these.

## Main results

* `Canon.JohnsonModel.isTwistAxis_right`, `Canon.JohnsonModel.isTwistAxis_left`
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {l : Layout} {a : ℂ} {s : ℤ} {j : Fin l.genus → ℂ}
  {pts : Fin l.points → TangleEnd (UnrolledWeightModule r)}
  {circle : Fin l.genus → UnrolledWeightModule r}
  (B : Boxes (networkColouring l a s j pts circle) (CouponColour (UnrolledWeightModule r)))

/-- The chart round a leg of the pair is a twist axis of the twist scalar of its colour. -/
lemma isTwistAxis_discChart (σ : Bool) {c : ℂ} (hc : ∀ n : ℤ, c ≠ n)
    (hcol : ((networkColouring l a s j pts circle).legEnd ⟨l.pair, l.pair_lt⟩ (!σ)).1 =
      highestWeightModule r c) :
    SpaceRibbonGraph.IsTwistAxis (graph (networkColouring l a s j pts circle) B)
      (discChart l.genus l.pair σ) (qPow r ((c ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) := by
  have h : IsLegChart l l.pair σ := ⟨l.pair_lt, fun _ => rfl⟩
  obtain ⟨e, t, hcolour, hmono, hcont, ht⟩ :=
    exists_strand_discChart (networkColouring l a s j pts circle) B h
  exact ⟨isLocalDiffeomorphAt_discChart l.pair_lt σ, discChart_injective l.pair_lt σ,
    isOrientationPreserving_discChart l.pair_lt σ, discChart_mem_graph_iff _ B h, qPow_ne_zero _ _,
    e, _, t, hcolour.trans hcol, projective_highestWeightModule hc,
    twist_hom_highestWeightModule c, hmono, hcont, ht⟩

/-- The chart round the right edge of the pair is a twist axis of the scalar of `V_a`. -/
theorem isTwistAxis_right (ha : ∀ t : ℚ, a ≠ t) :
    SpaceRibbonGraph.IsTwistAxis (graph (networkColouring l a s j pts circle) B)
      (discChart l.genus l.pair false) (qPow r ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) :=
  isTwistAxis_discChart B false (ne_intCast_of_irrational ha)
    (by simp [Colouring.legEnd, networkColouring])

/-- The chart round the left edge of the pair is a twist axis of the scalar of `V_{a+2s}`. -/
theorem isTwistAxis_left (ha : ∀ t : ℚ, a ≠ t) :
    SpaceRibbonGraph.IsTwistAxis (graph (networkColouring l a s j pts circle) B)
      (discChart l.genus l.pair true) (qPow r (((a + 2 * s) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) := by
  have h := isTwistAxis_discChart (a := a) (s := s) B true (c := -(a + 2 * (s : ℂ))) (fun n h =>
    ne_intCast_of_irrational ha (-n - 2 * s) (by push_cast; linear_combination -h))
    (by simp [Colouring.legEnd, networkColouring])
  rwa [neg_sq] at h

end Canon.JohnsonModel

end
