/-
Tests for oriented ball charts and the skein triples seen in them.
-/
import Canon.Lemmas.ComplementaryLemmas.SkeinFlap
import Canon.Skein.SkeinModule

/-!
# Tests for oriented ball charts

The cube `[-1, 1]³` is an oriented ball of `ℝ³`.  In it three framed links are a crossing and its
two smoothings.  The skein relation asks more of such links than the three pictures: a flap pushed
out of the side of a band can have the shape of a strand.
-/

namespace ComplementaryLemmas.OrientedBallsSanity

open Canon.Skein Canon.Skein.Kauffman Canon.Skein.HonestPort Set
open scoped Manifold

/-- The cube is an oriented ball of `ℝ³`, and in it the links `LxFull`, `La` and `Lb` are a crossing
and its two smoothings. -/
theorem isKauffmanSkeinRelated_cube :
    IsOrientedBallChart 𝓘(ℝ, R3) stdOrientation β ∧
      IsKauffmanSkeinRelated stdOrientation β LxFull La Lb :=
  ⟨isOrientedBallChart_β, ⟨isOrientedBallChart_β, isEmbedding_β, disjoint_empty _,
    La_off_ball.trans LxFull_off_ball.symm, Lb_off_ball.trans LxFull_off_ball.symm,
    (preimage_ribbon_of_fibreClause isEmbedding_β.injective LxFull_fibreClause).trans
      crossingRibbon_eq.symm,
    La_preimage_ribbon, Lb_preimage_ribbon⟩, LxFull_fibreClause, La_fibreClause, Lb_fibreClause⟩

/-- **A flap is no strand.**  Three framed links of `ℝ³` may agree outside the cube, and look inside
it like the crossing and its two smoothings, without being a skein triple: what looks like a strand
of the first link is a flap at the side of an annulus, and no fibre of the annulus lies in the cube.
-/
theorem exists_isResolutionIn_not_isKauffmanSkeinRelated :
    ∃ L L₀ Linf : FramedLink R3 ∅, IsResolutionIn β L L₀ Linf ∧
      ¬ IsKauffmanSkeinRelated stdOrientation β L L₀ Linf := by
  obtain ⟨ha, hb⟩ := SkeinFlap.ribbon_diff_cube_eq
  rw [← range_β] at ha hb
  refine ⟨_, _, _, ⟨isEmbedding_β, disjoint_bot_right, ha.symm, hb.symm,
    SkeinFlap.preimage_ribbon⟩, ?_⟩
  rintro ⟨-, hfib⟩
  exact SkeinFlap.not_isFibredTriple _ _ hfib

end ComplementaryLemmas.OrientedBallsSanity
