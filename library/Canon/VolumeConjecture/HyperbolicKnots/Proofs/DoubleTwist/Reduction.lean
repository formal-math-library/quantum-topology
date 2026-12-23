import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.TorusCases
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.KnownCases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MinimalDiagram

/-!
# Kashaev's volume conjecture for double twist knots: the cases that remain

The double twist knots `J(k, l)` with a band of at most one half twist are trivial or torus knots,
those with a band of two half twists are twist knots or their mirror images, and those with at most
seven crossings are known.  So Kashaev's conjecture for all double twist knots follows from that for
the twist knots with at least eight crossings and that for two longer bands.

## Main results

* `KashaevVolumeConjecture.kashaevConjectureFor_of_isDoubleTwist_of_cases`
-/

open Knot
open VolumeConjecture.Expansion
open Published3.Links.DoubleTwist

namespace KashaevVolumeConjecture

variable {K : SphereKnot} {k l : ℤ}

/-- The abbreviation of the library for knots of the 3-sphere is the same. -/
theorem sphereKnot_eq : SphereKnot = ConjectureProofs.VolumeConjecture.SphereKnot := rfl

/-- The double twist knots with at most seven half twists are known cases. -/
theorem kashaevConjectureFor_of_isDoubleTwist_of_le_seven (h : IsDoubleTwist k l K)
    (h7 : k.natAbs + l.natAbs ≤ 7) (hK : K.IsHyperbolic) : ColoredJones.KashaevConjectureFor K := by
  obtain ⟨o, L, hL, hD⟩ := h
  refine (kashaevConjectureFor_iff_tendsto K).2
    (conclusion_of_crossingNumber_le_seven hL.symm ((crossingNumber_le hD).trans ?_) hK).2
  rw [Checks.DoubleTwist.doubleTwistDiagram_eq]
  refine ((Checks.DoubleTwist.numCrossings_vTwist _).trans (congrArg (· + _)
    (Checks.DoubleTwist.numCrossings_hTwist _))).trans_le ?_
  change 0 + l.natAbs + k.natAbs ≤ 7
  omega

section Cases

variable (hT : ∀ (p : ℤ) (K : SphereKnot), 4 ≤ p ∨ p ≤ -3 → IsTwistKnot p K → K.IsHyperbolic →
  ColoredJones.KashaevConjectureFor K)
include hT

/-- The twist knots, given those with at least eight crossings. -/
theorem kashaevConjectureFor_of_isTwistKnot_of_cases {p : ℤ} (h : IsTwistKnot p K)
    (hK : K.IsHyperbolic) : ColoredJones.KashaevConjectureFor K := by
  by_cases hp : 4 ≤ p ∨ p ≤ -3
  · exact hT p K hp h hK
  have h' : IsDoubleTwist 2 (2 * p) K := h
  by_cases h3 : p = 3
  · subst h3
    exact kashaevConjectureFor_of_isDoubleTwist_of_le_seven (k := -2) (l := 5)
      (isDoubleTwist_of_modEq (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide) h') (by norm_num) hK
  · exact kashaevConjectureFor_of_isDoubleTwist_of_le_seven h' (by omega) hK

/-- The double twist knots with a band of two right-handed half twists, given the twist knots with
at least eight crossings. -/
theorem kashaevConjectureFor_of_isDoubleTwist_two_of_cases (h : IsDoubleTwist 2 l K)
    (hK : K.IsHyperbolic) : ColoredJones.KashaevConjectureFor K := by
  obtain ⟨p, rfl | rfl⟩ := Int.even_or_odd' l
  · exact kashaevConjectureFor_of_isTwistKnot_of_cases hT h hK
  · rw [show 2 * p + 1 = 2 * (p + 1) - 1 by ring, isDoubleTwist_two_iff] at h
    refine kashaevConjectureFor_sphereMirror_iff.1 (kashaevConjectureFor_of_isTwistKnot_of_cases hT
      (p := -p) (isDoubleTwist_sphereMirror_iff.2 ?_) (isHyperbolic_sphereMirror hK))
    rwa [show -(2 * -p) = 2 * (p + 1) - 2 by ring]

/-- The double twist knots with a band of at most two half twists, given the twist knots with at
least eight crossings. -/
theorem kashaevConjectureFor_of_isDoubleTwist_of_natAbs_le_two (h : IsDoubleTwist k l K)
    (hk : k.natAbs ≤ 2) (hK : K.IsHyperbolic) : ColoredJones.KashaevConjectureFor K := by
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 := by omega
  · by_cases hl : l = 0
    · subst hl
      exact kashaevConjectureFor_of_isDoubleTwist_of_le_seven h (by norm_num) hK
    · exact kashaevConjectureFor_of_isDoubleTwist_of_le_seven (k := 0) (l := 1)
        (isDoubleTwist_of_modEq 1 (by simp) hl one_ne_zero (by simp) (by simp [Int.modEq_one]) h)
        (by norm_num) hK
  · exact absurd hK (not_isHyperbolic_of_isDoubleTwist_one (.inl rfl)
      ((Checks.DoubleTwist.isDoubleTwist_comm _ _ _).1 h))
  · exact absurd hK (not_isHyperbolic_of_isDoubleTwist_one (.inr rfl)
      ((Checks.DoubleTwist.isDoubleTwist_comm _ _ _).1 h))
  · exact kashaevConjectureFor_of_isDoubleTwist_two_of_cases hT h hK
  · refine kashaevConjectureFor_sphereMirror_iff.1
      (kashaevConjectureFor_of_isDoubleTwist_two_of_cases hT (l := -l)
        (isDoubleTwist_sphereMirror_iff.2 ?_) (isHyperbolic_sphereMirror hK))
    rwa [neg_neg]

/-- **Double twist knots.**  Kashaev's conjecture for all hyperbolic double twist knots follows from
that for the twist knots with at least eight crossings and that for the double twist knots whose two
bands have at least three half twists each, and at least eight together. -/
theorem kashaevConjectureFor_of_isDoubleTwist_of_cases
    (hD : ∀ (k l : ℤ) (K : SphereKnot), 3 ≤ k.natAbs → 3 ≤ l.natAbs → 8 ≤ k.natAbs + l.natAbs →
      IsDoubleTwist k l K → K.IsHyperbolic → ColoredJones.KashaevConjectureFor K)
    (h : IsDoubleTwist k l K) (hK : K.IsHyperbolic) : ColoredJones.KashaevConjectureFor K := by
  rcases le_or_gt k.natAbs 2 with hk | hk
  · exact kashaevConjectureFor_of_isDoubleTwist_of_natAbs_le_two hT h hk hK
  rcases le_or_gt l.natAbs 2 with hl | hl
  · exact kashaevConjectureFor_of_isDoubleTwist_of_natAbs_le_two hT
      ((Checks.DoubleTwist.isDoubleTwist_comm _ _ _).1 h) hl hK
  rcases le_or_gt (k.natAbs + l.natAbs) 7 with h7 | h7
  · exact kashaevConjectureFor_of_isDoubleTwist_of_le_seven h h7 hK
  · exact hD k l K hk hl h7 h hK

end Cases

end KashaevVolumeConjecture
