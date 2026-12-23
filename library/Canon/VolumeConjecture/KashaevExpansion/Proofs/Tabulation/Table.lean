import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.AtLeastThree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.Coverage
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Data.CoverageSeven
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Exclusions
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.HyperbolicPrime
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.NormalForm
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Search
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.TargetClosures

/-!
# Prime knots with at most seven crossings are knots of the table

A knot here is given by a knot `K₀` of space, for its crossing number, and the knot `K` of the
sphere that it gives; the conclusion is that `K` is, up to its direction, the closure of one of
the braids of the table, the mirror images included.

* `VolumeConjecture.Expansion.exists_isClosureKnot_six`: prime, crossing number six: `6_1`, `6_2`
  or `6_3`.
* `VolumeConjecture.Expansion.exists_isClosureKnot_seven`: hyperbolic, crossing number seven:
  `7_2`, …, `7_7`.
* `VolumeConjecture.Expansion.exists_isClosureKnot_atMostSeven`: hyperbolic, crossing number at
  most seven: `4_1`, `5_2` or one of these.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion

open Knot SignedWord

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A prime knot is carried by a checked table to one of its targets. -/
theorem exists_target {n : ℕ} {targets : List SignedWord}
    {table : List ((List ℕ × List Bool) × List (List Bool × List Move))}
    (hall : ∀ s ∈ shadows n, s ∈ table.map Prod.fst)
    (hrows : ∀ row ∈ table, KernelChecker.rowTest n targets row = true)
    (h₀ : K₀.toSphere.IsotopicB K) (hn : crossingNumber K₀ = n) (hK : K.IsPrime) :
    ∃ V ∈ targets, V.IsCodeOf K := by
  have hn0 : 0 < n := by have := three_le_crossingNumber h₀ hK; omega
  obtain ⟨p, t, o, hp, hl, ht, ho, hcode⟩ := exists_ofShadow_isCodeOf h₀ hn
  exact exists_target_of_table hall hrows h₀ (fun V hV => hV.crossingNumber_le h₀) hn hn0 hK hp
    hl ht ho (hp.isPairing.pairing_ofShadow ht ho) (hp.isPairing.senses_ofShadow ht ho) hcode

/-- The targets of the torus knots `3_1`, `5_1`, `7_1` are words of closed two-braids. -/
theorem mem_excludedWords :
    ∀ V ∈ excludedTargetsThree ++ excludedTargetsFive ++ excludedTargetsSeven,
      V ∈ excludedWords := by
  decide +kernel

/-- A hyperbolic knot has no word among the targets of the torus knots. -/
theorem not_mem_excludedTargets {V : SignedWord} (hV : V.IsCodeOf K) (hK : K.IsHyperbolic) :
    V ∉ excludedTargetsThree ++ excludedTargetsFive ++ excludedTargetsSeven :=
  fun h => hV.not_isHyperbolic_of_mem_excludedWords (mem_excludedWords V h) hK

/-- **A prime knot with crossing number six is `6_1`, `6_2`, `6_3` or a mirror image.** -/
theorem exists_isClosureKnot_six (h₀ : K₀.toSphere.IsotopicB K) (h6 : crossingNumber K₀ = 6)
    (hK : K.IsPrime) : ∃ x ∈ tableBraidsSix, IsClosureKnot x K := by
  obtain ⟨V, hV, hVK⟩ := exists_target shadows_six_subset rowsSix_settle h₀ h6 hK
  exact exists_isClosureKnot tableTargetsSix_isClosureTarget hV hVK

/-- **A hyperbolic knot with crossing number seven is `7_2`, …, `7_7` or a mirror image.** -/
theorem exists_isClosureKnot_seven (h₀ : K₀.toSphere.IsotopicB K) (h7 : crossingNumber K₀ = 7)
    (hK : K.IsHyperbolic) : ∃ x ∈ tableBraidsSeven, IsClosureKnot x K := by
  obtain ⟨V, hV, hVK⟩ :=
    exists_target shadows_seven_subset rowsSeven_settle h₀ h7 (isPrime_of_isHyperbolic hK)
  rcases List.mem_append.1 hV with hV | hV
  · exact exists_isClosureKnot tableTargetsSeven_isClosureTarget hV hVK
  · exact absurd (List.mem_append_right _ hV) (not_mem_excludedTargets hVK hK)

/-- **A hyperbolic knot with crossing number at most seven is `4_1`, `5_2`, `6_1`, …, `7_7` other
than `7_1`, or a mirror image.** -/
theorem exists_isClosureKnot_atMostSeven (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic) :
    ∃ x ∈ tableBraidsFour ++ tableBraidsFive ++ tableBraidsSix ++ tableBraidsSeven,
      IsClosureKnot x K := by
  have hp := isPrime_of_isHyperbolic hK
  have h3 := three_le_crossingNumber h₀ hp
  obtain ⟨n, hn⟩ : ∃ n, crossingNumber K₀ = n := ⟨_, rfl⟩
  obtain rfl | rfl | rfl | rfl | rfl : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  · obtain ⟨V, hV, hVK⟩ := exists_target shadows_three_subset rowsThree_settle h₀ hn hp
    exact absurd (List.mem_append_left _ (List.mem_append_left _ hV))
      (not_mem_excludedTargets hVK hK)
  · obtain ⟨V, hV, hVK⟩ := exists_target shadows_four_subset rowsFour_settle h₀ hn hp
    obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot tableTargetsFour_isClosureTarget hV hVK
    exact ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)), hxK⟩
  · obtain ⟨V, hV, hVK⟩ := exists_target shadows_five_subset rowsFive_settle h₀ hn hp
    rcases List.mem_append.1 hV with hV | hV
    · obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot tableTargetsFive_isClosureTarget hV hVK
      exact ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)), hxK⟩
    · exact absurd (List.mem_append_left _ (List.mem_append_right _ hV))
        (not_mem_excludedTargets hVK hK)
  · obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot_six h₀ hn hp
    exact ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), hxK⟩
  · obtain ⟨x, hx, hxK⟩ := exists_isClosureKnot_seven h₀ hn hK
    exact ⟨x, List.mem_append_right _ hx, hxK⟩

end VolumeConjecture.Expansion
