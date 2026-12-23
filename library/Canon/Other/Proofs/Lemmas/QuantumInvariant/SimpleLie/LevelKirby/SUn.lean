import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeA.Normalised
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveColour
import Canon.Other.Proofs.QuantumInvariant.WRT.SUn

/-!
# Existence of the `SU(n)` invariant in Witten's normalisation

For `n ≥ 2` the root, the colour and the scale of the level `k` of `SU(n)` are those of the alcove
of the normalised datum of type `A (n - 1)`. So the colour is a Kirby colour, any presentation
computes the invariant, and every connected manifold has exactly one.

## Main results

* `Canon.ClosedOrientedManifold.isWittenSUInvariant_iff_lie`
* `Canon.ClosedOrientedManifold.existsUnique_isWittenSUInvariant`
-/

noncomputable section

namespace Canon

namespace CartanDatum

variable (m k : ℕ) [NeZero m]

/-- The shifted level of `SU(m + 1)` is `k + m + 1`. -/
theorem shiftedLevel_typeA : (typeA m).shiftedLevel k = k + (m + 1) := by
  rw [shiftedLevel, TypeA.lacingNumber_eq, TypeA.dualCoxeterNumber_eq, one_mul]

/-- The root of the level of `SU(m + 1)` is that of the shifted level. -/
theorem shiftedLevelRoot_typeA : (typeA m).shiftedLevelRoot k = suLevelRoot (m + 1) k := by
  refine Units.ext ?_
  show Complex.exp _ = ((typeA m).levelRoot (k + (m + 1)) : ℂ)
  rw [shiftedLevel_typeA, levelRoot, Units.val_mk0, TypeA.weightDenominator_eq_connectionIndex]

/-- The weights of level at most `k` are those of the alcove. -/
theorem alcoveWeights_typeA : (typeA m).alcoveWeights k = levelWeights (m + 1) k := by
  ext w
  rw [TypeA.isNormalisedSimple.mem_alcoveWeights_iff, shiftedLevel_typeA,
    TypeA.mem_fundamentalAlcove_iff_sum_le]
  refine ⟨fun h => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
    (Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (w j))
      (Finset.mem_univ i)).trans h)), h⟩, fun h => (Finset.mem_filter.1 h).2⟩

/-- The colour of the level of `SU(m + 1)` is that of the alcove. -/
theorem alcoveColour_typeA : (typeA m).alcoveColour k = levelColour (m + 1) k := by
  rw [alcoveColour, alcoveWeights_typeA, shiftedLevelRoot_typeA]
  rfl

/-- The scale of the level of `SU(m + 1)` is that of the alcove. -/
theorem alcoveScale_typeA : (typeA m).alcoveScale k = levelScale (m + 1) k := by
  rw [alcoveScale, alcoveWeights_typeA, shiftedLevelRoot_typeA]
  rfl

end CartanDatum

namespace ClosedOrientedManifold

open CartanDatum

variable {M : ClosedOrientedManifold 3} {k : ℕ}

/-- The `SU(m + 1)` invariant is that of the normalised datum of type `A m`. -/
theorem isWittenSUInvariant_iff_lie (m : ℕ) [NeZero m] (z : ℂ) :
    M.IsWittenSUInvariant (m + 1) k z ↔ M.IsWittenLieInvariant (typeA m) k z := by
  simp only [IsWittenLieInvariant, IsWittenSUInvariant, TypeA.isNormalisedSimple, true_and,
    shiftedLevelRoot_typeA, alcoveColour_typeA, SpatialFramedLink.wittenLieFactor,
    SpatialFramedLink.wittenSUFactor, alcoveScale_typeA]
  rfl

/-- One presentation computes the `SU(n)` invariant of the level. -/
theorem IsPresentedBy.isWittenSUInvariant {n : ℕ} (hn : 2 ≤ n) {L : SpatialFramedLink}
    (hL : M.IsPresentedBy L) {y : ℂ}
    (hy : L.IsKirbyColourValue (typeA (n - 1)) (suLevelRoot n k) (levelColour n k) y) :
    M.IsWittenSUInvariant n k (L.wittenSUFactor n k * y) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  refine (isWittenSUInvariant_iff_lie m _).2 ?_
  have h := hL.isWittenLieInvariant (D := typeA m) (k := k) (y := y) TypeA.isNormalisedSimple
    (by rw [shiftedLevelRoot_typeA, alcoveColour_typeA]; exact hy)
  rwa [SpatialFramedLink.wittenLieFactor, alcoveScale_typeA] at h

/-- **A connected manifold has exactly one `SU(n)` invariant at every level**, for `n ≥ 2`. -/
theorem existsUnique_isWittenSUInvariant (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃! z, M.IsWittenSUInvariant n k z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  simpa only [isWittenSUInvariant_iff_lie] using
    existsUnique_isWittenLieInvariant TypeA.isNormalisedSimple M k

end ClosedOrientedManifold

end Canon

end
