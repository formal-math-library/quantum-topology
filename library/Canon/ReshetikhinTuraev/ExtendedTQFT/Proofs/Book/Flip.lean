/-
Surgery on the closure of a pure word and of the reversed word.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Braid.StrandReverse
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Knot.LinearIsotopy

/-!
# The closure of the reversed word

The half turn about a horizontal axis carries the closed braid of a pure word to that of the
reversed word, run through backwards.  Surgery does not see the orientations of the components, so
both present the same 3-manifolds.

## Main results

* `PlanarBook.isClosedBraidFrom_reverse`: the closed braid turned over and reversed.
* `PlanarBook.exists_isSurgery_reverse`: surgery on the closure of the reversed word.
-/

open Braid Braid.ClosedBraid
open scoped Manifold

namespace FurtherProofs.PlanarBook

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The strand of the reversed word of a pure word, in the half-plane at the angle `t`. -/
theorem strandPos_reverse (hw : strandPerm w = 1) (k : Fin n) (t : ℝ) :
    strandPos w.reverse k t = ((strandPos w k (-t)).1, -(strandPos w k (-t)).2) := by
  have hw' : strandPerm w.reverse = 1 := by rw [strandPerm_reverse, hw, inv_one]
  have key : strand w.reverse k (w.length * Int.fract (t / (2 * Real.pi))) =
      (starRingEnd ℂ) (strand w k (w.length * Int.fract (-t / (2 * Real.pi)))) := by
    rw [conj_strand, hw, Equiv.Perm.one_apply, neg_div]
    by_cases h : Int.fract (t / (2 * Real.pi)) = 0
    · rw [h, Int.fract_neg_eq_zero.2 h, mul_zero, sub_zero, strand_zero, ← List.length_reverse,
        strand_length, hw', Equiv.Perm.one_apply]
    · rw [Int.fract_neg h, mul_one_sub, sub_sub_cancel]
  rw [strandPos, strandPos, hw, hw', one_zpow, one_zpow, Equiv.Perm.one_apply,
    List.length_reverse, key]
  simp [pagePos]

/-- **The closed braid of the reversed word** of a pure word is the closed braid of the word, turned
over and reversed. -/
theorem isClosedBraidFrom_reverse (hw : strandPerm w = 1) (h : IsClosedBraidFrom w f L) :
    IsClosedBraidFrom w.reverse f (L.mapEquiv (Knot.rotX Real.pi)).reverse := by
  have hw' : strandPerm w.reverse = 1 := by rw [strandPerm_reverse, hw, inv_one]
  obtain ⟨hf, hL⟩ := h
  refine ⟨by rwa [hw', ← hw], fun c t => ?_⟩
  have hp : Function.minimalPeriod (1 : Equiv.Perm (Fin n)) (f c) = 1 :=
    Function.minimalPeriod_id
  change Knot.rotX Real.pi (L c (-t)) = _
  rw [hL, hw, hw', hp, Nat.cast_one, one_mul, one_mul, strandPos_reverse hw]
  ext i
  fin_cases i <;> simp [cyl, Knot.rotX_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **Surgery on the closure of a pure word** is surgery on the closure of the reversed word, with
the same framings. -/
theorem exists_isSurgery_reverse (hw : strandPerm w = 1) (h : IsClosedBraidFrom w f L)
    {φ : Fin m → ℤ} (hM : Kirby.IsSurgery ⟨L.toSphere, φ⟩ M o) :
    ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom w.reverse f L' ∧ Kirby.IsSurgery ⟨L'.toSphere, φ⟩ M o := by
  refine ⟨_, isClosedBraidFrom_reverse hw h, hM.of_isotopicB ⟨Equiv.refl _, fun _ => true, ?_,
    fun _ => rfl⟩⟩
  exact ((L.isotopic_mapEquiv_rotX Real.pi).map Knot.stereoInv Knot.contMDiff_stereoInv
    Knot.stereoInv_injective Knot.mfderiv_stereoInv_injective).reverse

end FurtherProofs.PlanarBook
