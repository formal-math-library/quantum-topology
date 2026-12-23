import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.UpperMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.BunchSectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PathEigen
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# The sectors of the curves of the holes

The curve over the chord behind a hole has the sectors of all bundles up to that hole, the curve
across the hole on the negative side those of the bundles up to the middle of the hole, and the
curve across it on the positive side those of its first bundle. So the vectors of coloured paths
are common eigenvectors of these curves, with the values of the colours.

## Main results

* `Canon.BHMVPlanar.hasBunchSectors_chordCurve`, `Canon.BHMVPlanar.hasBunchSectors_arcCurve_neg`,
  `Canon.BHMVPlanar.hasBunchSectors_arcCurve`
* `Canon.BHMVPlanar.apply_chordCurve_petalPathVector`,
  `Canon.BHMVPlanar.apply_arcCurve_neg_petalPathVector`,
  `Canon.BHMVPlanar.apply_arcCurve_petalPathVector`
-/

noncomputable section

open Set
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (bundleEnd rowOffset)
open Canon.Skein.Encircling (loopEigen)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g k : ℕ}

/-- The bundles before a petal have two points for each of their strands. -/
theorem rowOffset_eq_sum_Iio (a : Fin g → ℕ) (i : Fin g) :
    rowOffset a i = ∑ m ∈ Finset.Iio i, 2 * a m := by
  rw [rowOffset]
  congr 1
  ext m
  simp

/-- Where the bundles of a petal end. -/
theorem bundleEnd_petal (a : Fin g → ℕ) (i : Fin g) :
    bundleEnd a (2 * i) = ∑ m ∈ Finset.Iio i, 2 * a m ∧
      bundleEnd a (2 * i + 1) = ∑ m ∈ Finset.Iio i, 2 * a m + a i ∧
      bundleEnd a (2 * i + 2) = ∑ m ∈ Finset.Iio i, 2 * a m + a i + a i := by
  have h1 : bundleEnd a (2 * i + 1) = ∑ m ∈ Finset.Iio i, 2 * a m + a i := by
    rw [StrandShift.bundleEnd_two_mul_add_one, rowOffset_eq_sum_Iio]
  refine ⟨?_, h1, ?_⟩
  · rw [bundleEnd, Finset.sum_range_succ, dif_pos (by omega)] at h1
    simp only [show 2 * (i : ℕ) / 2 = i by omega, Fin.eta] at h1
    exact Nat.add_right_cancel h1
  · rw [← h1, bundleEnd, bundleEnd, Finset.sum_range_succ, dif_pos (by omega)]
    simp only [show (2 * (i : ℕ) + 1) / 2 = i by omega, Fin.eta]

section Field

variable {K : Type*} [Field K] {A : Kˣ} {δ : K}
  {Φ : SkeinAlgebra (StandardCollar.orientation g) K A →ₐ[K]
    Module.End K (bhmvStateSpace K A [g])}
  (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
    (Φ (SkeinAlgebra.mk _ K A L)))
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (a : Fin g → ℕ)
include hΦ hδA hδ

/-- The curve over the chord behind a hole has the sectors of the bundles up to that hole. -/
theorem hasBunchSectors_chordCurve (hk : k < g) :
    HasBunchSectors δ (Φ (SkeinAlgebra.mk _ K A (StandardSurface.chordCurve g hk).flatLift)) a 0
      (bundleEnd a (2 * k + 2)) :=
  hasBunchSectors_of_vector_eq (by omega) hδA hδ
    fun _ _ hN hN' hZ hZ' hN0 hN1 hZ0 hZm _ _ _ _ _ _ _ hL hy hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_adds_chordKind hN hN' hZ hZ' hN0 hN1 hZ0 hZm hL ⟨k, hk⟩
        (adds_flatLift_chordCurve hk hΦ) hy₁ (by linarith) hu hu'
        (n := bundleEnd a (2 * k + 2)) (bundleEnd_petal a ⟨k, hk⟩).2.2
        (fun r => ⟨(hcut r).2.1 (Nat.zero_le _), fun h => (hcut r).2.2.1 (by omega),
          fun h => (hcut r).2.2.2 (by omega)⟩) hc₀ hX

/-- The curve across a hole on the negative side has the sectors of the bundles up to the middle
of that hole. -/
theorem hasBunchSectors_arcCurve_neg (hk : k < g) :
    HasBunchSectors δ (Φ (SkeinAlgebra.mk _ K A (StandardSurface.arcCurve g false hk).flatLift)) a 0
      (bundleEnd a (2 * k + 1)) :=
  hasBunchSectors_of_vector_eq (by omega) hδA hδ
    fun _ _ hN hN' hZ hZ' hN0 hN1 hZ0 hZm _ _ _ _ _ _ _ hL hy hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_adds_lowerKind hN hN' hZ hZ' hN0 hN1 hZ0 hZm hL ⟨k, hk⟩
        (adds_flatLift_arcCurve_neg hk hΦ) hy₁ (by linarith) hu hu'
        (n := bundleEnd a (2 * k + 1)) (bundleEnd_petal a ⟨k, hk⟩).2.1
        (fun r => ⟨(hcut r).2.1 (Nat.zero_le _), fun h => (hcut r).2.2.1 (by omega),
          fun h => (hcut r).2.2.2 (by omega)⟩) hc₀ hX

/-- The curve across a hole on the positive side has the sectors of the first bundle of that
hole. -/
theorem hasBunchSectors_arcCurve (hk : k < g) :
    HasBunchSectors δ (Φ (SkeinAlgebra.mk _ K A (StandardSurface.arcCurve g true hk).flatLift)) a
      (bundleEnd a (2 * k)) (a ⟨k, hk⟩) :=
  hasBunchSectors_of_vector_eq (by omega) hδA hδ
    fun _ _ hN hN' hZ hZ' hN0 hN1 hZ0 hZm _ _ _ _ _ _ _ hL hy hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_adds_meridianKind hN hN' hZ hZ' hN0 hN1 hZ0 hZm hL ⟨k, hk⟩
        (adds_flatLift_arcCurve hk hΦ) hy₁ (by linarith) hu hu' (bundleEnd_petal a ⟨k, hk⟩).1 rfl
        hcut hc₀ hX

end Field

variable {r : ℕ} {A : ℂˣ} {δ : ℂ} (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r))
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) (hk : k < g)
  (x : ColouredPath (r - 2) (r - 1) g)
include hr hA hδ

/-- The curve over the chord behind a hole sees the colour of the path behind that hole. -/
theorem apply_chordCurve_petalPathVector :
    bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (SkeinAlgebra.mk _ ℂ A (StandardSurface.chordCurve g hk).flatLift)
        (petalPathVector A hδ0 x) =
      loopEigen A (x.1.2 ⟨2 * k + 2, by omega⟩ : ℕ) • petalPathVector A hδ0 x :=
  apply_petalPathVector_colour hr hA hδ hδ0 x _ (hasBunchSectors_chordCurve
    (isTQFTOperator_bhmvRepresentation ℂ A _) (hδ.trans (by ring)) hδ0 _ hk)

/-- The curve across a hole on the negative side sees the colour of the path in the middle of that
hole. -/
theorem apply_arcCurve_neg_petalPathVector :
    bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (SkeinAlgebra.mk _ ℂ A (StandardSurface.arcCurve g false hk).flatLift)
        (petalPathVector A hδ0 x) =
      loopEigen A (x.1.2 ⟨2 * k + 1, by omega⟩ : ℕ) • petalPathVector A hδ0 x :=
  apply_petalPathVector_colour hr hA hδ hδ0 x _ (hasBunchSectors_arcCurve_neg
    (isTQFTOperator_bhmvRepresentation ℂ A _) (hδ.trans (by ring)) hδ0 _ hk)

/-- The curve across a hole on the positive side sees the colour of the petal of that hole. -/
theorem apply_arcCurve_petalPathVector :
    bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
        (SkeinAlgebra.mk _ ℂ A (StandardSurface.arcCurve g true hk).flatLift)
        (petalPathVector A hδ0 x) =
      loopEigen A (x.1.1 ⟨k, hk⟩ : ℕ) • petalPathVector A hδ0 x :=
  apply_petalPathVector_petal hr hA hδ hδ0 x ⟨k, hk⟩ (hasBunchSectors_arcCurve
    (isTQFTOperator_bhmvRepresentation ℂ A _) (hδ.trans (by ring)) hδ0 _ hk)

end Canon.BHMVPlanar

end
