/-
Tests for intersection numbers of cycles on the cusps of an ideal triangulation.
-/
import Canon.Lemmas.KnotResurgence.FigureEightBasis
import Canon.Lemmas.Links2.CuspPairing.Boundary
import Canon.Published2.CuspPairing

/-!
# Tests for intersection numbers on the cusps

The intersection number is alternating and bilinear, and it is zero when one cycle is a boundary.
The meridian and the longitude of the figure-eight knot have intersection number one.  On fluxes of
corner weights twice the intersection number is a sum over the corners.
-/

namespace Published2.CuspPairingSanity

open CuspPairing Equiv Finset TuraevViro TuraevViro.GluedTetrahedra

variable {M K : Type} [TopologicalSpace M] [Field K]

/-- Property. The intersection number changes its sign when the cycles are exchanged. -/
theorem intersection_comm (T : GluedTetrahedra M) (φ ψ : T.Tet → Fin 4 → Fin 4 → K) :
    intersection T ψ φ = -intersection T φ ψ := by
  rw [intersection, intersection, ← neg_div, ← sum_neg_distrib]
  refine congrArg (· / 6) (sum_congr rfl fun t _ => ?_)
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun π _ => by ring

/-- Property. The intersection number is linear in the first cycle. -/
theorem intersection_smul_add (T : GluedTetrahedra M) (c : K) (φ φ' ψ : T.Tet → Fin 4 → Fin 4 → K) :
    intersection T (c • φ + φ') ψ = c * intersection T φ ψ + intersection T φ' ψ := by
  rw [intersection, intersection, intersection, ← mul_div_assoc, ← add_div, mul_sum,
    ← sum_add_distrib]
  refine congrArg (· / 6) (sum_congr rfl fun t _ => ?_)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Value. On the flux of corner weights and a cycle, twice the intersection number is the sum over
the corners of the flux of the cycle into the opposite side times the weight. -/
theorem two_mul_intersection_sideFlux (T : GluedTetrahedra M) (w ψ : T.Tet → Fin 4 → Fin 4 → ℤ)
    (hψ : ψ ∈ T.peripheralCycles) :
    2 * intersection T (fun t a b => (T.sideFlux w t a b : ℚ)) (fun t a b => (ψ t a b : ℚ)) =
      ∑ t, ∑ a, ∑ c, (w t a c : ℚ) * -ψ t a c := by
  have h := congrArg (Int.cast (R := ℚ)) (sum_det_sideFlux w ψ hψ.1 hψ.2.1)
  push_cast at h
  rw [intersection, h]
  simp only [mul_neg, sum_neg_distrib]
  ring

/-- Property. A boundary has intersection number zero with every cycle, so that the intersection
number is one of homology classes. -/
theorem intersection_boundary (T : GluedTetrahedra M) (φ ψ : T.Tet → Fin 4 → Fin 4 → ℤ)
    (hφ : φ ∈ T.peripheralBoundaries) (hψ : ψ ∈ T.peripheralCycles) :
    intersection T (fun t a b => (φ t a b : ℚ)) (fun t a b => (ψ t a b : ℚ)) = 0 := by
  obtain ⟨u, rfl⟩ := hφ
  have h := two_mul_intersection_sideFlux T (T.vertexWeight u) ψ hψ
  have h1 := congrArg (Int.cast (R := ℚ)) (sum_vertexWeight_mul u hψ)
  push_cast at h1
  simp only [mul_neg, sum_neg_distrib, h1, neg_zero] at h
  linarith

/-- Example. The meridian and the longitude of the figure-eight knot have intersection number
one. -/
theorem intersection_meridian_longitude :
    intersection IdealExamples.figureEight
      (fun t a b => (IdealExamples.figureEight.sideFlux IndexExamples.meridianWeight t a b : ℚ))
      (fun t a b => (IdealExamples.figureEight.sideFlux IndexExamples.longitudeWeight t a b : ℚ)) =
        1 := by
  have h : ∑ t : Bool, ∑ a, ∑ c, IndexExamples.meridianWeight t a c *
      -IdealExamples.figureEight.sideFlux IndexExamples.longitudeWeight t a c = 2 := by
    unfold sideFlux
    decide +kernel
  have h1 := two_mul_intersection_sideFlux IdealExamples.figureEight IndexExamples.meridianWeight _
    IndexExamples.meridianFlux_mem.2
  simp only [← Int.cast_neg, ← Int.cast_mul, ← Int.cast_sum] at h1
  have h2 := h1.trans (congrArg (Int.cast (R := ℚ)) h)
  push_cast at h2
  linarith

end Published2.CuspPairingSanity
