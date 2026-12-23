/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Closure
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.SeriesTrace

/-!
# The series of the link of a singularity from the braid of its roots

The unreduced series of an oriented link depends only on its equivalence class, so in a field
that of the link of a singularity is `v` to the exponent sum times the evaluation at the unknot of
the closure in the annulus of the braid of its roots.

## Main results

* `SkeinStructure.PlaneCurve.map_unreducedSeries_eq_ev_of_isSingularityLink`: in the annulus.
-/

open scoped Manifold
open Metric

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve Homfly Homfly.FramedAnnulus
open LaurentPolynomial (T)

/-- Equivalent links have the same unreduced series. -/
theorem unreducedSeries_eq_of_equivalent {k : ℕ}
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}
    (h : L.Equivalent L') : unreducedSeries L = unreducedSeries L' := by
  rw [unreducedSeries, unreducedSeries, reducedSeries, reducedSeries,
    show polynomial L = polynomial L' from polynomial_isHomflyPolynomial.1 _ L L' h]

variable {K : Type*} [Field K] {v s : Kˣ} (φ : LaurentSeries (LaurentPolynomial ℤ) →+* K)
  {n k : ℕ} {f : convergentSeries} {w : ℂ × ℂ} {S : RootSystem n}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}

/-- The series of the link of a singularity by the closure in the annulus of a word for the braid
of its roots. -/
theorem map_unreducedSeries_eq_ev_of_isSingularityLink (hv : φ (HahnSeries.C (T 1)) = (v : K))
    (hv2 : (v : K) ^ 2 ≠ 1) (hs : φ qInvSubQ.val = (s : K) - (s : K)⁻¹)
    {ev : AnnulusAlgebra v s →ₗ[K] K} (hev : IsUnknotEvaluation v s ev)
    (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) (hc : S.IsCentred)
    (hp : S.Parametrizes (germFun f ∘ rotate w)) (u : List (Fin (n - 1) × Bool))
    (hβ : S.HasBraid (Braid.BraidGroup.mk n (FreeGroup.mk u))) (hL : IsSingularityLink f L) :
    φ (unreducedSeries L) =
      (v : K) ^ Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk u))) *
        ev (closure _ _ _ u) := by
  obtain ⟨L₃, hK, hL₃⟩ := exists_isClosure_equivalent hw hc hp hβ hL
  rw [unreducedSeries_eq_of_equivalent hL₃]
  exact map_unreducedSeries_eq_ev φ hv hv2 hs hev u hK

end SkeinStructure.PlaneCurve
