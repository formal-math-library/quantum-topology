/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.ExponentSum
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Polar
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Value

/-!
# The exponent sum of the braid of a germ

In unitary coordinates with the axis off the tangent cone the braid of the roots of a reduced
germ of order `n` has exponent sum `μ + n - 1`, so the series of its link is `v ^ (μ + n - 1)`
times the evaluation at the unknot of the closure of that braid in the annulus.

## Main results

* `SkeinStructure.PlaneCurve.exponentSum_eq_milnorNumber`.
* `SkeinStructure.PlaneCurve.map_unreducedSeries_eq_zpow_milnorNumber_mul_ev`.
-/

open scoped Manifold
open Metric MvPowerSeries

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve Homfly Homfly.FramedAnnulus
open LaurentPolynomial (T)

variable {n : ℕ} {f : convergentSeries} {w : ℂ × ℂ} {S : RootSystem n}

/-- **The exponent sum of the braid of a germ** is the Milnor number plus the order minus one. -/
theorem exponentSum_eq_milnorNumber (hf0 : constantCoeff f.1 = 0) (hf : Squarefree f)
    (hn : IsOrder f n) (hform : form f n w ≠ 0) (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1)
    (hc : S.IsCentred) (hp : S.Parametrizes (germFun f ∘ rotate w)) {β : Braid.BraidGroup n}
    (hβ : S.HasBraid β) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) =
      (milnorNumber f : ℤ) + n - 1 :=
  mul_left_cancel₀ (Int.natCast_ne_zero.2 S.N_pos.ne')
    (hβ.exponentSum_mul_eq.trans (sum_analyticOrderNatAt_sub_eq hf0 hf hn hform hw S hc hp))

variable {K : Type*} [Field K] {v s : Kˣ} (φ : LaurentSeries (LaurentPolynomial ℤ) →+* K)

/-- **The series of the link of a reduced germ** in a field: a power of `v` times the evaluation
at the unknot of the closure of the braid of its roots. -/
theorem map_unreducedSeries_eq_zpow_milnorNumber_mul_ev
    (hv : φ (HahnSeries.C (T 1)) = (v : K)) (hv2 : (v : K) ^ 2 ≠ 1)
    (hs : φ qInvSubQ.val = (s : K) - (s : K)⁻¹) {ev : AnnulusAlgebra v s →ₗ[K] K}
    (hev : IsUnknotEvaluation v s ev) (hf0 : constantCoeff f.1 = 0) (hf : Squarefree f)
    (hn : IsOrder f n) (hform : form f n w ≠ 0) (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1)
    (hc : S.IsCentred) (hp : S.Parametrizes (germFun f ∘ rotate w))
    (u : List (Fin (n - 1) × Bool))
    (hβ : S.HasBraid (Braid.BraidGroup.mk n (FreeGroup.mk u))) {k : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}
    (hL : IsSingularityLink f L) :
    φ (unreducedSeries L) =
      (v : K) ^ ((milnorNumber f : ℤ) + n - 1) * ev (closure _ _ _ u) := by
  rw [map_unreducedSeries_eq_ev_of_isSingularityLink φ hv hv2 hs hev hw hc hp u hβ hL,
    exponentSum_eq_milnorNumber hf0 hf hn hform hw hc hp hβ]

end SkeinStructure.PlaneCurve
