/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.UnreducedSeries
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence

/-!
# The series of a closed braid from its class in the annulus

The series of a link is read at the framing parameter `x = v`, the skein of the annulus at
`x = 1`.  So in a field the series of the closure of a braid is `v` to the exponent sum of the
braid times the evaluation at the unknot of its closure in the annulus.

## Main results

* `SkeinStructure.PlaneCurve.skeinTrace_ofBraid_eq_zpow_mul`: the framed trace at `x` and at `1`.
* `SkeinStructure.PlaneCurve.map_unreducedSeries_eq_ev`: the series of a closed braid is a power
  of `v` times the evaluation of its closure.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly Homfly.FramedAnnulus
open LaurentPolynomial (T)
open scoped Manifold

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The framed trace of a braid at `x` is `x` to the exponent sum times the trace at `1`. -/
theorem skeinTrace_ofBraid_eq_zpow_mul (x : Kˣ) {n : ℕ} (β : Braid.BraidGroup n) :
    skeinTrace x v s n (SkeinAlgebra.ofBraid _ _ β) =
      (x : K) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) *
        skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ β) := by
  let _ : Invertible (1 : K) := invertibleOne
  rw [skeinTrace_ofBraid x v s (isOcneanuTrace_family_rescaleT v s),
    skeinTrace_ofBraid 1 v s (isOcneanuTrace_family_rescaleT v s), Units.val_one, one_zpow,
    mul_one]
  ring

/-- **The series of a closed braid in a field** is `v` to the exponent sum of the braid times the
evaluation at the unknot of the closure of a word for it. -/
theorem map_unreducedSeries_eq_ev (φ : LaurentSeries (LaurentPolynomial ℤ) →+* K)
    (hv : φ (HahnSeries.C (T 1)) = (v : K)) (hv2 : (v : K) ^ 2 ≠ 1)
    (hs : φ qInvSubQ.val = (s : K) - (s : K)⁻¹) {ev : AnnulusAlgebra v s →ₗ[K] K}
    (hev : IsUnknotEvaluation v s ev) {n k : ℕ} (w : List (Fin (n - 1) × Bool))
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ}
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    φ (unreducedSeries L.toSphere) =
      (v : K) ^ Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) *
        ev (closure _ _ _ w) := by
  have hz : (s : K) - (s : K)⁻¹ ≠ 0 := hs ▸ (Units.map φ.toMonoidHom qInvSubQ).ne_zero
  rw [map_unreducedSeries_of_isClosure φ hv hv2 (isUnit_iff_ne_zero.2 hz) hs hL,
    skeinTrace_ofBraid_eq_zpow_mul v,
    (UnknotEvaluation.existsUnique_isUnknotEvaluation (v := v) (s := s)
      (by rwa [Units.val_inv_eq_inv_val]) hv2).2 ev hev n w]

end SkeinStructure.PlaneCurve
