/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.PolynomialExists
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.SeriesTrace

/-!
# Braids with equivalent closures

Closures of braids which are equivalent as links of the sphere have the same value in the plane,
so `v` to the exponent sum times the evaluation at the unknot of the closure in the annulus is the
same for the two braids.

## Main results

* `SkeinStructure.PlaneCurve.zpow_mul_ev_closure_eq`.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly Homfly.FramedAnnulus Braid
open scoped Manifold

/-- **Braids with equivalent closures** have the same `v ^ e` times evaluation, `e` the exponent
sum. -/
theorem zpow_mul_ev_closure_eq {K : Type*} [Field K] {v s : Kˣ}
    (hs : (s : K) - (s : K)⁻¹ ≠ 0) (hv2 : (v : K) ^ 2 ≠ 1) {ev : AnnulusAlgebra v s →ₗ[K] K}
    (hev : IsUnknotEvaluation v s ev) {n m k : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (m - 1) × Bool)) {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ}
    (hL : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L)
    (hL' : IsClosure (BraidGroup.mk m (FreeGroup.mk w')) L')
    (h : L.toSphere.Equivalent L'.toSphere) :
    (v : K) ^ Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) *
        ev (closure _ _ _ w) =
      (v : K) ^ Multiplicative.toAdd
          (BraidGroup.exponentSum m (BraidGroup.mk m (FreeGroup.mk w'))) *
        ev (closure _ _ _ w') := by
  let _ : Invertible (1 : K) := invertibleOne
  have hz : IsUnit ((s : K) - (s : K)⁻¹) := isUnit_iff_ne_zero.2 hs
  obtain ⟨P, hP⟩ := exists_isHomflyPolynomial_of_isUnit v⁻¹ hz
  have htr := Classical.choose_spec (HeckeAlgebraB.exists_isOcneanuTrace
    ((s : K) - (s : K)⁻¹) 1 (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)))
  have hval : ∀ {d : ℕ} (u : List (Fin (d - 1) × Bool))
      {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ},
      IsClosure (BraidGroup.mk d (FreeGroup.mk u)) M →
      linkValue v hz M = (v : K) ^ Multiplicative.toAdd
        (BraidGroup.exponentSum d (BraidGroup.mk d (FreeGroup.mk u))) * ev (closure _ _ _ u) := by
    intro d u M hM
    rw [linkValue_eq_of_isClosure v s hz hv2 htr hM, ← skeinTrace_ofBraid v v s htr,
      skeinTrace_ofBraid_eq_zpow_mul v,
      (UnknotEvaluation.existsUnique_isUnknotEvaluation (v := v) (s := s)
        (by rwa [Units.val_inv_eq_inv_val]) hv2).2 ev hev d u]
  rw [← hval w hL, ← hval w' hL', linkValue_eq_mul_homfly v hz hP, linkValue_eq_mul_homfly v hz hP,
    hP.1 k _ _ h]

end SkeinStructure.PlaneCurve
