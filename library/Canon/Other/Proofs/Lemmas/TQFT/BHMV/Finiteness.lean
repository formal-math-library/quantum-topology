import Canon.Other.Proofs.Lemmas.Skein.Torus.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CoreValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StateSpaceFinite
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finiteness of the state spaces at a root of unity

As space is spanned by the empty link and the torus by the threaded curves, at a root of unity
with `A⁴ ≠ 1` the core of the handlebody of genus one is integral and the state spaces are finite
modules.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.Torus (top_le_span_threadedFamily)

/-- At a root of unity with `A⁴ ≠ 1` the class of the core is integral. -/
theorem isIntegral_coreCurve_of_isOfFinOrder {K : Type*} [Field K] {A : Kˣ} (hA : IsOfFinOrder A)
    (hA4 : A ^ 4 ≠ 1) :
    IsIntegral K (Ideal.Quotient.mk (regionIdeal 1 K A)
      (SkeinAlgebra.mk _ K A coreCurve.flatLift)) := by
  refine isIntegral_coreCurve (r := orderOf (A ^ 4))
    (top_le_iff.1 ((top_le_span_threadedFamily A).trans (Submodule.span_mono ?_)))
    (spanSpace K A) (fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => hA4 ?_)
    hA.pow.orderOf_pos (by rw [pow_mul, pow_orderOf_eq_one])
  · rintro _ ⟨_ | v, rfl⟩
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨v.1, rfl⟩]
  · have h2 : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
    calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
      _ = 1 := by nth_rw 2 [h2]; rw [← zpow_add, add_neg_cancel, zpow_zero]

/-- At a root of unity with `A⁴ ≠ 1` all state spaces are finite. -/
theorem finite_bhmvStateSpace {K : Type*} [Field K] {A : Kˣ} (hA : IsOfFinOrder A)
    (hA4 : A ^ 4 ≠ 1) (genera : List ℕ) : Module.Finite K (bhmvStateSpace K A genera) :=
  finite_bhmvStateSpace_of_isIntegral (isIntegral_coreCurve_of_isOfFinOrder hA hA4) genera

end Canon.BHMVPlanar
