import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftExchange
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Basic

/-!
# The value of a link in the reduced stated skein algebra

The value of a link is the class of its slid tangle in positive order, times `v` to the power of
its twist less its number of pairs of ends. It depends only on the homotopy class, is one on the
empty link and satisfies the boundary skein relation.

## Main declarations

* `Canon.MarkedSurface.ShiftBoxes.shiftValue`
* `Canon.MarkedSurface.ShiftBoxes.shiftValue_eq_smul_mk`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein

variable {S : MarkedSurface} (B : ShiftBoxes S) {R : Type*} [CommRing R] (v : Rˣ) {L L' : Link S}

/-- The slid tangle of a link in positive order, for chosen heights. -/
def orderedTangle (L : Link S) : StatedTangle S.punctured :=
  B.shiftTangle L _ (exists_shiftField B L).choose_spec.isShiftHeight.toIsLinkHeight

/-- The value of a link: its slid tangle in positive order times `v` to the power of its twist
less its number of pairs of ends. -/
def shiftValue (L : Link S) : ReducedStatedSkeinAlgebra S v :=
  ((v ^ (L.endpointTwist - L.numEndPairs) : Rˣ) : R) •
    ReducedStatedSkeinAlgebra.mk S v (B.orderedTangle L)

/-- The value in terms of the slid tangle at any heights. -/
theorem shiftValue_eq_smul_mk {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h) :
    B.shiftValue v L =
      ((v ^ (L.endpointTwist - L.numEndPairs + 2 * (L.inversions h).card) : Rˣ) : R) •
        ReducedStatedSkeinAlgebra.mk S v (B.shiftTangle L h H) := by
  have hx := congrArg (ReducedStatedSkeinAlgebra.quotientMap S v)
    (B.mk_shiftTangle_eq_smul v H (exists_shiftField B L).choose_spec.isShiftHeight)
  rw [map_smul] at hx
  change ReducedStatedSkeinAlgebra.mk S v (B.shiftTangle L h H) =
    _ • ReducedStatedSkeinAlgebra.mk S v (B.orderedTangle L) at hx
  rw [hx, smul_smul, ← Units.val_mul, shiftValue]
  congr 2
  rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast
  ring

/-- The value in terms of the slid tangle at heights in positive order. -/
theorem shiftValue_eq_smul_mk_of_order {h : Fin L.numCurves → ℝ → ℝ} (H : IsShiftHeight B L h) :
    B.shiftValue v L = ((v ^ (L.endpointTwist - L.numEndPairs) : Rˣ) : R) •
      ReducedStatedSkeinAlgebra.mk S v (B.shiftTangle L h H.toIsLinkHeight) := by
  rw [B.shiftValue_eq_smul_mk v H.toIsLinkHeight, B.inversions_eq_empty H, Finset.card_empty,
    Nat.cast_zero, mul_zero, add_zero]

lemma orderedTangle_isIsotopic (h : B.shiftClass L = B.shiftClass L') :
    (B.orderedTangle L).IsIsotopic (B.orderedTangle L') :=
  Quotient.exact h

/-- Homotopic links have one value. -/
theorem shiftValue_eq_of_isHomotopic (h : L.IsHomotopic L') :
    B.shiftValue v L = B.shiftValue v L' := by
  obtain ⟨h1, h2, h3⟩ := h.shiftClass_eq B
  rw [shiftValue, shiftValue, h2, h3,
    ReducedStatedSkeinAlgebra.mk_congr (B.orderedTangle_isIsotopic h1)]

/-- The empty link has the value one. -/
theorem shiftValue_empty : B.shiftValue v (Link.empty S) = 1 := by
  have he : ∀ a : (Link.empty S).ends, False := fun a => a.1.1.elim0
  have hN : (Link.empty S).numEndPairs = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p _ => he p.1)
  have hT : (Link.empty S).endpointTwist = 0 := by
    rw [Link.endpointTwist_eq_sum]
    exact Finset.sum_eq_zero fun a _ => (he a).elim
  rw [shiftValue, hN, hT, Nat.cast_zero, sub_zero, zpow_zero, Units.val_one, one_smul,
    ← ReducedStatedSkeinAlgebra.mk_empty S v]
  refine ReducedStatedSkeinAlgebra.mk_congr (StatedTangle.isIsotopic_of_support_eq ?_ ?_)
  · refine (B.support_shiftTangle _).trans ?_
    ext z
    simp [Tangle.support, StatedTangle.empty, Tangle.empty, Link.empty, CurveDiagram.empty]
  · intro p
    exact ((tangleEnd_surjective (L := Link.empty S) p).choose.1.1).elim0

/-- The boundary skein relation holds for the values. -/
theorem shiftValue_eq_smul_of_sameCrossings (h : L.SameCrossings L') :
    B.shiftValue v L =
      ((v ^ (L.endpointTwist - L'.endpointTwist) : Rˣ) : R) • B.shiftValue v L' := by
  have hN : L.numEndPairs = L'.numEndPairs :=
    Link.numEndPairs_eq_of_sdiff_eq isClosed_empty (fun _ _ => id) (by rw [h.1])
  rw [shiftValue, shiftValue, hN, smul_smul, ← Units.val_mul, ← zpow_add,
    ReducedStatedSkeinAlgebra.mk_congr (B.orderedTangle_isIsotopic
      (B.shiftClass_eq_of_eq h.1 fun x hx => h.2 x (.inl hx))),
    show L.endpointTwist - L'.endpointTwist + (L'.endpointTwist - L'.numEndPairs) =
      L.endpointTwist - (L'.numEndPairs : ℤ) by ring]

end Canon.MarkedSurface.ShiftBoxes

end
