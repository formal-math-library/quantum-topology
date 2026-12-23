import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Reverse
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport

/-!
# Reversal of linked bordisms

Reversal respects equivalence, is an involution up to equivalence and turns gluing round.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.LinkedBordism

variable {S T U : ExtendedSurface}

/-- Reversal respects equivalence. -/
theorem IsEquivalent.reverse {M N : LinkedBordism S T} (h : M.IsEquivalent N) :
    M.reverse.IsEquivalent N.reverse :=
  let ⟨hw, φ, hφ, hin, hout, hl⟩ := h
  ⟨congrArg Neg.neg hw, φ, isOrientationPreserving_neg_neg_iff.2 hφ, hout, hin, hl⟩

/-- Reversing twice gives back the linked bordism up to equivalence. -/
theorem reverse_reverse (M : LinkedBordism S T) : M.reverse.reverse.IsEquivalent M := by
  refine isEquivalent_of_support_eq (neg_neg _) (Diffeomorph.refl _ _ _) ?_ (fun _ => .rfl)
    (fun _ => .rfl) ?_
  · show IsOrientationPreserving (- -M.bordism.orientation) M.bordism.orientation id
    rw [neg_neg]
    exact isOrientationPreserving_id _
  · show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = M.link.support
    rw [tangentMap_id, image_id]

/-- The reverse of a composite is the composite of the reverses in the other order. -/
theorem reverse_comp (M : LinkedBordism S T) (N : LinkedBordism T U) :
    (M.comp N).reverse.IsEquivalent (N.reverse.comp M.reverse) := by
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology T.surface
  let Φ : (M.comp N).reverse.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (N.reverse.comp M.reverse).bordism.carrier := M.bordism.reverseGluing N.bordism
  refine isEquivalent_of_support_eq ?_ Φ
    (M.bordism.isOrientationPreserving_reverseGluing N.bordism) (fun _ => .rfl) (fun _ => .rfl) ?_
  · show -(M.weight + N.weight - maslovIndex T.surface.cupForm
        (M.bordism.pushLagrangian S.lagrangian) T.lagrangian
        (N.bordism.pullLagrangian U.lagrangian)) =
      -N.weight + -M.weight - maslovIndex T.surface.cupForm
        (N.bordism.pullLagrangian U.lagrangian) T.lagrangian
        (M.bordism.pushLagrangian S.lagrangian)
    rw [maslovIndex_swap T.surface.cupForm_isAlt T.lagrangian
        (N.bordism.pullLagrangian U.lagrangian),
      maslovIndex_rotate T.surface.cupForm_isAlt (M.bordism.pushLagrangian S.lagrangian)]
    ring
  · show tangentMap (collarModel 2) (collarModel 2) Φ '' (M.comp N).link.support =
      (N.reverse.comp M.reverse).link.support
    refine (image_support_comp M N fun x _ => Φ.mdifferentiable (by simp) x).trans
      (Eq.trans ?_ (support_comp N.reverse M.reverse).symm)
    exact union_comm _ _

end Canon.LinkedBordism

end
