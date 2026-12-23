import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SurfaceGroupTransport
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleClass
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.InnerAction

/-!
# Pushes of the base point by twists at the first hole

The two twists along the curves across the first hole together conjugate the loops by the loop
across it, so they push the base point along that loop. Their commutator with the twist round the
hole pushes it along a conjugate of the loop round the hole.

## Main results

* `Canon.StandardSurface.isPointPush_arcPair`, `Canon.StandardSurface.isPointPush_upperPush`.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The product of the inverse twists along the two curves across the first hole. -/
def arcPair (hg : 0 < g) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (arcTwist g false hg (-1)).trans (arcTwist g true hg (-1))

/-- The commutator of the twist round the first hole with the pair across it. -/
def upperPush (hg : 0 < g) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (arcPair hg).symm.trans ((twist g zero_lt_one hg 1).symm.trans
    ((arcPair hg).trans (twist g zero_lt_one hg 1)))

/-- The pair conjugates the loops by the loop across. -/
theorem loopAction_arcPair (hg : 0 < g) (γ : FundamentalGroup (Surface g) (base g)) :
    loopAction (arcPair hg) (by simp [arcPair, arcTwist_base]) γ =
      (loops g).s 0 * γ * ((loops g).s 0)⁻¹ := by
  suffices h : loopAction (arcPair hg) (by simp [arcPair, arcTwist_base]) =
      (MulAut.conj ((loops g).s 0)).toMonoidHom by rw [h]; rfl
  refine hom_ext_loops (fun l hl => ?_) fun l hl => ?_
  · show loopAction ((arcTwist g false hg (-1)).trans (arcTwist g true hg (-1))) _ _ = _
    rw [loopAction_trans _ _ (arcTwist_base hg _) (arcTwist_base hg _),
      (loopAction_arcTwist hg (-1) hl).1, map_mul, (loopAction_arcTwist_front hg (-1) hl).1]
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp only [(loopAction_arcTwist_front hg (-1) hl).2, prefixProd_zero, map_zpow, map_mul,
        map_inv, if_true, lt_irrefl, if_false, le_refl, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      group
    · simp only [h, h.le, h.ne', if_true, if_false, map_one, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      group
  · show loopAction ((arcTwist g false hg (-1)).trans (arcTwist g true hg (-1))) _ _ = _
    rw [loopAction_trans _ _ (arcTwist_base hg _) (arcTwist_base hg _),
      (loopAction_arcTwist hg (-1) hl).2, (loopAction_arcTwist_front hg (-1) hl).2]
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp only [lt_irrefl, if_false, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · simp only [h, if_true, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group

/-- The pair pushes the base point along the loop across. -/
theorem isPointPush_arcPair (hg : 2 ≤ g) :
    IsPointPush (base g) ((loops g).s 0) (arcPair (by omega : 0 < g)) :=
  isPointPush_of_loopAction_eq hg _ _ (loopAction_arcPair _)

/-- The twist round the first hole multiplies the loop across by the loop round it. -/
theorem loopAction_twist_handle (hg : 0 < g) :
    loopAction (twist g zero_lt_one hg 1) (twist_base zero_lt_one hg 1) ((loops g).s 0) =
      (loops g).s 0 * (loops g).x 0 := by
  show loopAction _ _ (crossing g (true, true) (true, false) 0)⁻¹ = _
  rw [map_inv, loopAction, (mapOfEq_twist_loops zero_lt_one hg 1 0).2]
  simp only [loops, upperLoop, arcLoop, crossing_zero, le_refl, zero_lt_one, and_self, if_true]
  group

/-- The commutator pushes along a conjugate of the loop round the first hole. -/
theorem isPointPush_upperPush (hg : 2 ≤ g) :
    IsPointPush (base g) ((loops g).s 0 * (loops g).x 0 * ((loops g).s 0)⁻¹)
      (upperPush (by omega : 0 < g)) := by
  have h₁ := (isPointPush_arcPair hg).conj (twist g zero_lt_one (by omega : 0 < g) 1)
    (twist_base zero_lt_one _ 1)
  rw [show FundamentalGroup.mapOfEq _ _ ((loops g).s 0) = (loops g).s 0 * (loops g).x 0 from
    loopAction_twist_handle (by omega)] at h₁
  exact h₁.mul (isPointPush_arcPair hg).symm

end Canon.StandardSurface

end
