/-
The half turn of the standard surface on the loops.
-/
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HalfTurn

/-!
# The half turn on the loops

The half turn fixes the base point and the right ends and exchanges opposite quarters. So it takes
each crossing to the opposite one.

## Main definitions

* `Canon.StandardSurface.halfTurnDiffeo`: the half turn as a diffeomorphism.

## Main results

* `Canon.StandardSurface.loopAction_halfTurn_x`, `Canon.StandardSurface.loopAction_halfTurn_s`
-/

noncomputable section

open Set
open scoped Topology unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

variable (g) in
/-- The half turn as a diffeomorphism. -/
def halfTurnDiffeo : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g where
  toEquiv := (halfTurn g).toEquiv
  contMDiff_toFun := contMDiff_halfTurn
  contMDiff_invFun := contMDiff_halfTurn

/-- The half turn keeps the points of the axis. -/
theorem halfTurn_of_eq_zero {p : Surface g} (h1 : incl p 1 = 0) (h2 : incl p 2 = 0) :
    halfTurn g p = p :=
  isEmbedding_incl.injective (by
    rw [incl_halfTurn, axisTurn_apply]
    ext i
    fin_cases i <;> simp [h1, h2])

/-- The right ends are on the axis. -/
theorem incl_rightEnd_eq_zero (k : ℕ) :
    incl (rightEnd g k) 1 = 0 ∧ incl (rightEnd g k) 2 = 0 := by
  obtain ⟨h1, h2⟩ := rightEnd_mem (g := g) k (true, true)
  obtain ⟨h3, h4⟩ := rightEnd_mem (g := g) k (false, false)
  simp [sign] at h1 h2 h3 h4
  constructor <;> linarith

/-- The half turn fixes the base point. -/
theorem halfTurnDiffeo_base : halfTurnDiffeo g (base g) = base g :=
  halfTurn_of_eq_zero (show incl (base g) 1 = 0 from rfl) (show incl (base g) 2 = 0 from rfl)

/-- The half turn exchanges opposite quarters. -/
theorem halfTurn_mem_quarter {q : Bool × Bool} {p : Surface g} (h : p ∈ quarter g q) :
    halfTurn g p ∈ quarter g (!q.1, !q.2) := by
  obtain ⟨s, τ⟩ := q
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [incl_halfTurn, axisTurn_apply]; cases s <;> simpa [sign] using h1
  · rw [incl_halfTurn, axisTurn_apply]; cases τ <;> simpa [sign] using h2

/-- The half turn takes a crossing to the opposite one. -/
theorem loopAction_halfTurn_crossing (q q' : Bool × Bool) (k : ℕ) :
    loopAction (halfTurnDiffeo g) halfTurnDiffeo_base (crossing g q q' k) =
      crossing g (!q.1, !q.2) (!q'.1, !q'.2) k := by
  have hfix : halfTurnDiffeo g (rightEnd g k) = rightEnd g k :=
    halfTurn_of_eq_zero (incl_rightEnd_eq_zero k).1 (incl_rightEnd_eq_zero k).2
  have hray : ∀ q : Bool × Bool,
      mk (((joinedIn_base (rightEnd_mem (g := g) k q)).somePath.map
        (halfTurnDiffeo g).continuous).cast halfTurnDiffeo_base.symm hfix.symm) =
        ray (rightEnd_mem k (!q.1, !q.2)) := fun q =>
    mk_eq_ray _ (range_subset_iff.2 fun t =>
      halfTurn_mem_quarter ((joinedIn_base (rightEnd_mem k q)).somePath_mem t))
  set γ := (joinedIn_base (rightEnd_mem (g := g) k q)).somePath
  set γ' := (joinedIn_base (rightEnd_mem (g := g) k q')).somePath
  have hc : crossing g q q' k = FundamentalGroup.fromPath (mk (γ'.trans γ.symm)) := by
    rw [crossing, switch, ray, ray, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
  conv_lhs => rw [hc]
  rw [loopAction, FundamentalGroup.mapOfEq_apply]
  have hp : (((γ'.trans γ.symm).map (halfTurnDiffeo g).continuous).cast halfTurnDiffeo_base.symm
      halfTurnDiffeo_base.symm) =
      ((γ'.map (halfTurnDiffeo g).continuous).cast halfTurnDiffeo_base.symm hfix.symm).trans
      ((γ.map (halfTurnDiffeo g).continuous).cast halfTurnDiffeo_base.symm hfix.symm).symm :=
    Path.ext (funext fun t => by
      show halfTurnDiffeo g ((γ'.trans γ.symm) t) = _
      simp only [Path.trans_apply]
      split_ifs <;> rfl)
  refine (congrArg mk hp).trans ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hray q, hray q']
  rfl

/-- The half turn on the loops round the holes. -/
theorem loopAction_halfTurn_x {k : ℕ} (hk : k < g) :
    loopAction (halfTurnDiffeo g) halfTurnDiffeo_base ((loops g).x k) =
      prefixProd (loops g).y k * ((loops g).y k)⁻¹ * (prefixProd (loops g).y k)⁻¹ := by
  have e : prefixProd (loops g).y k * ((loops g).y k)⁻¹ * (prefixProd (loops g).y k)⁻¹ =
      prefixProd (loops g).y k * (prefixProd (loops g).y (k + 1))⁻¹ := by
    rw [prefixProd_succ, mul_inv_rev, mul_assoc]
  rw [e, prefixProd_lowerLoop hk.le, prefixProd_lowerLoop hk,
    show (loops g).x k = upperLoop g k from rfl, upperLoop, map_mul, map_inv,
    loopAction_halfTurn_crossing, loopAction_halfTurn_crossing, inv_inv]
  simp only [Bool.not_true, Bool.not_false, crossing, switch_inv]

/-- The half turn on the loops across the holes. -/
theorem loopAction_halfTurn_s {k : ℕ} (hk : k < g) :
    loopAction (halfTurnDiffeo g) halfTurnDiffeo_base ((loops g).s k) =
      prefixProd (loops g).x k * ((loops g).s k)⁻¹ * (prefixProd (loops g).y k)⁻¹ := by
  rw [prefixProd_lowerLoop hk.le, prefixProd_upperLoop,
    show (loops g).s k = arcLoop g k from rfl, arcLoop, map_inv, loopAction_halfTurn_crossing,
    inv_inv, inv_inv]
  simp only [Bool.not_true, Bool.not_false, crossing, switch_inv, switch_mul_switch]

end Canon.StandardSurface

end
