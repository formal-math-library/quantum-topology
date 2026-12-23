import Canon.Other.Proofs.Lemmas.Topology.CircleParity

/-!
# The parity of a loop of the circle with a given angle

A loop of the circle whose angle grows by an odd multiple of `2π` has parity `-1`.
-/

noncomputable section

open scoped unitInterval Real

namespace Circle

/-- The parity of a conjugate of a loop whose angle grows by an odd multiple of `2π`. -/
theorem parity_conj_of_odd_turns {x y : Circle} (p : Path x y) (ℓ : Path y y) (θ : C(ℝ, ℝ))
    (hθ : ∀ t : I, Circle.exp (θ t) = ℓ t) {m : ℤ} (hm : θ 1 = θ 0 + (2 * m + 1) * (2 * π)) :
    parity x (FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm))) = -1 := by
  refine (Int.units_eq_one_or _).resolve_left fun h1 => ?_
  let cov := (Circle.isQuotientCoveringMap_npow 2).isCoveringMap
  have hcl : cov.monodromy (.mk ℓ) (cov.monodromy (.mk p) (sqrtPoint x)) =
      cov.monodromy (.mk p) (sqrtPoint x) := by
    have hm' : cov.monodromy (.mk ((p.trans ℓ).trans p.symm)) (sqrtPoint x) = sqrtPoint x :=
      parity_eq_one_iff.1 h1
    rw [Path.Homotopic.Quotient.mk_trans, cov.monodromy_trans_apply,
      Path.Homotopic.Quotient.mk_trans, cov.monodromy_trans_apply] at hm'
    refine (cov.monodromy_bijective (.mk p.symm)).1 (hm'.trans ?_)
    rw [← cov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans_symm p),
      Path.Homotopic.Quotient.mk_refl, cov.monodromy_refl, id_eq]
  set e := cov.monodromy (.mk p) (sqrtPoint x)
  have he : ℓ 0 = (e : Circle) ^ 2 := ℓ.source.trans e.2.symm
  let L : C(I, Circle) := cov.liftPath ℓ.toContinuousMap e he
  have hL : ∀ t, L t ^ 2 = ℓ t := congrFun (cov.liftPath_lifts ℓ.toContinuousMap e he)
  have hL1 : L 1 = L 0 := (congrArg Subtype.val hcl).trans (cov.liftPath_zero ..).symm
  let c : Circle := L 0 / Circle.exp (θ 0 / 2)
  have hsq : ∀ t : I, Circle.exp (θ t / 2) ^ 2 = ℓ t := fun t => by
    rw [pow_two, ← Circle.exp_add, add_halves, hθ]
  have hc : c ^ 2 = 1 := by
    rw [div_pow, hL, ← hsq 0]
    exact div_self' _
  have key : ⇑L = fun t : I => c * Circle.exp (θ t / 2) := by
    refine cov.eq_of_comp_eq L.continuous (by fun_prop) (funext fun t => ?_) 0 ?_
    · simp only [Function.comp_apply, mul_pow, hc, one_mul, hL, hsq]
    · simp [c]
  have h01 : Circle.exp (θ 1 / 2) = -Circle.exp (θ 0 / 2) := by
    rw [hm, show (θ 0 + (2 * (m : ℝ) + 1) * (2 * π)) / 2 = θ 0 / 2 + π + m * (2 * π) by ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_add]
    refine Circle.ext ?_
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have e1 : L 1 = c * Circle.exp (θ 1 / 2) := congrFun key 1
  have e0 : L 0 = c * Circle.exp (θ 0 / 2) := congrFun key 0
  rw [h01, mul_neg, ← e0, hL1] at e1
  exact Circle.neg_ne_self (L 0) e1.symm

end Circle
