import Canon.Topology.Knot.Khovanov.CubeComplex


namespace Khovanov.CubeComplexAgreement

open Khovanov

universe u

variable {X : Type u}

theorem tail_eq_true_iff (ξ : CubeEdge X) (i : X) :
    ξ.tail i = true ↔ ξ.label i = some true := by
  simp only [CubeEdge.tail]
  cases h : ξ.label i with
  | none => simp
  | some b => cases b <;> simp

theorem sign_eq_neg_one_pow_sum_indicator [Fintype X] [LinearOrder X] (ξ : CubeEdge X) :
    ξ.sign = (-1) ^ (∑ i ∈ Finset.univ.filter (· < ξ.star),
      if ξ.label i = some true then 1 else 0) := by
  rw [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  rfl

theorem sign_eq_neg_one_pow_sum_tail [Fintype X] [LinearOrder X] (ξ : CubeEdge X) :
    ξ.sign = (-1) ^ (∑ i ∈ Finset.univ.filter (· < ξ.star), (ξ.tail i).toNat) := by
  rw [sign_eq_neg_one_pow_sum_indicator]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ξ.tail i = true
  · rw [if_pos ((tail_eq_true_iff ξ i).1 h), h]
    rfl
  · rw [if_neg (mt (tail_eq_true_iff ξ i).2 h), Bool.eq_false_iff.2 h]
    rfl

theorem ofTail_tail_star [DecidableEq X] (ξ : CubeEdge X) :
    CubeEdge.ofTail ξ.tail ξ.star = ξ := by
  obtain ⟨l, j, hl⟩ := ξ
  have hfun : Function.update (fun x => some ((l x).getD false)) j none = l := by
    funext x
    rcases eq_or_ne x j with rfl | hx
    · rw [Function.update_self, (hl x).2 rfl]
    · rw [Function.update_of_ne hx]
      cases h : l x with
      | none => exact absurd ((hl x).1 h) hx
      | some b => rfl
  simp only [CubeEdge.ofTail, CubeEdge.tail, hfun]

end Khovanov.CubeComplexAgreement
