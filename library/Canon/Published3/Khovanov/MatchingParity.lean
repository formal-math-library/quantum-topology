import Canon.Khovanov.ArcAlgebra.Closure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# The arcs of a crossingless matching join points of different parity

Between the two ends of an arc of a crossingless matching the points are matched among themselves,
so their number is even.
-/

namespace Published3

open KhovanovArc TemperleyLiebB

variable {n : ℕ} (a : Matching n)

/-- The points between the two ends of an arc are matched among themselves. -/
theorem partner_mem_Ioo {i j : Fin (2 * n)} (hj : j ∈ Finset.Ioo i (a.partner i)) :
    a.partner j ∈ Finset.Ioo i (a.partner i) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hj
  have hno := a.2.2.2
  have hpos : ∀ x y : Fin (2 * n), x < y →
      boundaryPos (m := 0) (Sum.inr y) < boundaryPos (m := 0) (Sum.inr x) := by
    intro x y h
    simp only [boundaryPos]
    omega
  have hi : a.partner j ≠ i := fun h => h2.ne (by rw [← h, a.partner_partner])
  have hi' : a.partner j ≠ a.partner i := fun h => h1.ne' (by
    rw [← a.partner_partner j, h, a.partner_partner])
  refine Finset.mem_Ioo.2 ⟨lt_of_le_of_ne (not_lt.1 fun h => ?_) hi.symm,
    lt_of_le_of_ne (not_lt.1 fun h => ?_) hi'⟩
  · refine hno (Sum.inr (a.partner i)) (Sum.inr j) (hpos _ _ h2) ?_ ?_
    · rw [a.apply_inr, a.partner_partner]
      exact hpos _ _ h1
    · rw [a.apply_inr, a.apply_inr, a.partner_partner]
      exact hpos _ _ h
  · refine hno (Sum.inr (a.partner j)) (Sum.inr (a.partner i)) (hpos _ _ h) ?_ ?_
    · rw [a.apply_inr, a.partner_partner]
      exact hpos _ _ h2
    · rw [a.apply_inr, a.apply_inr, a.partner_partner, a.partner_partner]
      exact hpos _ _ h1

/-- **The two ends of an arc of a crossingless matching have different parity.** -/
theorem even_partner_iff (i : Fin (2 * n)) : Even (a.partner i : ℕ) ↔ ¬ Even (i : ℕ) := by
  have key : ∀ i : Fin (2 * n), i < a.partner i →
      (Even (a.partner i : ℕ) ↔ ¬ Even (i : ℕ)) := by
    intro i hi
    have hsum : ∑ _j ∈ Finset.Ioo i (a.partner i), (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun j _ => a.partner j) (fun _ _ => CharTwo.add_self_eq_zero _)
        (fun j _ _ => a.partner_ne j) (fun _ hj => partner_mem_Ioo a hj)
        (fun j _ => a.partner_partner j)
    rw [Finset.sum_const, nsmul_one, Fin.card_Ioo, ZMod.natCast_eq_zero_iff_even] at hsum
    have h : (i : ℕ) < a.partner i := hi
    rw [Nat.even_iff] at hsum ⊢
    rw [Nat.even_iff]
    omega
  rcases lt_or_gt_of_ne (a.partner_ne i) with h | h
  · have := key (a.partner i) (by rwa [a.partner_partner])
    rw [a.partner_partner] at this
    tauto
  · exact key i h

end Published3
