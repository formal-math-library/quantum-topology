import Canon.GaussDiagram.Based.Sanity
import Canon.GaussDiagram.BasedRealizable
import Canon.GaussDiagram.KnotRealizable.Sanity
import Canon.Lemmas.GaussDiagram.BasedCrossed
import Canon.Lemmas.GaussDiagram.BasedCut
import Canon.Published3.GaussDiagram.PlanarityConditions

/-!
# Tests for the conditions on the Gauss words of plane curves

The Gauss diagrams of plane diagrams of knots are balanced, and balanced diagrams satisfy Gauss's
parity condition. The trefoil is an example. Two arrows that cross each other are not balanced, nor
is the trefoil with one sign changed, although it satisfies Gauss's condition.
-/

namespace Published3.GaussDiagramSanity

open Published3.GaussDiagram

section Pairing

/-- The pairing of the trefoil. -/
theorem isGaussPairing_trefoil : IsGaussPairing (n := 3) ![3, 4, 5, 0, 1, 2] := by
  decide

/-- The pairing of the figure-eight knot. -/
theorem isGaussPairing_figureEight : IsGaussPairing (n := 4) ![3, 6, 5, 0, 7, 2, 1, 4] := by
  decide

/-- A circle without double points. -/
theorem isGaussPairing_zero : IsGaussPairing (n := 0) id := by
  decide

/-- A circle with two kinks. -/
theorem isGaussPairing_kinks : IsGaussPairing (n := 2) ![1, 0, 3, 2] := by
  decide

/-- Two double points that are passed alternately: only one passage lies between the two passages of
each of them. -/
theorem not_isGaussPairing_alternate : ¬ IsGaussPairing (n := 2) ![2, 3, 0, 1] := by
  decide

/-- The passages are grouped into pairs. -/
theorem not_isGaussPairing_shift : ¬ IsGaussPairing (n := 3) ![3, 4, 5, 2, 1, 0] := by
  decide

end Pairing

/-- The trefoil with three positive crossings. -/
def trefoil : BasedGaussDiagram where
  arrows := 3
  partner i := i + 3
  isHead i := decide (i.val % 2 = 1)
  sign _ := 1
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner _ := rfl

/-- The trefoil is balanced. -/
theorem isBalanced_trefoil : IsBalanced trefoil := by
  decide

/-- The trefoil with the sign of one of its three crossings changed. -/
def oddTrefoil : BasedGaussDiagram where
  arrows := 3
  partner i := i + 3
  isHead i := decide (i.val % 2 = 1)
  sign i := if i.val % 3 = 0 then -1 else 1
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The condition sees the signs of the crossings: with one sign changed the trefoil is not
balanced, although its pairing satisfies Gauss's condition. -/
theorem not_isBalanced_oddTrefoil :
    ¬ IsBalanced oddTrefoil ∧ IsGaussPairing oddTrefoil.partner := by
  decide

/-- Two arrows that cross each other are not balanced, whatever their signs. -/
theorem not_isBalanced_crossedPair :
    ∀ s t : ℤˣ, ¬ IsBalanced (BasedGaussDiagram.crossedPair s t) := by
  decide

variable {D : BasedGaussDiagram}

/-- The other branch sees the crossing from the other side. -/
theorem crossedFrom_partner (i : Fin (2 * D.arrows)) :
    crossedFrom D (D.partner i) = -crossedFrom D i := by
  unfold crossedFrom
  rw [D.isHead_partner, D.sign_partner]
  cases D.isHead i <;> simp

/-- A balanced diagram satisfies Gauss's condition. -/
theorem isGaussPairing_of_isBalanced (h : IsBalanced D) : IsGaussPairing D.partner := by
  refine ⟨D.partner_partner, fun i => ?_⟩
  have key (i : Fin (2 * D.arrows)) (hi : i < D.partner i) : (D.partner i).val % 2 ≠ i.val % 2 := by
    have h2 (j : Fin (2 * D.arrows)) : ((crossedFrom D j : ℤ) : ZMod 2) = 1 := by
      unfold crossedFrom
      rcases Int.units_eq_one_or (D.sign j) with hs | hs <;> rw [hs] <;> cases D.isHead j <;> decide
    have h3 := congrArg (fun z : ℤ => (z : ZMod 2)) (h i)
    simp only [Int.cast_sum, h2, Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Ioo,
      Int.cast_zero, ZMod.natCast_eq_zero_iff_even] at h3
    have hi' : i.val < (D.partner i).val := hi
    rw [Nat.even_iff] at h3
    omega
  rcases lt_trichotomy i (D.partner i) with hi | hi | hi
  · exact key i hi
  · exact absurd hi.symm (BasedGaussDiagram.Tests.partner_ne D i)
  · have := key (D.partner i) (by rwa [D.partner_partner])
    rw [D.partner_partner] at this
    exact this.symm

/-- The Gauss diagram of a plane diagram of a knot is balanced. -/
theorem isBalanced_of_isRealizable (h : D.IsRealizable) : IsBalanced D := by
  obtain ⟨G, hG, hr⟩ := h
  obtain ⟨e, he, hD⟩ := BasedGaussDiagram.exists_equiv_of_cut hG
  intro i
  rcases le_or_gt (D.partner i) i with hi | hi
  · rw [Finset.Ioo_eq_empty_of_le hi, Finset.sum_empty]
  have hpos : 0 < 2 * D.arrows := by omega
  -- the arc from the passage `i`, included, to its partner, excluded
  let S (x : Fin G.arrows × Bool) : Prop := i ≤ e.symm x ∧ e.symm x < D.partner i
  have hnext (x : Fin G.arrows × Bool) :
      (e.symm (G.next x)).val = ((e.symm x).val + 1) % (2 * D.arrows) := by
    have h1 := BasedGaussDiagram.next_pow_apply e he (e.symm x) 1
    rw [pow_one, Equiv.apply_symm_apply] at h1
    rw [h1, Equiv.symm_apply_apply]
  have h1 := hr.sum_sign_arc S (e i).1 (e i).2
    (by simp only [S, Prod.mk.eta, Equiv.symm_apply_apply, le_refl, true_and, hi])
    (by
      simp only [S, ← (hD i).2.1, Equiv.symm_apply_apply, lt_irrefl, and_false, not_false_eq_true])
    (fun x => by
      have hx := (e.symm x).2
      have hn := hnext x
      have e1 : G.next x = ((e i).1, (e i).2) ↔ e.symm (G.next x) = i := by
        rw [Prod.mk.eta, Equiv.symm_apply_eq]
      have e2 : G.next x = ((e i).1, !(e i).2) ↔ e.symm (G.next x) = D.partner i := by
        rw [← (hD i).2.1, Equiv.symm_apply_eq]
      rw [ne_eq, e1, e2]
      simp only [S, Fin.le_def, Fin.lt_def, Fin.ext_iff] at hi ⊢
      rcases Nat.lt_or_ge ((e.symm x).val + 1) (2 * D.arrows) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hn
        omega
      · have : (e.symm x).val + 1 = 2 * D.arrows := by omega
        rw [this, Nat.mod_self] at hn
        have := (D.partner i).2
        omega)
  have hlt (x : Fin G.arrows × Bool) (hx : x.1 ≠ (e i).1) : i < e.symm x ↔ i ≤ e.symm x :=
    ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h' => hx (by rw [h', Equiv.apply_symm_apply])⟩
  have hsum : ∑ j ∈ Finset.Ioo i (D.partner i), crossedFrom D j =
      ∑ x : Fin G.arrows × Bool, if i < e.symm x ∧ e.symm x < D.partner i then
        (if x.2 then -(G.sign x.1 : ℤ) else G.sign x.1) else 0 := by
    rw [← e.sum_comp, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun j _ => ?_
    rw [(hD j).1, (hD j).2.2, crossedFrom]
  have hterm (a : Fin G.arrows) :
      (∑ b : Bool, if i < e.symm (a, b) ∧ e.symm (a, b) < D.partner i then
        (if b then -(G.sign a : ℤ) else G.sign a) else 0) =
      (if a ≠ (e i).1 ∧ S (a, false) ∧ ¬ S (a, true) then (G.sign a : ℤ) else 0) -
        if a ≠ (e i).1 ∧ S (a, true) ∧ ¬ S (a, false) then (G.sign a : ℤ) else 0 := by
    rw [Fintype.sum_bool]
    rcases eq_or_ne a (e i).1 with rfl | ha
    · have h0 (b : Bool) : ¬ (i < e.symm ((e i).1, b) ∧ e.symm ((e i).1, b) < D.partner i) := by
        rcases eq_or_ne b (e i).2 with rfl | hb
        · simp
        · rw [Bool.eq_not_of_ne hb, ← (hD i).2.1]
          simp
      simp [h0]
    · simp only [hlt (a, true) ha, hlt (a, false) ha]
      by_cases h2 : S (a, false) <;> by_cases h3 : S (a, true) <;>
        simp only [S] at h2 h3 <;> simp [S, ha, h2, h3]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_sub_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter]
  exact sub_eq_zero.2 h1.symm

/-- **Gauss's theorem**: the passages of a plane diagram of a knot satisfy Gauss's condition. -/
theorem isGaussPairing_of_isRealizable (h : D.IsRealizable) : IsGaussPairing D.partner :=
  isGaussPairing_of_isBalanced (isBalanced_of_isRealizable h)

end Published3.GaussDiagramSanity
