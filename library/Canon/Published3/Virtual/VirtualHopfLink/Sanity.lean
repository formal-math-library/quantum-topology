/-
Tests for the virtual Hopf link.
-/
import Canon.Diagram.Linking
import Canon.Published3.Virtual.VirtualHopfLink
import Canon.Virtual.GeneralizedAlexander.Sanity

/-!
# Tests: the virtual Hopf link

* The two circles, the two crossings and the sign.
* The virtual linking numbers `ε` and `0` of the two components in the two orders.
* The arrow polynomials of both signs; the link of sign `-1` has the value of the source.
* One virtual crossing is needed, and a torus is needed to draw the link without one: it is neither
  a classical link nor the link of two circles, and the two signs give two links.
-/

namespace Published3.VirtualHopfLinkSanity

open Virtual Virtual.Witnesses Virtual.ArrowPolynomialSanity Virtual.DiagramMovesSanity Diagram
open LaurentPolynomial

/-! ### Components, crossings and signs -/

/-- The virtual Hopf link has two components, one classical crossing, of the given sign, and one
virtual crossing. -/
theorem counts (ε : ℤˣ) :
    (virtualHopfLink ε).code.numComponentsB = 2 ∧ (virtualHopfLink ε).code.loops = 0 ∧
      (virtualHopfLink ε).numClassical = 1 ∧ (virtualHopfLink ε).numVirtual = 1 ∧
      (virtualHopfLink ε).writhe = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide +kernel

/-- The virtual linking number of the components `J` and `K`: the sum of the signs of the classical
crossings at which `J` passes over `K`. -/
def virtualLinking (X : OrientedDiagram) (J K : X.code.Component) : ℤ :=
  ∑ c : X.ClassicalCrossing,
    if X.code.overComponent c = J ∧ X.code.underComponent c = K then
      X.code.sign X.orientation c else 0

/-- The virtual linking numbers of the two components are `ε` in one order and `0` in the other;
those of the classical Hopf link are equal. -/
theorem virtualLinking_virtualHopfLink (ε : ℤˣ) :
    (∃ J K, J ≠ K ∧ virtualLinking (virtualHopfLink ε) J K = ε ∧
      virtualLinking (virtualHopfLink ε) K J = 0) ∧
      ∀ J K, virtualLinking hopf J K = virtualLinking hopf K J := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide +kernel

/-! ### The arrow polynomial -/

/-- The value of the source, for the negative crossing. -/
theorem arrowPolynomial_neg_one :
    (virtualHopfLink (-1)).arrowPolynomial =
      MvPolynomial.C (-T 3) * (MvPolynomial.C (T (-1)) + MvPolynomial.X 1 * MvPolynomial.C (T 1)) :=
  arrowPolynomial_virtualHopf

/-- For the positive crossing `A` and `A⁻¹` are exchanged. -/
theorem arrowPolynomial_one :
    (virtualHopfLink 1).arrowPolynomial =
      MvPolynomial.C (-T (-3)) *
        (MvPolynomial.C (T 1) + MvPolynomial.X 1 * MvPolynomial.C (T (-1))) := by
  have hs : stateData (virtualHopfLink 1) = {(1, 1, {0}), (-1, 1, {1})} := by decide +kernel
  have hw : (virtualHopfLink 1).writhe = 1 := by decide +kernel
  rw [OrientedDiagram.arrowPolynomial, writheFactor_eq, arrowBracket_eq_stateData, hs, hw,
    zpow_neg_one, inv_negT]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.prod_singleton, loopValue_zero,
    show loopValue 1 = MvPolynomial.X 1 from loopValue_succ 0, pow_zero, mul_one, Nat.reduceSub]
  ring

/-- The variable `K₁` occurs in the arrow polynomial of both signs. -/
theorem one_le_kDegree (ε : ℤˣ) : 1 ≤ kDegree (virtualHopfLink ε).arrowPolynomial := by
  have key (a b c : ℤ) : 1 ≤ kDegree (MvPolynomial.C (-T a) *
      (MvPolynomial.C (T b) + MvPolynomial.X 1 * MvPolynomial.C (T c))) := by
    have hm : Finsupp.single (1 : ℕ+) 1 ∈ (MvPolynomial.C (-T a : ℤ[T;T⁻¹]) *
        (MvPolynomial.C (T b) + MvPolynomial.X (1 : ℕ+) * MvPolynomial.C (T c))).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, zero_add,
        mul_comm (MvPolynomial.X 1), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        if_pos rfl, mul_one]
      exact mul_ne_zero (neg_ne_zero.2 (LaurentPolynomial.isUnit_T a).ne_zero)
        (LaurentPolynomial.isUnit_T c).ne_zero
    have h := Finset.le_sup (f := Finsupp.weight fun n : ℕ+ => (n : ℕ)) hm
    rwa [Finsupp.weight_single] at h
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact arrowPolynomial_one ▸ key (-3) 1 (-1)
  · exact arrowPolynomial_neg_one ▸ key 3 (-1) 1

/-! ### The link is virtual -/

/-- The virtual crossing number of the virtual Hopf link is one, as the source says. -/
theorem virtualCrossingNumber_virtualHopfLink (ε : ℤˣ) :
    (virtualHopfLink ε).virtualCrossingNumber = 1 :=
  le_antisymm
    (((virtualCrossingNumber_spec _).1 _ (.refl _)).trans_eq (counts ε).2.2.2.1)
    ((one_le_kDegree ε).trans
      (kDegree_le_virtualCrossingNumber ((counts ε).1 ▸ Nat.two_pos)))

/-- The virtual Hopf link is not a classical link. -/
theorem not_isClassical_virtualHopfLink (ε : ℤˣ) : ¬ (virtualHopfLink ε).IsClassical := by
  rintro ⟨Y, hY, hc⟩
  have h := one_le_kDegree ε
  rw [(arrowPolynomial_congr hY ((counts ε).1 ▸ Nat.two_pos)).1, kDegree_of_classical Y hc] at h
  exact absurd h (by decide)

/-- The two signs give different links. -/
theorem not_equivalent_signs :
    ¬ (virtualHopfLink 1).Equivalent (virtualHopfLink (-1)) := fun h => by
  have h' := (arrowPolynomial_congr h (by decide +kernel)).1
  rw [arrowPolynomial_one, arrowPolynomial_neg_one] at h'
  have h0 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ[T;T⁻¹])) h'
  simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, zero_mul, add_zero,
    neg_mul, neg_inj, ← LaurentPolynomial.T_add] at h0
  exact absurd ((degree_T (R := ℤ) _).symm.trans ((congrArg degree h0).trans (degree_T _)))
    (by decide)

end Published3.VirtualHopfLinkSanity
