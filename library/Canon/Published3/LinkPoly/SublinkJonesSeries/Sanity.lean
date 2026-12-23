/-
Tests for the coloured Jones polynomial with the colour `P_1` on some components.
-/
import Canon.Published3.LinkPoly.SublinkJonesSeries
import Canon.LinkPoly.MultiColoredJones.Sanity
import Canon.RingTheory.PowerSeries.ExpExpansion.Sanity
import Canon.Lemmas.Links3.LinkPoly.KinkColoredJones
import Mathlib.Tactic

/-!
# Tests for the colour `P_1`

* Without coloured components the value is `1`; the round circle has the value `0`.
* The Jones polynomials of the sublinks are recovered from the values.
* The Hopf link: `[4] - [2]²`, which begins with `3 h² / 2`.
-/

namespace Published3

open Diagram LaurentPolynomial LinkPoly Diagram.StateTable

/-- Without coloured components the value is `1`. -/
theorem sublinkJonesSeries_empty (D : PD) (o : D.Orientation) : sublinkJonesSeries D o ∅ = 1 := by
  simp [sublinkJonesSeries, MultiColoredJonesSanity.multiColoredJones_zero]

/-- A knot has the value `J - [2]` for its Jones polynomial `J`. -/
theorem sublinkJonesSeries_knot (D : PD) (o : D.Orientation) (h : Fintype.card D.Component = 1) :
    sublinkJonesSeries D o Finset.univ = LaurentPolynomial.expExpansion (1 / 4)
      (-multiColoredJones D o (fun _ => 1) - (T 2 + T (-2))) := by
  classical
  obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.1 h
  have hu : (Finset.univ : Finset D.Component) = {k} := by
    ext x
    simp [hk x]
  have h0 : (fun j : D.Component => if j ∈ (∅ : Finset D.Component) then 1 else 0) =
      fun _ => 0 := by
    simp
  have h1 : (fun j : D.Component => if j ∈ ({k} : Finset D.Component) then 1 else 0) =
      fun _ => 1 := by
    funext j
    simp [hk j]
  have hp : ({k} : Finset D.Component).powerset = {∅, {k}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  rw [sublinkJonesSeries, hu, hp, Finset.sum_pair (Finset.singleton_ne_empty k).symm, h0, h1,
    MultiColoredJonesSanity.multiColoredJones_zero]
  congr 1
  simp
  ring

/-- The round circle has the value `0`. -/
theorem sublinkJonesSeries_unknot (o : Example.unknot.Orientation) :
    sublinkJonesSeries Example.unknot o Finset.univ = 0 := by
  rw [sublinkJonesSeries_knot _ _
    (Example.unknot.card_component_of_numCrossings_eq_zero rfl),
    (MultiColoredJonesSanity.multiColoredJones_unknot_values o).1, neg_neg, sub_self, map_zero]

/-- The diagram of the unknot with one crossing has the value `0` as well. -/
theorem sublinkJonesSeries_kink : sublinkJonesSeries (Example.kinkCode true)
    (Example.kinkCodeOrientation true) Finset.univ = 0 := by
  rw [sublinkJonesSeries_knot _ _ (PD.card_component_kinkCode true), multiColoredJones_kinkCode_one,
    neg_neg, sub_self, map_zero]

/-- The value does not depend on the orientation. -/
theorem sublinkJonesSeries_orientation (D : PD) (o o' : D.Orientation) (S : Finset D.Component) :
    sublinkJonesSeries D o S = sublinkJonesSeries D o' S := by
  simp only [sublinkJonesSeries, MultiColoredJonesSanity.multiColoredJones_orientation D o o']

/-- On the Hopf link diagram the Jones polynomial of the sublink with `m ≤ 1` copies of the first
and `n ≤ 1` copies of the second component is the bracket of this sublink. -/
theorem multiColoredJones_hopf (o : Example.hopf.Orientation) {m n : ℕ} (hm : m ≤ 1) (hn : n ≤ 1) :
    multiColoredJones Example.hopf o (CableWitness.hopfCopies m n) =
      kauffmanBracket (Example.hopf.cable (CableWitness.hopfCopies m n)) := by
  have h0 : ∀ k, Example.hopf.linking o k k = 0 := by
    intro k
    have : (Finset.univ.filter fun c => Example.hopf.overComponent c = k ∧
        Example.hopf.underComponent c = k) = ∅ := by
      revert k
      decide +kernel
    rw [PD.linking, this, Finset.sum_empty]
  have h1 : ∀ j ≤ 1, Polynomial.Chebyshev.S ℤ[T;T⁻¹] (j : ℕ) = Polynomial.X ^ j := by
    intro j hj
    interval_cases j <;> simp
  unfold multiColoredJones
  simp only [h0, neg_zero, zpow_zero, Finset.prod_const_one, Units.val_one, one_mul]
  rw [← MultiBracketSanity.multiBracket_monomial]
  congr 1
  funext k
  refine h1 _ ?_
  unfold CableWitness.hopfCopies
  split_ifs <;> assumption

/-- The Hopf link has the value `[4] - [2]²`. -/
theorem sublinkJonesSeries_hopf (o : Example.hopf.Orientation) :
    sublinkJonesSeries Example.hopf o Finset.univ = LaurentPolynomial.expExpansion (1 / 4)
      (T 6 + T 2 + T (-2) + T (-6) - (T 2 + T (-2)) ^ 2) := by
  let a := Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))
  let b := Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))
  have hp : (Finset.univ : Finset Example.hopf.Component).powerset =
      {∅, {a}, {b}, Finset.univ} := by decide +kernel
  have e0 : (fun k => if k ∈ (∅ : Finset Example.hopf.Component) then 1 else 0) = fun _ => 0 := by
    simp
  have ea : (fun k => if k ∈ ({a} : Finset Example.hopf.Component) then 1 else 0) =
      CableWitness.hopfCopies 1 0 := by decide +kernel
  have eb : (fun k => if k ∈ ({b} : Finset Example.hopf.Component) then 1 else 0) =
      CableWitness.hopfCopies 0 1 := by decide +kernel
  have eu : (fun k => if k ∈ (Finset.univ : Finset Example.hopf.Component) then 1 else 0) =
      CableWitness.hopfCopies 1 1 := by decide +kernel
  have va : kauffmanBracket (Example.hopf.cable (CableWitness.hopfCopies 1 0)) = -T 2 - T (-2) := by
    have hl : (Example.hopf.cable (CableWitness.hopfCopies 1 0)).bracketCoeffs = [-1, 0, -1] := by
      decide +kernel
    refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -2) (by decide +kernel) hl).trans ?_
    simp only [laurentOfList]
    norm_num
    ring
  have c1 : (Finset.univ \ ∅ : Finset Example.hopf.Component).card = 2 := by decide +kernel
  have ca : (Finset.univ \ {a} : Finset Example.hopf.Component).card = 1 := by decide +kernel
  have cb : (Finset.univ \ {b} : Finset Example.hopf.Component).card = 1 := by decide +kernel
  have cu : (Finset.univ : Finset Example.hopf.Component).card = 2 := by decide +kernel
  rw [sublinkJonesSeries, hp, Finset.sum_insert (by decide +kernel), Finset.sum_insert
    (by decide +kernel), Finset.sum_insert (by decide +kernel), Finset.sum_singleton, e0, ea, eb,
    eu, MultiColoredJonesSanity.multiColoredJones_zero, multiColoredJones_hopf o le_rfl zero_le_one,
    multiColoredJones_hopf o zero_le_one le_rfl, multiColoredJones_hopf o le_rfl le_rfl, va,
    CableWitness.kauffmanBracket_hopf_cable_zero_one, CableWitness.hopfCopies_one_one,
    CableWitness.kauffmanBracket_hopf_cable_one, c1, ca, cb, cu, Finset.sdiff_self]
  have h1 : (T 2 + T (-2)) * (T 4 + T (-4)) = (T 6 + T 2 + T (-2) + T (-6) : ℤ[T;T⁻¹]) := by
    simp only [mul_add, add_mul, ← T_add]
    norm_num
    ring
  have h2 : (Finset.card (∅ : Finset Example.hopf.Component)) = 0 := rfl
  rw [h2, Finset.card_singleton, Finset.card_singleton]
  refine congrArg _ ?_
  linear_combination h1

/-- For the Hopf link the series begins with `3 h² / 2`. -/
theorem coeff_sublinkJonesSeries_hopf (o : Example.hopf.Orientation) :
    PowerSeries.coeff 0 (sublinkJonesSeries Example.hopf o Finset.univ) = 0 ∧
      PowerSeries.coeff 1 (sublinkJonesSeries Example.hopf o Finset.univ) = 0 ∧
      PowerSeries.coeff 2 (sublinkJonesSeries Example.hopf o Finset.univ) = 3 / 2 := by
  have h : (T 2 + T (-2)) ^ 2 = (T 4 + (T 0 + T 0) + T (-4) : ℤ[T;T⁻¹]) := by
    simp only [sq, mul_add, add_mul, ← T_add]
    norm_num
    ring
  rw [sublinkJonesSeries_hopf, h]
  simp only [map_add, map_sub, coeff_expExpansion_T]
  norm_num [Nat.factorial]

end Published3
