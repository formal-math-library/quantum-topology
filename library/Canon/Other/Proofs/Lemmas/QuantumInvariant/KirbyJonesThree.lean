import Canon.Other.Proofs.Lemmas.Knot.SublinkCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketExponents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyTrefoil
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# The Kirby-coloured invariant with two colours

At a point `a` with `a - a⁻¹ = u`, `u² = -1`, a circle of the bracket is worth `-1`, so on a
planar diagram the bracket sees only linking numbers: with the colour `V₀ + [2] V₁` on every
component the coloured Jones value is the sum over the sublinks `v` of `u ^ (v · A v)`, for the
linking matrix `A` of the diagram.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

variable {a : ℂˣ} {u : ℂ} (hau : (a : ℂ) - (a : ℂ)⁻¹ = u) (hu : u ^ 2 = -1)
include hau hu

/-- At such a point `a² + a⁻² = 1`. -/
theorem sq_add_inv_sq_eq_one : (a : ℂ) ^ 2 + ((a : ℂ)⁻¹) ^ 2 = 1 := by
  rw [← hau] at hu
  linear_combination hu + 2 * mul_inv_cancel₀ a.ne_zero

/-- At such a point a circle is worth `-1`. -/
theorem bracketEval_circleValue_eq_neg_one : bracketEval a circleValue = -1 := by
  have h := sq_add_inv_sq_eq_one hau hu
  rw [bracketEval_circleValue]
  simp only [zpow_neg, zpow_ofNat, inv_pow] at h ⊢
  linear_combination -h

namespace LinkDiagram

open UnorientedDiagram

/-- The bracket of a shaded diagram at such a point is `(-u)^w (-1)^c`, for the writhe `w` and the
number `c` of components. -/
theorem bracketEval_kauffmanBracket_of_shading (E : LinkDiagram) (S : E.Shading) :
    bracketEval a E.kauffmanBracket = (-u) ^ E.writhe * (-1) ^ E.numComponents := by
  have hsgn : ∀ B, (-1 : ℂ) ^ E.stateCircles B = (-1) ^ E.stateCircles ∅ *
      (-1) ^ B.card := fun B => by
    have h := S.two_dvd_stateCircles B
    rw [← pow_add]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  have hterm : ∀ B : Finset (Fin E.numCrossings),
      bracketEval a (T ((E.numCrossings : ℤ) - 2 * B.card) * circleValue ^ E.stateCircles B) =
        (-1) ^ E.stateCircles ∅ *
          ((-(a : ℂ)⁻¹) ^ B.card * (a : ℂ) ^ (E.numCrossings - B.card)) := by
    intro B
    have hle : B.card ≤ E.numCrossings := by simpa using B.card_le_univ
    rw [map_mul, map_pow, bracketEval_circleValue_eq_neg_one hau hu, bracketEval_T, hsgn,
      show (E.numCrossings : ℤ) - 2 * B.card = ((E.numCrossings - B.card : ℕ) : ℤ) +
          -(B.card : ℤ) by
        omega, zpow_add₀ a.ne_zero, zpow_natCast, zpow_neg, zpow_natCast, neg_pow (a : ℂ)⁻¹,
      inv_pow]
    ring
  have hsum : bracketEval a E.kauffmanBracket = (-1) ^ E.stateCircles ∅ * u ^ E.numCrossings := by
    rw [kauffmanBracket, map_sum, sum_congr rfl fun B _ => hterm B, ← mul_sum]
    have := Fintype.sum_pow_mul_eq_add_pow (Fin E.numCrossings) (-(a : ℂ)⁻¹) (a : ℂ)
    rw [Fintype.card_fin] at this
    rw [this, neg_add_eq_sub, hau]
  set N := univ.filter fun c : Fin E.numCrossings => E.isPositive c = false
  have hs := E.even_numSeifertCircles_add
  rw [numSeifertCircles] at hs
  change Even (E.stateCircles N + E.numCrossings + E.numComponents) at hs
  have hN : N.card = E.numNegative := by simp [N, numNegative]
  have h2 := S.two_dvd_stateCircles N
  rw [Nat.even_iff] at hs
  have hpn := E.numPositive_add_numNegative
  have hneg : (-1 : ℂ) ^ E.stateCircles ∅ = (-1) ^ (E.numPositive + E.numComponents) :=
    neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hinv : (-u)⁻¹ = u :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hu)
  rw [hsum, hneg, writhe_eq_sub, sub_eq_add_neg, zpow_add₀ (neg_ne_zero.2 hu0), zpow_natCast,
    ← inv_zpow', hinv, zpow_natCast, ← hpn, pow_add, pow_add, neg_pow u E.numPositive]
  ring

/-- The colours `1` and `2` weigh `1` at such a point. -/
theorem bracketEval_bracketQInt_eq_one (i : Fin 2) :
    bracketEval a (bracketQInt ((i : ℕ) + 1)) = 1 := by
  fin_cases i
  · simp [bracketQInt, qInt, qNat]
  · have h := sq_add_inv_sq_eq_one hau hu
    norm_num [bracketQInt, qInt, qNat, Finset.sum_range_succ]
    simp only [bracketEval_T, zpow_ofNat, inv_pow] at h ⊢
    linear_combination h

variable (D : LinkDiagram)

omit hau hu in
/-- With at most one parallel on each component the coloured bracket is the bracket of the cable. -/
theorem coloredBracket_of_le_one {j : D.Component → ℕ} (hj : ∀ i, j i ≤ 1) :
    D.coloredBracket (fun i => (j i : ℤ)) = (D.cable j).kauffmanBracket := by
  classical
  have hS : ∀ i, Polynomial.Chebyshev.S ℤ (j i) = Polynomial.X ^ (j i) := fun i => by
    obtain h | h : j i = 0 ∨ j i = 1 := by have := hj i; omega
    all_goals simp [h]
  have hsupp : ∀ i, (Polynomial.Chebyshev.S ℤ (j i)).support = {j i} := fun i => by
    rw [hS, Polynomial.support_X_pow _]
  rw [coloredBracket, decoratedBracket]
  simp only [hsupp]
  simp only [Fintype.piFinset_singleton, sum_singleton, hS, Polynomial.coeff_X_pow_self,
    prod_const_one, map_one, one_mul]

/-- With every component of colour `1` or `2` the framed coloured Jones function at such a point
is `u` to the sum over the crossings of the sign times `v v'`, for the components of its two
strands, `v` the indicator of the colour `2`. -/
theorem bracketEval_framedColoredJones_three (hD : D.IsPlanar) (v : D.Component → Fin 2) :
    bracketEval a (D.framedColoredJones fun i => (v i : ℕ) + 1) =
      u ^ (∑ c, D.sign c *
        (((v (D.componentAt (c, false)) : ℕ) * v (D.componentAt (c, true)) : ℕ) : ℤ)) := by
  classical
  set j : D.Component → ℕ := fun i => (v i : ℕ) with hjdef
  have hj : ∀ i, j i ≤ 1 := fun i => Nat.le_of_lt_succ (v i).isLt
  obtain ⟨S⟩ := D.nonempty_shading_cable hj hD
  rw [framedColoredJones, map_mul]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [D.coloredBracket_of_le_one hj, bracketEval_kauffmanBracket_of_shading hau hu _ S,
    D.numComponents_cable_of_le_one hj, writhe_cable_eq_sum]
  set W : ℤ := ∑ c, D.sign c * ((j (D.componentAt (c, false)) * j
      (D.componentAt (c, true)) : ℕ) : ℤ)
    with hW
  have hC : ∀ n : ℤ, bracketEval a (LaurentPolynomial.C n) = (n : ℂ) := fun n => by
    simp [bracketEval]
  rw [hC]
  have hpar : (W : ZMod 2) = ((∑ i, (j i : ℤ) * D.selfWrithe i : ℤ) : ZMod 2) := by
    have hs1 : ∀ c, (D.sign c : ZMod 2) = 1 := fun c => by
      unfold sign; split_ifs <;> decide
    let f := Fintype.equivFin D.Component
    let g : Fin D.numCrossings × Bool → ZMod 2 := fun w =>
      if f (D.componentAt w) < f (D.componentAt (w.1, !w.2)) then
        (j (D.componentAt w) : ZMod 2) * j (D.componentAt (w.1, !w.2)) else 0
    have hg : ∑ w, g w = 0 := by
      rw [show ∑ w, g w = ∑ i, ∑ w : Fin D.numCrossings × Bool,
          (if D.componentAt w = i then (j i : ZMod 2) else 0) *
            (if f i < f (D.componentAt (w.1, !w.2)) then
              (j (D.componentAt (w.1, !w.2)) : ZMod 2) else 0) from by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_eq_single (D.componentAt w) fun x hx => by rw [if_neg hx.symm, zero_mul],
          if_pos rfl]
        simp only [g, mul_ite, mul_zero]]
      exact sum_eq_zero fun i _ => D.sum_componentAt_mul_eq_zero hD
        (fun k => if k = i then (j i : ZMod 2) else 0) fun k => if f i < f k then
            (j k : ZMod 2) else 0
    rw [Fintype.sum_prod_type] at hg
    simp only [Fintype.sum_bool] at hg
    have hsw : ((∑ i, (j i : ℤ) * D.selfWrithe i : ℤ) : ZMod 2) =
        ∑ c, if D.componentAt (c, false) = D.componentAt (c, true) then
          (j (D.componentAt (c, false)) : ZMod 2) else 0 := by
      simp only [selfWrithe, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum,
        sum_filter, apply_ite (Int.cast : ℤ → ZMod 2), Int.cast_zero, hs1, mul_ite,
            mul_one, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : D.componentAt (c, false) = D.componentAt (c, true)
      · rw [if_pos h, sum_eq_single (D.componentAt (c, false))]
        · simp [h]
        · exact fun i _ hi => if_neg fun h' => hi h'.1.symm
        · simp
      · rw [if_neg h]
        exact sum_eq_zero fun i _ => if_neg fun h' => h (h'.1.trans h'.2.symm)
    rw [hW, hsw]
    refine Eq.trans ?_ (add_zero _)
    conv_rhs => arg 2; rw [← hg]
    rw [← sum_add_distrib]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hs1, one_mul]
    refine sum_congr rfl fun c _ => ?_
    simp only [g, Bool.not_true, Bool.not_false]
    rcases lt_trichotomy (f (D.componentAt (c, false))) (f (D.componentAt (c, true))) with h | h | h
    · rw [if_neg (fun h' => h.ne (congrArg f h')), if_neg h.not_gt, if_pos h]; ring
    · have h' := f.injective h
      rw [if_pos h', if_neg h.not_gt, if_neg h.not_lt, h', add_zero, add_zero]
      have := hj (D.componentAt (c, true))
      obtain e | e : j (D.componentAt (c, true)) = 0 ∨ j (D.componentAt (c, true)) = 1 := by omega
      all_goals simp [e]
    · rw [if_neg (fun h' => h.ne' (congrArg f h')), if_pos h, if_neg h.not_gt]; ring
  have hpow : ∀ (s : Finset D.Component) (m : D.Component → ℤ),
      ((∏ i ∈ s, ((m i).negOnePow : ℤ) : ℤ) : ℂ) = (-1 : ℂ) ^ (∑ i ∈ s, m i) := fun s m => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, Int.cast_mul, ih, zpow_add₀ (by norm_num),
        Int.cast_negOnePow]
  rw [hpow]
  simp only [hjdef] at hpar ⊢
  have e : (-u) ^ W = (-1 : ℂ) ^ W * u ^ W := by rw [← mul_zpow, neg_one_mul]
  rw [e, ← zpow_natCast (-1 : ℂ) (∑ i, (v i : ℕ))]
  calc _ = ((-1 : ℂ) ^ (∑ i, ((v i : ℕ) : ℤ) * (D.selfWrithe i + 1)) * (-1) ^ W *
        (-1) ^ ((∑ i, (v i : ℕ) : ℕ) : ℤ)) * u ^ W := by ring
    _ = u ^ W := ?_
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    Even.neg_one_zpow, one_mul]
  rw [even_iff_two_dvd]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  push_cast at hpar ⊢
  simp only [mul_add, sum_add_distrib, mul_one]
  rw [hpar]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- The value with every component coloured by `V₀ + [2] V₁` at such a point: the sum over the
sublinks, given by their indicators `v`, of `u` to the sum over the crossings of the sign times
`v v'`, for the components of its two strands; that exponent is `v · A v`. -/
theorem bracketEval_kirbyJones_three (hD : D.IsPlanar) :
    bracketEval a (D.kirbyJones 3) = ∑ v : D.Component → Fin 2,
      u ^ (∑ c, D.sign c *
        (((v (D.componentAt (c, false)) : ℕ) * v (D.componentAt (c, true)) : ℕ) : ℤ)) := by
  rw [kirbyJones, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_mul, map_prod, prod_congr rfl fun i _ => bracketEval_bracketQInt_eq_one hau hu (v i),
    prod_const_one, one_mul]
  exact bracketEval_framedColoredJones_three hau hu D hD v

end LinkDiagram

end Canon

end
