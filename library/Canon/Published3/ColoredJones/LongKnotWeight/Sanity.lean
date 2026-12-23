/-
Tests for the state sum of a long knot in variable colour.
-/
import Canon.Published3.ColoredJones.LongKnotWeight
import Canon.Published3.ColoredJones.LargeColour.Sanity
import Canon.Published3.QuantumSl2.LinkStateSum.Sanity

/-!
# Tests for `Published3.LargeColour.longKnotWeight`

* `longKnotWeight_two`: for labels `0` and `1` and `x = q²` it is the weight in the state sum of the
  coloured Jones polynomial for the two-dimensional module.
* `sum_longKnotWeight_kink`, `sum_longKnotWeight_kinkNeg`: the first Reidemeister move.
* `longKnotWeight_unknot`, `longKnotWeight_eq_zero`: the straight line, and the labellings with a
  weight that is not zero.
-/

namespace Published3.LargeColour.LongKnotWeightSanity

open Diagram Diagram.Example _root_.QuantumSl2 WeightModuleB

section Two

variable {k : Type*} [Field k]

/-- For the two-dimensional module, `x = q²`, the R-matrix in variable colour is that of the
Kauffman bracket at `q^{1/4}`, up to the framing factor. -/
theorem rMatrix_two (s : kˣ) (a b c d : Fin 2) :
    rMatrix (s ^ 2) (s ^ 4) ((a : ℕ), (b : ℕ)) ((c : ℕ), (d : ℕ)) =
      ((s ^ (-3 : ℤ) : kˣ) : k) * (bracketRMatrix s).1 (a, b) (c, d) := by
  rw [BracketRMatrixSanity.val_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rMatrix, coefficient] <;> field_simp

/-- The same for the inverse matrices. -/
theorem rMatrix_two_inv (s : kˣ) (a b c d : Fin 2) :
    rMatrix (s ^ 2)⁻¹ (s ^ 4)⁻¹ ((b : ℕ), (a : ℕ)) ((d : ℕ), (c : ℕ)) =
      ((s ^ (3 : ℤ) : kˣ) : k) * (bracketRMatrix s)⁻¹.1 (a, b) (c, d) := by
  rw [← inv_pow, ← inv_pow, rMatrix_two, BracketRMatrixSanity.val_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [bracketRMatrix, finProdFinEquiv]

/-- **The coloured Jones state sum.** For `x = q²` and labels `0` and `1` the weight of a labelling
of a downward diagram, whose strands run upwards in the opposite direction, is the weight in the
state sum of the two-dimensional module, up to the framing factor, without the factor of the edge on
which the knot is cut open. -/
theorem longKnotWeight_two (s : kˣ) (X : DownwardDiagram) (e₀ : X.toPD.Edge)
    (ℓ : X.toPD.Edge → Fin 2) :
    longKnotWeight (s ^ 2) (s ^ 4) X.upward (-X.edgeTurns) e₀ (fun e => ℓ e) *
        (((s ^ 2) ^ (X.edgeTurns e₀ * (![1, -1] : Fin 2 → ℤ) (ℓ e₀)) : kˣ) : k) =
      ((s ^ (-3 * X.toPD.writhe X.upward) : kˣ) : k) *
        QuantumSl2.linkStateWeight X (fun _ => stdModule (s ^ 2)) ℓ := by
  let D := X.toPD
  let o : D.Orientation := X.upward
  have h1 : ∀ c, crossingWeight (s ^ 2) (s ^ 4) o c (fun i => (ℓ (D.edgeOf (c, i)) : ℕ)) =
      ((s ^ (-3 * D.sign o c) : kˣ) : k) *
        QuantumSl2.crossingEntry o (fun _ => stdModule (s ^ 2)) c fun i => ℓ (D.edgeOf (c, i)) := by
    intro c
    rw [QuantumSl2.LinkStateSumSanity.crossingEntry_std, crossingWeight, add_assoc _ 1 2]
    rcases D.sign_eq_one_or o c with h | h
    · rw [if_pos h, if_pos h, h]
      exact rMatrix_two s _ _ _ _
    · rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), h]
      exact rMatrix_two_inv s _ _ _ _
  have h2 : ∀ e, (if e = e₀ then 1 else
        pivotalWeight (s ^ 2) (s ^ 4) (-(-X.edgeTurns) e) (ℓ e : ℕ)) *
      (if e = e₀ then (((s ^ 2) ^ (X.edgeTurns e₀ * (![1, -1] : Fin 2 → ℤ) (ℓ e₀)) : kˣ) : k)
        else 1) =
        (((s ^ 2) ^ (X.edgeTurns e * (![1, -1] : Fin 2 → ℤ) (ℓ e)) : kˣ) : k) := by
    intro e
    split_ifs with h
    · rw [one_mul, h]
    · rw [mul_one, pivotalWeight, Pi.neg_apply, neg_neg]
      congr 1
      generalize ℓ e = a
      have h4 : s ^ 4 = (s ^ 2) ^ (2 : ℤ) := by rw [zpow_ofNat, ← pow_mul]
      rw [h4, ← zpow_add, ← zpow_mul, mul_comm]
      congr 2
      fin_cases a <;> rfl
  have h3 : ((s ^ (-3 * D.writhe o) : kˣ) : k) = ∏ c, ((s ^ (-3 * D.sign o c) : kˣ) : k) := by
    rw [PD.writhe, Finset.mul_sum, ← Units.coe_prod]
    exact congrArg _ (map_sum (zmultiplesHom (Additive kˣ) (Additive.ofMul s)) _ _)
  calc _ = (∏ c, crossingWeight (s ^ 2) (s ^ 4) o c fun i => (ℓ (D.edgeOf (c, i)) : ℕ)) *
        ∏ e, (if e = e₀ then 1 else pivotalWeight (s ^ 2) (s ^ 4) (-(-X.edgeTurns) e) (ℓ e : ℕ)) *
          (if e = e₀ then (((s ^ 2) ^ (X.edgeTurns e₀ * (![1, -1] : Fin 2 → ℤ) (ℓ e₀)) : kˣ) : k)
            else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _), ← mul_assoc]
        rfl
    _ = _ := by
        rw [Finset.prod_congr rfl fun c _ => h1 c, Finset.prod_congr rfl fun e _ => h2 e,
          Finset.prod_mul_distrib, mul_assoc]
        exact congrArg (· * _) h3.symm

end Two

section Ring

variable {k : Type*} [CommRing k] (s z : kˣ)

/-- The weight of a positive crossing with the labels `i`, `j` at the lower and `a`, `b` at the
upper ends is the coefficient of `vᵃ ⊗ vᵇ` in `Ř (vⁱ ⊗ vʲ)`. -/
theorem crossingWeight_of_pos {D : PD} (o : D.Orientation) {c : D.Crossing} (hc : D.sign o c = 1)
    {d : ZMod 4} (hd : QuantumSl2.lowerLeft o c = d) (ℓ : ZMod 4 → ℕ) :
    crossingWeight s z o c ℓ = rMatrix s z (ℓ (d + 3), ℓ (d + 2)) (ℓ d, ℓ (d + 1)) := by
  rw [crossingWeight, if_pos hc, hd]

/-- The weight of a negative crossing is an entry of the inverse matrix. -/
theorem crossingWeight_of_neg {D : PD} (o : D.Orientation) {c : D.Crossing} (hc : ¬ D.sign o c = 1)
    {d : ZMod 4} (hd : QuantumSl2.lowerLeft o c = d) (ℓ : ZMod 4 → ℕ) :
    crossingWeight s z o c ℓ = rMatrix s⁻¹ z⁻¹ (ℓ (d + 2), ℓ (d + 3)) (ℓ (d + 1), ℓ d) := by
  rw [crossingWeight, if_neg hc, hd]

/-- The straight line, cut out of a circle without crossings, has the weight `1`. -/
theorem longKnotWeight_unknot (t : unknot.Edge → ℤ) (e₀ : unknot.Edge) (ℓ : unknot.Edge → ℕ) :
    longKnotWeight s z (unlinkOrientation 1 fun _ => true) t e₀ ℓ = 1 := by
  have h : ∀ e e' : unknot.Edge, e = e' := by decide
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun c _ => c.elim0)
    (Finset.prod_eq_one fun e _ => if_pos (h e e₀))).trans (one_mul 1)

/-- **The first Reidemeister move.** A long knot with one positive crossing, drawn as a strand with
a curl that turns once clockwise on its right, acts on every vector `vᵃ` by the scalar `1`. -/
theorem sum_longKnotWeight_kink (t : kink.Edge → ℤ) (ht : t (kink.edgeOf ((0 : Fin 1), 0)) = -1)
    (a : ℕ) : ∑ b ∈ Finset.range (a + 1), longKnotWeight s z kinkOrientation t
      (kink.edgeOf ((0 : Fin 1), 2)) (fun e => if e = kink.edgeOf ((0 : Fin 1), 0) then b else a) =
        1 := by
  rw [← Tests.sum_rMatrix_mul_pivotalWeight s z a]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hu : (Finset.univ : Finset kink.Edge) =
      {kink.edgeOf ((0 : Fin 1), 0), kink.edgeOf ((0 : Fin 1), 2)} := by decide
  have h0 : kink.edgeOf ((0 : Fin 1), 0) ≠ kink.edgeOf ((0 : Fin 1), 2) := by decide
  have h1 : kink.edgeOf ((0 : Fin 1), 1) = kink.edgeOf ((0 : Fin 1), 0) := by decide
  have h3 : kink.edgeOf ((0 : Fin 1), 3) = kink.edgeOf ((0 : Fin 1), 2) := by decide
  rw [longKnotWeight, vertexStateWeight, hu, Finset.prod_pair h0, if_pos rfl, if_neg h0, if_pos rfl,
    mul_one, ht, neg_neg]
  refine congrArg (· * _) ((Fin.prod_univ_one _).trans ?_)
  have hl : QuantumSl2.lowerLeft kinkOrientation (0 : Fin 1) = 3 := by decide
  have hs : kink.sign kinkOrientation (0 : Fin 1) = 1 := by decide
  refine (crossingWeight_of_pos s z _ hs hl _).trans ?_
  change rMatrix s z (if kink.edgeOf ((0 : Fin 1), 2) = _ then b else a,
    if kink.edgeOf ((0 : Fin 1), 1) = _ then b else a)
    (if kink.edgeOf ((0 : Fin 1), 3) = _ then b else a,
      if kink.edgeOf ((0 : Fin 1), 0) = _ then b else a) = _
  rw [h1, h3, if_pos rfl, if_neg h0.symm]

/-- The same for a negative crossing: a strand with a curl that turns once counterclockwise on its
left. -/
theorem sum_longKnotWeight_kinkNeg (t : kinkNeg.Edge → ℤ)
    (ht : t (kinkNeg.edgeOf ((0 : Fin 1), 2)) = 1) (a : ℕ) :
    ∑ b ∈ Finset.range (a + 1), longKnotWeight s z kinkNegOrientation t
      (kinkNeg.edgeOf ((0 : Fin 1), 0))
      (fun e => if e = kinkNeg.edgeOf ((0 : Fin 1), 2) then b else a) = 1 := by
  rw [← Tests.sum_rMatrix_mul_pivotalWeight s⁻¹ z⁻¹ a]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hu : (Finset.univ : Finset kinkNeg.Edge) =
      {kinkNeg.edgeOf ((0 : Fin 1), 2), kinkNeg.edgeOf ((0 : Fin 1), 0)} := by decide
  have h0 : kinkNeg.edgeOf ((0 : Fin 1), 2) ≠ kinkNeg.edgeOf ((0 : Fin 1), 0) := by decide
  have h1 : kinkNeg.edgeOf ((0 : Fin 1), 1) = kinkNeg.edgeOf ((0 : Fin 1), 0) := by decide
  have h3 : kinkNeg.edgeOf ((0 : Fin 1), 3) = kinkNeg.edgeOf ((0 : Fin 1), 2) := by decide
  have hp : pivotalWeight s z (-1) b = pivotalWeight s⁻¹ z⁻¹ 1 b := by
    rw [pivotalWeight, pivotalWeight, zpow_neg_one, zpow_one, mul_inv, inv_zpow]
  rw [longKnotWeight, vertexStateWeight, hu, Finset.prod_pair h0, if_pos rfl, if_neg h0, if_pos rfl,
    mul_one, ht, hp]
  refine congrArg (· * _) ((Fin.prod_univ_one _).trans ?_)
  have hl : QuantumSl2.lowerLeft kinkNegOrientation (0 : Fin 1) = 3 := by decide
  have hs : ¬ kinkNeg.sign kinkNegOrientation (0 : Fin 1) = 1 := by decide
  refine (crossingWeight_of_neg s z _ hs hl _).trans ?_
  change rMatrix s⁻¹ z⁻¹ (if kinkNeg.edgeOf ((0 : Fin 1), 1) = _ then b else a,
    if kinkNeg.edgeOf ((0 : Fin 1), 2) = _ then b else a)
    (if kinkNeg.edgeOf ((0 : Fin 1), 0) = _ then b else a,
      if kinkNeg.edgeOf ((0 : Fin 1), 3) = _ then b else a) = _
  rw [h1, h3, if_pos rfl, if_neg h0.symm]

/-- The weight vanishes unless, at every crossing, the labels of the two arriving strands and those
of the two leaving ones have the same sum. -/
theorem longKnotWeight_eq_zero {D : PD} (o : D.Orientation) (t : D.Edge → ℤ) (e₀ : D.Edge)
    (ℓ : D.Edge → ℕ) {c : D.Crossing}
    (hc : ∑ i with o.out (c, i) = true, ℓ (D.edgeOf (c, i)) ≠
      ∑ i with o.out (c, i) = false, ℓ (D.edgeOf (c, i))) :
    longKnotWeight s z o t e₀ ℓ = 0 := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have hsum : ∀ b, ∑ i with o.out (c, i) = b, ℓ (D.edgeOf (c, i)) =
      (if o.out (c, 0) = b then ℓ (D.edgeOf (c, 0)) else 0) +
        (if o.out (c, 1) = b then ℓ (D.edgeOf (c, 1)) else 0) +
        (if o.out (c, 2) = b then ℓ (D.edgeOf (c, 2)) else 0) +
        (if o.out (c, 3) = b then ℓ (D.edgeOf (c, 3)) else 0) := fun b => by
    rw [Finset.sum_filter]
    exact Fin.sum_univ_four _
  rw [hsum, hsum, h2, h3] at hc
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ c) ?_) _
  have key : ∀ (s z : kˣ) {a b i j : ℕ}, a + b ≠ i + j → rMatrix s z (a, b) (i, j) = 0 :=
    fun s z _ _ _ _ h => Tests.rMatrix_eq_zero s z h
  have e : (1 + 1 : ZMod 4) = 2 ∧ (1 + 2 : ZMod 4) = 3 ∧ (1 + 3 : ZMod 4) = 0 ∧
      (2 + 1 : ZMod 4) = 3 ∧ (2 + 2 : ZMod 4) = 0 ∧ (2 + 3 : ZMod 4) = 1 ∧
      (3 + 1 : ZMod 4) = 0 ∧ (3 + 2 : ZMod 4) = 1 ∧ (3 + 3 : ZMod 4) = 2 := by decide
  cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp [h0, h1, crossingWeight, QuantumSl2.lowerLeft, e] at hc ⊢ <;> split_ifs <;>
    exact key _ _ (by omega)

end Ring

end Published3.LargeColour.LongKnotWeightSanity
