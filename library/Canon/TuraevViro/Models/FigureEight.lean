/-
The state sums of the figure-eight triangulation at the level five.
-/
import Canon.TuraevViro.GluedTetrahedra.Sanity
import Canon.TuraevViro.StateSum
import Canon.Lemmas.TuraevViro.StateSum
import Canon.Lemmas.TuraevViro.OddLevel
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The figure-eight triangulation at the level five

The ideal triangulation of the complement of the figure-eight knot by two tetrahedra has two
edges.  Every face of its two tetrahedra carries one of them twice and the other once, so a
colouring is admissible exactly when the triples `(a, a, b)` and `(a, b, b)` of its two colours
are.  At the level `5` this leaves the two constant colourings `0` and `2`, both with even
colours, and the two state sums of the triangulation, which has no vertices, are both

`1 + ([3] · Tet(2, 2, 2; 2, 2, 2) / Θ(2, 2, 2)²)²`.

Where `[2]`, `[3]` and `[4]` do not vanish this is `1 + (([5] - 1) / ([2] [4]))²`: it is
`124130 / 66049` at `A = 2` in the rational numbers, and `(5 + √5) / 2` when `A² = e^(2πi/5)`.
-/

namespace TuraevViro.FigureEightModel

open GluedTetrahedra GluedTetrahedraSanity

variable {K : Type*} [Field K]

/-- The admissible colourings of the figure-eight triangulation at the level `5` are the constant
colourings `0` and `2`. -/
theorem admissibleColourings_figureEight_five :
    figureEight.admissibleColourings 5 = {fun _ => 0, fun _ => 2} := by
  classical
  ext c
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hadm⟩
    have e12 : figureEight.edge false (TetEdge.mk' 1 2 (by decide)) =
        figureEight.edge false ⟨{0, 2}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e13 : figureEight.edge false (TetEdge.mk' 1 3 (by decide)) =
        figureEight.edge false ⟨{0, 1}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e23 : figureEight.edge false (TetEdge.mk' 2 3 (by decide)) =
        figureEight.edge false ⟨{0, 1}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e02 : figureEight.edge false (TetEdge.mk' 0 2 (by decide)) =
        figureEight.edge false ⟨{0, 2}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e03 : figureEight.edge false (TetEdge.mk' 0 3 (by decide)) =
        figureEight.edge false ⟨{0, 2}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have h0 := hadm (false, 0)
    have h1 := hadm (false, 1)
    rw [sideColours_zero] at h0
    rw [sideColours_one] at h1
    simp only [colour_eq, e12, e13, e23, e02, e03] at h0 h1
    obtain ⟨-, -, -, h0a, h0b, -, hev0, hs0⟩ := h0
    obtain ⟨-, -, -, h1a, h1b, -, hev1, hs1⟩ := h1
    rw [Nat.even_iff] at hev0 hev1
    have hab : (c (figureEight.edge false ⟨{0, 1}, rfl⟩) = 0 ∧
        c (figureEight.edge false ⟨{0, 2}, rfl⟩) = 0) ∨
        (c (figureEight.edge false ⟨{0, 1}, rfl⟩) = 2 ∧
          c (figureEight.edge false ⟨{0, 2}, rfl⟩) = 2) := by
      omega
    have hx : ∀ x : Bool × TetEdge,
        figureEight.edge x.1 x.2 = figureEight.edge false ⟨{0, 1}, rfl⟩ ∨
          figureEight.edge x.1 x.2 = figureEight.edge false ⟨{0, 2}, rfl⟩ := by
      intro x
      by_cases hm : (x.1, x.2.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}),
          (true, {0, 3}), (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4)))
      · exact Or.inl ((edge_figureEight_eq_iff _ _ _ _).2 ⟨fun _ => by decide, fun _ => hm⟩)
      · exact Or.inr ((edge_figureEight_eq_iff _ _ _ _).2
          ⟨fun h => absurd h hm, fun h => absurd h (by decide)⟩)
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      funext e
      induction e using Quot.ind with
      | _ x =>
        show c (figureEight.edge x.1 x.2) = 0
        rcases hx x with h | h
        · rw [h, ha]
        · rw [h, hb]
    · right
      funext e
      induction e using Quot.ind with
      | _ x =>
        show c (figureEight.edge x.1 x.2) = 2
        rcases hx x with h | h
        · rw [h, ha]
        · rw [h, hb]
  · rintro (rfl | rfl)
    · exact ⟨fun _ => by norm_num, fun x => by simp [sideColours, colour, Admissible]⟩
    · exact ⟨fun _ => by norm_num, fun x => by
        simp only [sideColours, colour, Admissible]
        decide⟩

/-- The weight of a constant colouring of the figure-eight triangulation: the square of the
weight of the colour, for the two edges, times the square of the tetrahedral coefficient, for the
two tetrahedra, divided by the fourth power of the trihedral coefficient, for the four faces. -/
theorem kauffmanLinsWeight_figureEight_const (A : Kˣ) (n : ℕ) :
    figureEight.kauffmanLinsWeight A (fun _ => n) =
      ((-1) ^ n * QuantumGroup.qInt (A ^ 2) (n + 1)) ^ 2 * tet A n n n n n n ^ 2 /
        theta A n n n ^ 4 := by
  have hE : Fintype.card figureEight.Edge = 2 := by
    rw [← Nat.card_eq_fintype_card, card_edge_figureEight]
  simp only [kauffmanLinsWeight, colour, sideColours, Finset.prod_const, Finset.card_univ, hE,
    Fintype.card_bool, Fintype.card_fin]

/-- The sum of the weights of the admissible colourings of the figure-eight triangulation at the
level `5`. -/
theorem sum_kauffmanLinsWeight_figureEight_five (A : Kˣ) :
    ∑ c ∈ figureEight.admissibleColourings 5, figureEight.kauffmanLinsWeight A c =
      1 + (QuantumGroup.qInt (A ^ 2) 3 * tet A 2 2 2 2 2 2 / theta A 2 2 2 ^ 2) ^ 2 := by
  have hne : (fun _ : figureEight.Edge => 0) ≠ fun _ => 2 := by
    intro h
    have := congrFun h (figureEight.edge false ⟨{0, 1}, rfl⟩)
    norm_num at this
  rw [admissibleColourings_figureEight_five, Finset.sum_pair hne, kauffmanLinsWeight_zero,
    kauffmanLinsWeight_figureEight_const]
  congr 1
  norm_num
  ring

/-- All admissible colourings of the figure-eight triangulation at the level `5` have even
colours. -/
theorem filter_even_admissibleColourings_figureEight_five :
    ((figureEight.admissibleColourings 5).filter fun c => ∀ e, Even (c e)) =
      figureEight.admissibleColourings 5 := by
  rw [Finset.filter_eq_self, admissibleColourings_figureEight_five]
  intro c hc
  rw [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact fun _ => Even.zero
  · exact fun _ => even_two

/-- The trihedral coefficient of `(2, 2, 2)` is `-[3] [4] / [2]²`. -/
theorem theta_two_two_two (A : Kˣ) :
    theta A 2 2 2 =
      -(QuantumGroup.qInt (A ^ 2) 2 * QuantumGroup.qInt (A ^ 2) 3 *
          QuantumGroup.qInt (A ^ 2) 4) /
        (QuantumGroup.qInt (A ^ 2) 2 * QuantumGroup.qInt (A ^ 2) 2 *
          QuantumGroup.qInt (A ^ 2) 2) := by
  simp [theta, QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt_one]
  norm_num

/-- The tetrahedral coefficient of `(2, 2, 2; 2, 2, 2)` is `([5]! - [4]!) / [2]⁶`. -/
theorem tet_two (A : Kˣ) :
    tet A 2 2 2 2 2 2 =
      (QuantumGroup.qInt (A ^ 2) 2 * QuantumGroup.qInt (A ^ 2) 3 *
            QuantumGroup.qInt (A ^ 2) 4 * QuantumGroup.qInt (A ^ 2) 5 -
          QuantumGroup.qInt (A ^ 2) 2 * QuantumGroup.qInt (A ^ 2) 3 *
            QuantumGroup.qInt (A ^ 2) 4) /
        QuantumGroup.qInt (A ^ 2) 2 ^ 6 := by
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [tet, QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt_one,
    Fin.prod_univ_succ, hI]
  norm_num
  ring_nf

/-- Where `[2]`, `[3]` and `[4]` do not vanish, the sum of the weights of the admissible
colourings of the figure-eight triangulation at the level `5` is
`1 + (([5] - 1) / ([2] [4]))²`. -/
theorem sum_kauffmanLinsWeight_figureEight_five_eq (A : Kˣ)
    (h2 : QuantumGroup.qInt (A ^ 2) 2 ≠ (0 : K)) (h3 : QuantumGroup.qInt (A ^ 2) 3 ≠ (0 : K))
    (h4 : QuantumGroup.qInt (A ^ 2) 4 ≠ (0 : K)) :
    ∑ c ∈ figureEight.admissibleColourings 5, figureEight.kauffmanLinsWeight A c =
      1 + ((QuantumGroup.qInt (A ^ 2) 5 - 1) /
        (QuantumGroup.qInt (A ^ 2) 2 * QuantumGroup.qInt (A ^ 2) 4)) ^ 2 := by
  rw [sum_kauffmanLinsWeight_figureEight_five, theta_two_two_two, tet_two]
  congr 2
  field_simp

/-- At `A = 2` in the rational numbers the quantum integers `[2], …, [5]` are `17/4`, `273/16`,
`4369/64` and `69905/256`. -/
theorem qInt_rat :
    QuantumGroup.qInt (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) 2 = 17 / 4 ∧
      QuantumGroup.qInt (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) 3 = 273 / 16 ∧
      QuantumGroup.qInt (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) 4 = 4369 / 64 ∧
      QuantumGroup.qInt (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) 5 = 69905 / 256 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [QuantumGroup.qInt, Finset.sum_range_succ, Units.val_zpow_eq_zpow_val]
    norm_num

/-- At `A = 2` in the rational numbers the sum of the weights of the admissible colourings of the
figure-eight triangulation at the level `5` is `124130 / 66049`. -/
theorem sum_kauffmanLinsWeight_figureEight_five_rat :
    ∑ c ∈ figureEight.admissibleColourings 5,
      figureEight.kauffmanLinsWeight (Units.mk0 (2 : ℚ) two_ne_zero) c = 124130 / 66049 := by
  obtain ⟨h2, h3, h4, h5⟩ := qInt_rat
  rw [sum_kauffmanLinsWeight_figureEight_five_eq _ (by rw [h2]; norm_num) (by rw [h3]; norm_num)
    (by rw [h4]; norm_num), h2, h4, h5]
  norm_num

/-- When `A² = e^(2πi/5)` the sum of the weights of the admissible colourings of the figure-eight
triangulation at the level `5` is `(5 + √5) / 2`: there `[2] = (√5 - 1) / 2`, `[4] = -1` and
`[5] = 0`. -/
theorem sum_kauffmanLinsWeight_figureEight_five_root {A : ℂˣ}
    (hA : A ^ 2 = QuantumGroup.turaevViroRoot 5) :
    ∑ c ∈ figureEight.admissibleColourings 5, figureEight.kauffmanLinsWeight A c =
      (((5 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have h2 := QuantumGroup.balancedInt_turaevViroRoot_five_two
  have h3 := QuantumGroup.balancedInt_turaevViroRoot_five_three
  have h4 := QuantumGroup.balancedInt_turaevViroRoot_five_four
  have h5 := QuantumGroup.balancedInt_turaevViroRoot_five_five
  rw [QuantumGroup.balancedInt_eq_qInt] at h2 h3 h4 h5
  have hs : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : (Real.sqrt 5 - 1) / 2 ≠ 0 := by
    have : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
    exact this.ne'
  rw [sum_kauffmanLinsWeight_figureEight_five_eq A
    (by rw [hA, h2]; exact Complex.ofReal_ne_zero.2 hr)
    (by rw [hA, h3]; exact Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hr))
    (by rw [hA, h4]; norm_num), hA, h2, h4, h5]
  rw [show (1 : ℂ) + ((0 - 1) / ((((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) * -1)) ^ 2 =
    ((1 + ((0 - 1) / ((Real.sqrt 5 - 1) / 2 * -1)) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  congr 1
  have hd : Real.sqrt 5 - 1 ≠ 0 := by linarith
  field_simp
  nlinarith [hs5]

/-- The square of the unit `e^(πi/5)` of the complex numbers is the unit `e^(2πi/5)`. -/
theorem sq_eq_turaevViroRoot_five {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    A ^ 2 = QuantumGroup.turaevViroRoot 5 := by
  ext
  rw [Units.val_pow_eq_pow_val, hA, ← Complex.exp_nat_mul]
  simp only [QuantumGroup.turaevViroRoot, Units.val_mk0, Complex.expPrimitiveRoot]
  congr 1
  push_cast
  ring

end TuraevViro.FigureEightModel
