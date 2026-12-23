/-
Tests for the Kirby-coloured brackets of a link diagram.
-/
import Canon.Published3.WRT.KirbyBracket
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.Lemmas.Links3.WRT.ColouringSum
import Canon.Lemmas.WRT.BracketTools
import Canon.WRT.LinkSum

/-!
# Tests for the Kirby-coloured brackets

* The brackets `⟨e_i⟩` are the quantum integers with signs, obey the recurrence of the Chebyshev
  polynomials, and are the coefficients of the Kirby colour.
* Values on diagrams without crossings, on the circle with one curl and at small levels.
* At a unit of a ring the bracket is the sum that the surgery formula of the library uses, for the
  blackboard framing; so it is a value of the sum of Reshetikhin and Turaev of the framed link.
* The coloured Jones polynomial with the colour `Ω_r` is the bracket with the colour `ω_r` at
  `A = -q^{1/4}`.
-/

noncomputable section

namespace Published3.WRT

open Polynomial Diagram
open scoped LaurentPolynomial Manifold
open LaurentPolynomial (T T_add T_pow eval₂)

/-- The unit of the multi-bracket over the Laurent polynomials is their variable. -/
theorem unit_eq_laurentVariable :
    (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = _root_.WRT.laurentVariable :=
  Units.ext rfl

/-- The value of a circle at the variable of the Laurent polynomials. -/
theorem circle_laurentVariable :
    -(_root_.WRT.laurentVariable : ℤ[T;T⁻¹]) ^ 2 -
        ((_root_.WRT.laurentVariable⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ^ 2 = -T 2 - T (-2) := by
  simp [_root_.WRT.laurentVariable, T_pow]

/-! ### The brackets of the Chebyshev colours -/

/-- Value. `⟨e_i⟩` is the value of the Chebyshev polynomial `S_i` at the bracket `-A² - A⁻²` of a
circle. -/
theorem colouredUnknot_eq_eval (i : ℕ) :
    colouredUnknot i = (Chebyshev.S ℤ[T;T⁻¹] i).eval (-T 2 - T (-2)) := by
  have h : LinkPoly.roundCircle.numCrossings = 0 := rfl
  rw [colouredUnknot, LinkPoly.multiBracket, unit_eq_laurentVariable,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero _ _ h, circle_laurentVariable,
    Finset.prod_const, Finset.card_univ, PD.card_component_of_numCrossings_eq_zero _ h]
  exact pow_one _

/-- Value. `⟨e_i⟩ = (-1)^i [i+1]`, with `[i+1] = A^{2i} + A^{2i-4} + ⋯ + A^{-2i}`. -/
theorem colouredUnknot_eq_sum (i : ℕ) :
    colouredUnknot i = (-1) ^ i * ∑ j ∈ Finset.range (i + 1), T (2 * (i : ℤ) - 4 * j) := by
  rw [colouredUnknot_eq_eval, ← LinkPoly.aeval_chebyshevS_loop, ← Chebyshev.map_S
    (Int.castRingHom ℤ[T;T⁻¹]), eval_map, aeval_def]
  congr 1

/-- Value. `⟨e_0⟩ = 1`, `⟨e_1⟩ = -A² - A⁻²` and `⟨e_2⟩ = A⁴ + 1 + A⁻⁴`. -/
theorem colouredUnknot_values :
    colouredUnknot 0 = 1 ∧ colouredUnknot 1 = -T 2 - T (-2) ∧
      colouredUnknot 2 = T 4 + 1 + T (-4) := by
  refine ⟨by simp [colouredUnknot_eq_sum], ?_, ?_⟩
  · rw [colouredUnknot_eq_eval]
    simp
  · rw [colouredUnknot_eq_sum]
    simp [Finset.sum_range_succ]

/-- Property. The brackets of the colours obey the recurrence of the Chebyshev polynomials:
`⟨e_{i+2}⟩ = ⟨e_1⟩ ⟨e_{i+1}⟩ - ⟨e_i⟩`. -/
theorem colouredUnknot_add_two (i : ℕ) :
    colouredUnknot (i + 2) = colouredUnknot 1 * colouredUnknot (i + 1) - colouredUnknot i := by
  simp only [colouredUnknot_eq_eval]
  push_cast
  rw [Chebyshev.S_add_two]
  simp

/-- Property. The Kirby colouring `ω_r` is `∑_{i=0}^{r-2} ⟨e_i⟩ e_i`. -/
theorem kirbyColoring_eq_sum (r : ℕ) :
    _root_.WRT.kirbyColoring r =
      ∑ i ∈ Finset.range (r - 1), C (colouredUnknot i) * Chebyshev.S ℤ[T;T⁻¹] i := by
  have h : -(((_root_.WRT.laurentVariable ^ 2 : (ℤ[T;T⁻¹])ˣ)) : ℤ[T;T⁻¹]) -
      (((_root_.WRT.laurentVariable ^ 2)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = -T 2 - T (-2) := by
    simp [_root_.WRT.laurentVariable, T_pow, ← inv_pow]
  rw [_root_.WRT.kirbyColoring, _root_.WRT.kirbyColor, h]
  simp only [colouredUnknot_eq_eval]

/-! ### The bracket with the Kirby colour -/

/-- Property. The bracket is the sum over the colourings `i` of the components by `0, …, r - 2` of
the products `∏_c ⟨e_{i_c}⟩` times the brackets with the colours `e_{i_c}`. -/
theorem kirbyBracket_eq_sum (r : ℕ) (D : PD) :
    kirbyBracket r D = ∑ i ∈ Fintype.piFinset fun _ : D.Component => Finset.range (r - 1),
      (∏ c, colouredUnknot (i c)) *
        LinkPoly.multiBracket D fun c => Chebyshev.S ℤ[T;T⁻¹] (i c) := by
  rw [kirbyBracket, kirbyColoring_eq_sum]
  exact multiBracketAt_sum _ D _ colouredUnknot fun i => Chebyshev.S ℤ[T;T⁻¹] i

/-- Value. On a diagram without crossings, which draws an unlink with framings `0`, the bracket is
`(∑_{i=0}^{r-2} ⟨e_i⟩²)^n`, with `n` the number of components. -/
theorem kirbyBracket_of_numCrossings_eq_zero (r : ℕ) (D : PD) (h : D.numCrossings = 0) :
    kirbyBracket r D =
      (∑ i ∈ Finset.range (r - 1), colouredUnknot i ^ 2) ^ Fintype.card D.Component := by
  rw [kirbyBracket, kirbyColoring_eq_sum, LinkPoly.multiBracket, unit_eq_laurentVariable,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero _ _ h, circle_laurentVariable,
    Finset.prod_const, Finset.card_univ]
  congr 1
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, ← colouredUnknot_eq_eval, sq]

/-- Value. At level two the Kirby colour is `1` and so is the bracket of every diagram. -/
theorem kirbyBracket_two (D : PD) : kirbyBracket 2 D = 1 := by
  have h : _root_.WRT.kirbyColoring 2 = 1 := by
    rw [kirbyColoring_eq_sum]
    simp [colouredUnknot_values.1]
  rw [kirbyBracket, h]
  exact LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one _ D

/-- Value. The circle with one positive curl has the bracket `∑_{i=0}^{r-2} μ_i ⟨e_i⟩²`: the curl
acts on the colour `e_i` by `μ_i = (-1)^i A^{i(i+2)}`, so the bracket depends on the framing. -/
theorem kirbyBracket_kink (r : ℕ) :
    kirbyBracket r (Example.kinkCode true) =
      ∑ i ∈ Finset.range (r - 1), (-1) ^ i * T ((i : ℤ) ^ 2 + 2 * i) * colouredUnknot i ^ 2 := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode true)
  rw [kirbyBracket, kirbyColoring_eq_sum]
  refine (LinkPoly.multiBracketAt_sum_of_unique _ _ _ _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  have h := LinkPoly.multiBracket_kinkCode_chebyshevS_eq true i
  rw [← colouredUnknot_eq_sum, if_pos rfl, LinkPoly.multiBracket] at h
  rw [h]
  ring

/-- Property. The value of the bracket at a unit `A` of a ring is the coloured sum of the surgery
formula of the library, for the diagram with the writhes of its components as framings. -/
theorem eval₂_kirbyBracket {R : Type*} [CommRing R] (A : Rˣ) (r : ℕ) (D : PD)
    (o : D.Orientation) :
    eval₂ (Int.castRingHom R) A (kirbyBracket r D) =
      _root_.WRT.colouredSum A (Finset.range (r - 1)) D o fun c => D.linking o c c := by
  rw [kirbyBracket, LinkPoly.eval₂_multiBracket, _root_.WRT.colouredSum]
  congr 1
  funext c
  rw [sub_self, _root_.WRT.kirbyColoring, _root_.WRT.kirbyColor, _root_.WRT.twistedColor,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Chebyshev.map_S, zpow_zero, Units.val_one, mul_one,
    ← eval₂_hom, ← eval_map, Chebyshev.map_S]
  congr 3
  simp [_root_.WRT.laurentVariable, T_pow, ← inv_pow]

/-- Property. For a framed link of the 3-sphere drawn by the diagram `D` with its blackboard
framing, the value of the bracket at `A` is a value of the sum of Reshetikhin and Turaev of the
link. -/
theorem isLinkSum_kirbyBracket {n r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) (D : PD) (o : D.Orientation)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : D.IsFramedDiagramOfSphere o (fun c => D.linking o c c) L) :
    _root_.WRT.IsLinkSum r A L (eval₂ (Int.castRingHom ℂ) A (kirbyBracket r D)) :=
  ⟨hr, D, o, _, h, eval₂_kirbyBracket A r D o⟩

/-! ### The bracket with the even Kirby colour -/

/-- Property. The even Kirby colouring `ω'_r` is `∑ ⟨e_{2i}⟩ e_{2i}`, and the bracket is the sum
over the colourings of the components by the even colours. -/
theorem evenKirbyBracket_eq_sum (r : ℕ) (D : PD) :
    evenKirbyBracket r D =
      ∑ i ∈ Fintype.piFinset fun _ : D.Component => Finset.range ((r - 1) / 2),
        (∏ c, colouredUnknot (2 * i c)) *
          LinkPoly.multiBracket D fun c => Chebyshev.S ℤ[T;T⁻¹] ((2 * i c : ℕ) : ℤ) := by
  rw [evenKirbyBracket, Export.evenKirbyColouring]
  simp only [← colouredUnknot_eq_eval]
  exact multiBracketAt_sum _ D _ (fun i => colouredUnknot (2 * i))
    fun i => Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)

/-- Value. At level three the even Kirby colour is `1` and so is the bracket of every diagram. -/
theorem evenKirbyBracket_three (D : PD) : evenKirbyBracket 3 D = 1 := by
  have h : Export.evenKirbyColouring 3 = 1 := by simp [Export.evenKirbyColouring]
  rw [evenKirbyBracket, h]
  exact LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one _ D

/-- Value. On a diagram without crossings the bracket is `(∑ ⟨e_{2i}⟩²)^n`, with `n` the number of
components. -/
theorem evenKirbyBracket_of_numCrossings_eq_zero (r : ℕ) (D : PD) (h : D.numCrossings = 0) :
    evenKirbyBracket r D =
      (∑ i ∈ Finset.range ((r - 1) / 2), colouredUnknot (2 * i) ^ 2) ^
        Fintype.card D.Component := by
  rw [evenKirbyBracket, Export.evenKirbyColouring, LinkPoly.multiBracket, unit_eq_laurentVariable,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero _ _ h, circle_laurentVariable,
    Finset.prod_const, Finset.card_univ]
  congr 1
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, ← colouredUnknot_eq_eval, sq]

/-- Value. The circle with one positive curl has the bracket `∑ A^{4i(i+1)} ⟨e_{2i}⟩²`. -/
theorem evenKirbyBracket_kink (r : ℕ) :
    evenKirbyBracket r (Example.kinkCode true) =
      ∑ i ∈ Finset.range ((r - 1) / 2), T (4 * (i : ℤ) * (i + 1)) * colouredUnknot (2 * i) ^ 2 := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode true)
  rw [evenKirbyBracket, Export.evenKirbyColouring]
  simp only [← colouredUnknot_eq_eval]
  refine (LinkPoly.multiBracketAt_sum_of_unique _ _ _ (fun i => colouredUnknot (2 * i)) fun i =>
    Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h := LinkPoly.multiBracket_kinkCode_chebyshevS_eq true (2 * i)
  rw [← colouredUnknot_eq_sum, if_pos rfl, LinkPoly.multiBracket, pow_mul, neg_one_sq, one_pow,
    one_mul] at h
  rw [h, show ((2 * i : ℕ) : ℤ) ^ 2 + 2 * (2 * i : ℕ) = 4 * (i : ℤ) * (i + 1) by push_cast; ring]
  ring

/-! ### The coloured Jones polynomial with the colour `Ω_r` -/

/-- The powers of the variable of the Laurent polynomials. -/
theorem val_laurentVariable_zpow (n : ℤ) :
    ((_root_.WRT.laurentVariable ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [_root_.WRT.laurentVariable, T_pow]
  · rw [zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    simp [_root_.WRT.laurentVariable, T_pow]

/-- Value. The change of variable `A = -q^{1/4}` takes `⟨e_i⟩` to `(-1)^i [i+1]`, with
`[i+1] = ∑_{j=0}^{i} q^{(i-2j)/2}`. -/
theorem eval₂_colouredUnknot (i : ℕ) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-_root_.WRT.laurentVariable) (colouredUnknot i) =
      (-1) ^ i * ∑ j ∈ Finset.range (i + 1), T (2 * (i : ℤ) - 4 * j) := by
  rw [colouredUnknot_eq_sum, map_mul, map_pow, map_neg, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * (i : ℤ) - 4 * j = 2 * (i - 2 * j) by ring, LaurentPolynomial.eval₂_T, zpow_mul,
    Even.neg_zpow (by decide), ← zpow_mul, val_laurentVariable_zpow]

/-- Property. The coloured Jones polynomial `J_D(Ω_r, …, Ω_r)` is the bracket `⟨ω_r, …, ω_r⟩_D` at
`A = -q^{1/4}`. -/
theorem kirbyJones_eq_eval₂ (r : ℕ) (D : PD) :
    kirbyJones r D =
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-_root_.WRT.laurentVariable) (kirbyBracket r D) := by
  rw [kirbyBracket_eq_sum, map_sum, kirbyJones]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := LinkPoly.multiBracketAt_C_mul (-_root_.WRT.laurentVariable) D (fun c => (-1) ^ i c)
    fun c => Chebyshev.S ℤ[T;T⁻¹] (i c)
  simp only [C_pow, C_neg, C_1] at h
  rw [h, map_mul, map_prod, LinkPoly.eval₂_multiBracket]
  simp only [eval₂_colouredUnknot, Chebyshev.map_S, Finset.prod_mul_distrib]
  ring

/-- Value. On a diagram without crossings it is `(∑_{i=0}^{r-2} [i+1]²)^n`, with `n` the number of
components. -/
theorem kirbyJones_of_numCrossings_eq_zero (r : ℕ) (D : PD) (h : D.numCrossings = 0) :
    kirbyJones r D =
      (∑ i ∈ Finset.range (r - 1),
        (∑ j ∈ Finset.range (i + 1), T (2 * (i : ℤ) - 4 * j)) ^ 2) ^ Fintype.card D.Component := by
  rw [kirbyJones_eq_eval₂, kirbyBracket_of_numCrossings_eq_zero r D h, map_pow, map_sum]
  have hs : ∀ i : ℕ, ((-1 : ℤ[T;T⁻¹]) ^ i) ^ 2 = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [map_pow, eval₂_colouredUnknot, mul_pow, hs, one_mul]

/-- Value. The circle with one positive curl has the value `∑_{i=0}^{r-2} q^{i(i+2)/4} [i+1]²`: the
curl acts on `V_i` by `q^{i(i+2)/4}`. -/
theorem kirbyJones_kink (r : ℕ) :
    kirbyJones r (Example.kinkCode true) = ∑ i ∈ Finset.range (r - 1),
      T ((i : ℤ) ^ 2 + 2 * i) * (∑ j ∈ Finset.range (i + 1), T (2 * (i : ℤ) - 4 * j)) ^ 2 := by
  rw [kirbyJones_eq_eval₂, kirbyBracket_kink, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-_root_.WRT.laurentVariable)
      (T ((i : ℤ) ^ 2 + 2 * i)) = (-1) ^ i * T ((i : ℤ) ^ 2 + 2 * i) := by
    rw [LaurentPolynomial.eval₂_T]
    rcases i.even_or_odd with hi | hi
    · rw [Even.neg_zpow (by simp [hi, parity_simps]), val_laurentVariable_zpow, hi.neg_one_pow,
        one_mul]
    · rw [Odd.neg_zpow (by simp [hi, parity_simps]), Units.val_neg, val_laurentVariable_zpow,
        hi.neg_one_pow, neg_one_mul]
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hT, eval₂_colouredUnknot, mul_pow,
    ← mul_assoc ((-1) ^ i), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul,
    mul_comm i, pow_mul, neg_one_sq, one_pow, one_mul]

end Published3.WRT

end
