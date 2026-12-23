import Canon.Topology.Knot.ColoredJones.Murakami
import Canon.Lemmas.ColoredJones.MurakamiPolynomial
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.ColoredJones.FigureEightSum
import Mathlib.Tactic

/-!
# Tests for the coloured Jones polynomial from the R-matrix

The iterated partial trace is the trace of a matrix.  The
polynomial is `1` on the unknot for every colour and does not change under a kink; for the
colour `2` it is the Jones polynomial of the trefoil, of its mirror image and of the Hopf link;
it is `0` for the colour `0` and `1` for the colour `1`.  Its values at complex numbers are
computed for the trefoil, at a pole included.  For every colour it is the value at `T = r⁻¹` of
the Laurent polynomial `ColoredJones.normalized` of the braiding operators of Garoufalidis and
Lê, hence a Laurent polynomial in `r` that does not depend on the braid; this gives the trefoil
for the colour `3` and the figure-eight knot for all colours.
-/

namespace ColoredJones.Murakami

/-- The unit `r` of `ℚ(r)`: the indeterminate, which stands for `q^{1/4}`. -/
noncomputable abbrev unitX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

section PartialTraces

variable {K : Type*} [Field K] {N : ℕ}

/-- The iterated partial trace over all the tensor factors is the trace of the matrix. -/
theorem murakamiPartialTraces_eq_trace (n : ℕ) (A : Matrix (Fin n → Fin N) (Fin n → Fin N) K) :
    murakamiPartialTraces n A = A.trace :=
  _root_.ColoredJones.murakamiPartialTraces_eq_trace n A

/-- On one tensor factor the partial trace is the ordinary trace of a matrix on the space. -/
theorem murakamiPartialTraces_one (A : Matrix (Fin 1 → Fin N) (Fin 1 → Fin N) K) :
    murakamiPartialTraces 1 A = ∑ j : Fin N, A ![j] ![j] := by
  rw [murakamiPartialTraces_eq_trace, Matrix.trace]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun x => by
    have : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [Matrix.diag_apply]
    conv_lhs => rw [this]
    rfl

/-- On two tensor factors the value is the double sum of the diagonal entries. -/
theorem murakamiPartialTraces_two (A : Matrix (Fin 2 → Fin N) (Fin 2 → Fin N) K) :
    murakamiPartialTraces 2 A = ∑ a : Fin N, ∑ b : Fin N, A ![a, b] ![a, b] := by
  rw [murakamiPartialTraces_eq_trace, Matrix.trace, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin N)) _ _ fun x => by
    have : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [Matrix.diag_apply]
    conv_lhs => rw [this]
    rfl

/-- The identity of the `n`-th tensor power of a space of dimension `N` has the value `N ^ n`,
the dimension of the tensor power. -/
theorem murakamiPartialTraces_one_matrix (n : ℕ) :
    murakamiPartialTraces n (1 : Matrix (Fin n → Fin N) (Fin n → Fin N) K) = (N : K) ^ n := by
  rw [murakamiPartialTraces_eq_trace, Matrix.trace_one]
  simp

/-- The iterated partial trace is additive. -/
theorem murakamiPartialTraces_add (n : ℕ) (A B : Matrix (Fin n → Fin N) (Fin n → Fin N) K) :
    murakamiPartialTraces n (A + B) = murakamiPartialTraces n A + murakamiPartialTraces n B := by
  simp only [murakamiPartialTraces_eq_trace, Matrix.trace_add]

/-- The iterated partial trace commutes with multiplication by a scalar. -/
theorem murakamiPartialTraces_smul (n : ℕ) (c : K) (A : Matrix (Fin n → Fin N) (Fin n → Fin N) K) :
    murakamiPartialTraces n (c • A) = c * murakamiPartialTraces n A := by
  simp only [murakamiPartialTraces_eq_trace, Matrix.trace_smul, smul_eq_mul]

/-- The iterated partial trace of a product does not depend on the order of the factors. -/
theorem murakamiPartialTraces_mul_comm (n : ℕ) (A B : Matrix (Fin n → Fin N) (Fin n → Fin N) K) :
    murakamiPartialTraces n (A * B) = murakamiPartialTraces n (B * A) := by
  simp only [murakamiPartialTraces_eq_trace, Matrix.trace_mul_comm A B]

/-- A matrix unit off the diagonal has the value `0`, one on the diagonal the value `1`: the
iterated partial trace is not the sum of all entries. -/
theorem murakamiPartialTraces_single (n : ℕ) (x y : Fin n → Fin N) :
    murakamiPartialTraces n (Matrix.single x y (1 : K)) = if x = y then 1 else 0 := by
  rw [murakamiPartialTraces_eq_trace]
  by_cases h : x = y
  · subst h; simp
  · simp [Matrix.trace_single_eq_of_ne _ _ _ h, h]

/-- A value on two factors of a space of dimension `2`: the matrix with the diagonal entries
`x₀ + 2 x₁` at `e_{x₀} ⊗ e_{x₁}` and all other entries `7` has the value `0 + 1 + 2 + 3 = 6`. -/
theorem murakamiPartialTraces_example :
    murakamiPartialTraces 2 (Matrix.of fun x y : Fin 2 → Fin 2 =>
      if x = y then ((x 0 : ℕ) : ℚ) + 2 * ((x 1 : ℕ) : ℚ) else 7) = 6 := by
  rw [murakamiPartialTraces_two]
  simp [Fin.sum_univ_two]
  norm_num

end PartialTraces

section Brackets

variable {K : Type*} [Field K]

/-- `{0} = 0`, `{m}` changes its sign with `m`, and `{0}! = 1`, `{1}! = {1}`, `{2}! = {1} {2}`. -/
theorem murakamiBracket_values (r : Kˣ) (m : ℤ) :
    murakamiBracket r 0 = 0 ∧ murakamiBracket r (-m) = -murakamiBracket r m ∧
      murakamiBracketFactorial r 0 = 1 ∧ murakamiBracketFactorial r 1 = murakamiBracket r 1 ∧
      murakamiBracketFactorial r 2 = murakamiBracket r 1 * murakamiBracket r 2 := by
  refine ⟨by simp [murakamiBracket], by simp [murakamiBracket], by simp [murakamiBracketFactorial],
    by simp [murakamiBracketFactorial], ?_⟩
  simp [murakamiBracketFactorial, Finset.prod_range_succ]

/-- At `r = 2`, that is `q = 16`, the element `{1} = q^{1/2} - q^{-1/2}` is `4 - 1/4`. -/
theorem murakamiBracket_two : murakamiBracket (Units.mk0 (2 : ℚ) two_ne_zero) 1 = 15 / 4 := by
  simp [murakamiBracket]
  norm_num

/-- In `ℚ(r)` the element `{m}` is not zero for `m ≥ 1`. -/
theorem murakamiBracket_unitX_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    murakamiBracket unitX (m : ℤ) ≠ 0 :=
  murakamiBracket_X_ne_zero m hm

/-- In `ℚ(r)` the element `{m}!` is not zero. -/
theorem murakamiBracketFactorial_unitX_ne_zero (m : ℕ) : murakamiBracketFactorial unitX m ≠ 0 := by
  rw [murakamiBracketFactorial, Finset.prod_ne_zero_iff]
  intro j _
  exact_mod_cast murakamiBracket_unitX_ne_zero (j + 1) (by omega)

end Brackets

section RMatrix

/-- The R-matrix for `N = 2`, at the indeterminate: the entry with indices `a b c d` of the
table is the coefficient of `e_a ⊗ e_b` in the image of `e_c ⊗ e_d`.  In the basis `e₀ ⊗ e₀`,
`e₀ ⊗ e₁`, `e₁ ⊗ e₀`, `e₁ ⊗ e₁` the matrix has the rows `(r, 0, 0, 0)`, `(0, r - r⁻³, r⁻¹, 0)`,
`(0, r⁻¹, 0, 0)` and `(0, 0, 0, r)`. -/
theorem murakamiRMatrix_two (a b c d : Fin 2) :
    murakamiRMatrix unitX 2 (a, b) (c, d) =
      ![![![![RatFunc.X, 0], ![0, 0]],
          ![![0, RatFunc.X - RatFunc.X⁻¹ ^ 3], ![RatFunc.X⁻¹, 0]]],
        ![![![0, RatFunc.X⁻¹], ![0, 0]], ![![0, 0], ![0, RatFunc.X]]]] a b c d := by
  have hB : murakamiBracket unitX 1 ≠ 0 := by
    exact_mod_cast murakamiBracket_unitX_ne_zero 1 le_rfl
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [murakamiRMatrix, murakamiBracketFactorial, hB]
  simp [murakamiBracket]
  field_simp

/-- The inverse of the R-matrix for `N = 2`, at the indeterminate, with the same convention for
the indices: in the basis `e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`, `e₁ ⊗ e₁` it has the rows
`(r⁻¹, 0, 0, 0)`, `(0, 0, r, 0)`, `(0, r, r⁻¹ - r³, 0)` and `(0, 0, 0, r⁻¹)`. -/
theorem murakamiRMatrix_two_inv (a b c d : Fin 2) :
    (murakamiRMatrix unitX 2)⁻¹ (a, b) (c, d) =
      ![![![![RatFunc.X⁻¹, 0], ![0, 0]], ![![0, 0], ![RatFunc.X, 0]]],
        ![![![0, RatFunc.X], ![RatFunc.X⁻¹ - RatFunc.X ^ 3, 0]],
          ![![0, 0], ![0, RatFunc.X⁻¹]]]] a b c d := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h : murakamiRMatrix unitX 2 * Matrix.of (fun p s : Fin 2 × Fin 2 =>
      (![![![![RatFunc.X⁻¹, 0], ![0, 0]], ![![0, 0], ![RatFunc.X, 0]]],
        ![![![0, RatFunc.X], ![RatFunc.X⁻¹ - RatFunc.X ^ 3, 0]],
          ![![0, 0], ![0, RatFunc.X⁻¹]]]] : Fin 2 → Fin 2 → Fin 2 → Fin 2 → RatFunc ℚ)
        p.1 p.2 s.1 s.2) = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, murakamiRMatrix_two, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
    all_goals field_simp
    ring
  rw [Matrix.inv_eq_right_inv h, Matrix.of_apply]

/-- The R-matrix for `N = 2` is not the exchange of the two factors, and it is not its own
inverse: the coefficient of `e₀ ⊗ e₁` in the image of `e₀ ⊗ e₁` is `r - r⁻³`, and it is `0` for
the inverse. -/
theorem murakamiRMatrix_two_ne :
    murakamiRMatrix unitX 2 (0, 1) (0, 1) ≠ 0 ∧ (murakamiRMatrix unitX 2)⁻¹ (0, 1) (0, 1) = 0 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨?_, by rw [murakamiRMatrix_two_inv]; rfl⟩
  rw [murakamiRMatrix_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  intro h
  have h4 : (RatFunc.X : RatFunc ℚ) ^ 4 = 1 := by
    field_simp at h
    linear_combination h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h4
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective (K := ℚ) h4)
  simp at this

end RMatrix

section Mu

variable {K : Type*} [Field K]

/-- The matrix `μ` is diagonal with the entries `q^{(2i-N+1)/2}`: for `N = 2` they are
`q^{-1/2} = r⁻²` and `q^{1/2} = r²`, and for `N = 3` they are `q⁻¹ = r⁻⁴`, `1` and `q = r⁴`. -/
theorem murakamiMu_values (r : Kˣ) :
    murakamiMu r 2 = !![((r⁻¹ ^ 2 : Kˣ) : K), 0; 0, ((r ^ 2 : Kˣ) : K)] ∧
      murakamiMu r 3 = !![((r⁻¹ ^ 4 : Kˣ) : K), 0, 0; 0, 1, 0; 0, 0, ((r ^ 4 : Kˣ) : K)] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [murakamiMu]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [murakamiMu]

/-- The tensor power of `μ` is the diagonal matrix whose entry at `e_{x 0} ⊗ ⋯ ⊗ e_{x (n-1)}` is
the product of the entries `r^{2(2 x_t - N + 1)}` of `μ`. -/
theorem murakamiMu_tensorPower (r : Kˣ) (N n : ℕ) :
    (Matrix.of fun x y : Fin n → Fin N => ∏ t : Fin n, murakamiMu r N (x t) (y t)) =
      Matrix.diagonal fun x =>
        ∏ t : Fin n, ((r ^ (2 * (2 * ((x t : ℕ) : ℤ) - (N : ℤ) + 1)) : Kˣ) : K) :=
  _root_.ColoredJones.murakamiMu_tensorPower r N n

end Mu

section WordMatrix

variable {K : Type*} [Field K]

/-- The empty word acts by the identity. -/
theorem murakamiWordMatrix_nil (r : Kˣ) (N n : ℕ) : murakamiWordMatrix r N n [] = 1 := by
  simp [murakamiWordMatrix]

/-- A product of two words acts by the product of their matrices. -/
theorem murakamiWordMatrix_append (r : Kˣ) (N n : ℕ) (w w' : List (Fin (n - 1) × Bool)) :
    murakamiWordMatrix r N n (w ++ w') =
      murakamiWordMatrix r N n w * murakamiWordMatrix r N n w' := by
  simp [murakamiWordMatrix]

/-- On two strands a generator acts by the R-matrix and its inverse by the inverse matrix, on
the only pair of tensor factors. -/
theorem murakamiWordMatrix_two_singleton (r : Kˣ) (N : ℕ) (b : Bool) :
    murakamiWordMatrix r N 2 [(0, b)] =
      Matrix.of fun x y : Fin 2 → Fin N =>
        (if b then murakamiRMatrix r N else (murakamiRMatrix r N)⁻¹) (x 0, x 1) (y 0, y 1) := by
  rw [murakamiWordMatrix, List.map_singleton, List.prod_singleton]
  ext x y
  simp only [Matrix.of_apply]
  rw [if_pos]
  · rfl
  · intro t h1 h2; fin_cases t <;> simp_all

end WordMatrix

section Polynomial

/-- A sum over the maps `Fin 2 → Fin N` is a double sum over their two values. -/
theorem sum_fin_two_arrow {M : Type*} [AddCommMonoid M] {N : ℕ} (f : (Fin 2 → Fin N) → M) :
    ∑ x, f x = ∑ a, ∑ b, f ![a, b] := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin N)) _ _ fun x =>
    congrArg f (by ext i; fin_cases i <;> rfl)

/-- The colour `0`: the polynomial `J_0` is `0` for every braid word. -/
theorem coloredJonesPolynomial_zero (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    coloredJonesPolynomial 0 n w = 0 := by
  simp [coloredJonesPolynomial, murakamiBracket]

/-- **The unknot has the value `1`** for every colour `N ≥ 1`: for the empty word on one strand
the invariant of the braid is the trace `∑_i q^{(2i-N+1)/2} = {N}/{1}` of `μ`. -/
theorem coloredJonesPolynomial_unknot (N : ℕ) (hN : 1 ≤ N) : coloredJonesPolynomial N 1 [] = 1 := by
  have hB := murakamiBracket_unitX_ne_zero N hN
  have key : ∀ j : ℕ, ((unitX ^ (2 * (2 * (j : ℤ) - (N : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      murakamiBracket unitX 1 =
        ((unitX ^ (4 * ((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((unitX ^ (4 * (j : ℤ) - 2 * (N : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    intro j
    rw [murakamiBracket, mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 3 <;> push_cast <;> ring
  rw [coloredJonesPolynomial, murakamiWordMatrix_nil, Matrix.one_mul, murakamiMu_tensorPower,
    murakamiPartialTraces_one]
  simp only [List.map_nil, List.sum_nil, neg_zero, zpow_zero, one_mul,
    Matrix.diagonal_apply_eq, Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [← mul_div_assoc, div_eq_one_iff_eq hB, Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      ((unitX ^ (2 * (2 * (j : ℤ) - (N : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        murakamiBracket unitX 1) N]
  simp only [key]
  rw [Finset.sum_range_sub (fun j : ℕ =>
    ((unitX ^ (4 * (j : ℤ) - 2 * (N : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) N, murakamiBracket]
  congr 3 <;> push_cast <;> ring

/-- For the colour `1` the R-matrix is the identity of a space of dimension one, and every braid
word acts by the identity. -/
theorem murakamiWordMatrix_one {K : Type*} [Field K] (r : Kˣ) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) : murakamiWordMatrix r 1 n w = 1 := by
  have hR : murakamiRMatrix r 1 = 1 := by
    ext p s
    obtain rfl : p = s := Subsingleton.elim _ _
    simp [murakamiRMatrix, murakamiBracketFactorial]
  rw [murakamiWordMatrix]
  refine List.prod_eq_one fun M hM => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hM
  ext x y
  obtain rfl : x = y := Subsingleton.elim _ _
  rw [Matrix.of_apply, if_pos (fun _ _ _ => rfl), hR]
  cases c.2 <;> simp

/-- **The colour `1`**: the polynomial `J_1` is `1` for every braid word. -/
theorem coloredJonesPolynomial_one (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    coloredJonesPolynomial 1 n w = 1 := by
  have hB : murakamiBracket unitX 1 ≠ 0 := by
    exact_mod_cast murakamiBracket_unitX_ne_zero 1 le_rfl
  rw [coloredJonesPolynomial, murakamiWordMatrix_one, Matrix.one_mul, murakamiMu_tensorPower]
  have hμ : (Matrix.diagonal fun x : Fin n → Fin 1 =>
      ∏ t : Fin n, ((unitX ^ (2 * (2 * ((x t : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + 1)) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext x
    refine Finset.prod_eq_one fun t _ => ?_
    simp [Subsingleton.elim (x t) 0]
  rw [hμ, murakamiPartialTraces_one_matrix]
  simp [div_self hB]

end Polynomial

section TwoStrands

/-- The polynomial `J_2` of a word on two strands, from the diagonal entries of its matrix: the
product with `{2}` of the polynomial is the product of `{1}`, of the power `r^{-3e}` for the
exponent sum `e` and of the sum of the entries at `e_a ⊗ e_b` times `r^{2(2a-1)} r^{2(2b-1)}`. -/
theorem coloredJonesPolynomial_two_mul (w : List (Fin (2 - 1) × Bool)) :
    coloredJonesPolynomial 2 2 w * murakamiBracket unitX 2 =
      ((unitX ^ (3 : ℤ)) ^ (-(w.map fun c => if c.2 then (1 : ℤ) else -1).sum) : (RatFunc ℚ)ˣ) *
        (∑ a : Fin 2, ∑ b : Fin 2, murakamiWordMatrix unitX 2 2 w ![a, b] ![a, b] *
          (((unitX ^ (2 * (2 * ((a : ℕ) : ℤ) - 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
            ((unitX ^ (2 * (2 * ((b : ℕ) : ℤ) - 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) *
        murakamiBracket unitX 1 := by
  have h2 : murakamiBracket unitX ((2 : ℕ) : ℤ) ≠ 0 := murakamiBracket_unitX_ne_zero 2 (by norm_num)
  rw [coloredJonesPolynomial, murakamiMu_tensorPower, murakamiPartialTraces_two]
  simp only [Matrix.mul_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast at h2 ⊢
  rw [mul_div_assoc', div_mul_cancel₀ _ h2]
  norm_num

/-- **The trefoil.**  For the word `σ₁³` on two strands, whose closure is a trefoil knot, the
polynomial `J_2` is `q⁻¹ + q⁻³ - q⁻⁴`, that is `r⁻⁴ + r⁻¹² - r⁻¹⁶`: the Jones polynomial of the
knot in the variable `q⁻¹`. -/
theorem coloredJonesPolynomial_trefoil :
    coloredJonesPolynomial 2 2 [(0, true), (0, true), (0, true)] =
      (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) + RatFunc.X ^ (-12 : ℤ) - RatFunc.X ^ (-16 : ℤ) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : murakamiBracket unitX ((2 : ℕ) : ℤ) ≠ 0 := murakamiBracket_unitX_ne_zero 2 (by norm_num)
  push_cast at h2
  rw [← mul_left_inj' h2, coloredJonesPolynomial_two_mul,
    show ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
      [(0, true)] ++ [(0, true)] ++ [(0, true)] from rfl,
    murakamiWordMatrix_append, murakamiWordMatrix_append, murakamiWordMatrix_two_singleton]
  norm_num [Matrix.mul_apply, sum_fin_two_arrow, Fin.sum_univ_two, murakamiRMatrix_two,
    murakamiBracket, zpow_neg]
  field_simp
  ring

/-- The mirror image of the trefoil.  For the word `σ₁⁻³` the polynomial `J_2` is
`q + q³ - q⁴`: the one of `σ₁³` with `q⁻¹` in place of `q`.  Here the inverse of the R-matrix
acts. -/
theorem coloredJonesPolynomial_trefoil_mirror :
    coloredJonesPolynomial 2 2 [(0, false), (0, false), (0, false)] =
      (RatFunc.X : RatFunc ℚ) ^ 4 + RatFunc.X ^ 12 - RatFunc.X ^ 16 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : murakamiBracket unitX ((2 : ℕ) : ℤ) ≠ 0 := murakamiBracket_unitX_ne_zero 2 (by norm_num)
  push_cast at h2
  rw [← mul_left_inj' h2, coloredJonesPolynomial_two_mul,
    show ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) =
      [(0, false)] ++ [(0, false)] ++ [(0, false)] from rfl,
    murakamiWordMatrix_append, murakamiWordMatrix_append, murakamiWordMatrix_two_singleton]
  norm_num [Matrix.mul_apply, sum_fin_two_arrow, Fin.sum_univ_two, murakamiRMatrix_two_inv,
    murakamiBracket, zpow_neg]
  field_simp
  ring

/-- **A kink does not change the polynomial.**  The words `σ₁` and `σ₁⁻¹` on two strands close to
the unknot, with one kink, and `J_2` is `1` for both: the trace of the word with `μ ⊗ μ` is
`q^{±3/4}` times the trace `{2}/{1}` of `μ`, and the power `(q^{3/4})^{-e}` takes the factor
off. -/
theorem coloredJonesPolynomial_kink :
    coloredJonesPolynomial 2 2 [(0, true)] = 1 ∧ coloredJonesPolynomial 2 2 [(0, false)] = 1 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : murakamiBracket unitX ((2 : ℕ) : ℤ) ≠ 0 := murakamiBracket_unitX_ne_zero 2 (by norm_num)
  push_cast at h2
  constructor
  · rw [← mul_left_inj' h2, coloredJonesPolynomial_two_mul, murakamiWordMatrix_two_singleton]
    norm_num [Fin.sum_univ_two, murakamiRMatrix_two, murakamiBracket, zpow_neg]
    field_simp
    ring
  · rw [← mul_left_inj' h2, coloredJonesPolynomial_two_mul, murakamiWordMatrix_two_singleton]
    norm_num [Fin.sum_univ_two, murakamiRMatrix_two_inv, murakamiBracket, zpow_neg]
    field_simp
    ring

/-- A generator followed by its inverse: the word `σ₁ σ₁⁻¹` on two strands closes to two
unlinked circles, like the empty word, and `J_2` is `{2}/{1} = q^{1/2} + q^{-1/2}` for both. -/
theorem coloredJonesPolynomial_unlink :
    coloredJonesPolynomial 2 2 [(0, true), (0, false)] = RatFunc.X ^ 2 + RatFunc.X ^ (-2 : ℤ) ∧
      coloredJonesPolynomial 2 2 [] = RatFunc.X ^ 2 + RatFunc.X ^ (-2 : ℤ) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : murakamiBracket unitX ((2 : ℕ) : ℤ) ≠ 0 := murakamiBracket_unitX_ne_zero 2 (by norm_num)
  push_cast at h2
  constructor
  · rw [← mul_left_inj' h2, coloredJonesPolynomial_two_mul,
      show ([(0, true), (0, false)] : List (Fin (2 - 1) × Bool)) = [(0, true)] ++ [(0, false)]
        from rfl, murakamiWordMatrix_append, murakamiWordMatrix_two_singleton,
      murakamiWordMatrix_two_singleton]
    norm_num [Matrix.mul_apply, sum_fin_two_arrow, Fin.sum_univ_two, murakamiRMatrix_two,
      murakamiRMatrix_two_inv, murakamiBracket, zpow_neg]
    field_simp
    ring
  · rw [← mul_left_inj' h2, coloredJonesPolynomial_two_mul, murakamiWordMatrix_nil]
    norm_num [Fin.sum_univ_two, murakamiBracket, zpow_neg]
    field_simp
    ring

/-- The Hopf link.  For the word `σ₁²` on two strands the polynomial `J_2` is
`q^{-1/2} + q^{-5/2}`. -/
theorem coloredJonesPolynomial_hopf :
    coloredJonesPolynomial 2 2 [(0, true), (0, true)] =
      (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) + RatFunc.X ^ (-10 : ℤ) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : murakamiBracket unitX ((2 : ℕ) : ℤ) ≠ 0 := murakamiBracket_unitX_ne_zero 2 (by norm_num)
  push_cast at h2
  rw [← mul_left_inj' h2, coloredJonesPolynomial_two_mul,
    show ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = [(0, true)] ++ [(0, true)]
      from rfl, murakamiWordMatrix_append, murakamiWordMatrix_two_singleton]
  norm_num [Matrix.mul_apply, sum_fin_two_arrow, Fin.sum_univ_two, murakamiRMatrix_two,
    murakamiBracket, zpow_neg]
  field_simp
  ring

end TwoStrands

section Separation

/-- The polynomial `J_2` tells the trefoil from the unknot and from its mirror image. -/
theorem coloredJonesPolynomial_trefoil_ne :
    coloredJonesPolynomial 2 2 [(0, true), (0, true), (0, true)] ≠ coloredJonesPolynomial 2 1 [] ∧
      coloredJonesPolynomial 2 2 [(0, true), (0, true), (0, true)] ≠
        coloredJonesPolynomial 2 2 [(0, false), (0, false), (0, false)] := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have inj := RatFunc.algebraMap_injective (K := ℚ)
  rw [coloredJonesPolynomial_trefoil, coloredJonesPolynomial_trefoil_mirror,
    coloredJonesPolynomial_unknot 2 (by norm_num)]
  constructor
  · intro h
    have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 12 + Polynomial.X ^ 4 - 1) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 16) := by
      simp only [map_add, map_sub, map_pow, map_one, RatFunc.algebraMap_X]
      simp only [zpow_neg] at h
      field_simp at h
      linear_combination h
    have := congrArg (Polynomial.eval 2) (inj h')
    norm_num at this
  · intro h
    have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 12 + Polynomial.X ^ 4 - 1) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Polynomial.X ^ 16 * (Polynomial.X ^ 4 + Polynomial.X ^ 12 - Polynomial.X ^ 16)) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X]
      simp only [zpow_neg] at h
      field_simp at h
      linear_combination h
    have := congrArg (Polynomial.eval 2) (inj h')
    norm_num at this

end Separation

section Evaluation

/-- The value at a point `z ≠ 0` of a quotient `p / r^n`, for a polynomial `p`: the value of `p`
at `z` divided by `z^n`. -/
theorem eval_div_X_pow (p : Polynomial ℚ) (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) z
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n)) =
      p.eval₂ (algebraMap ℚ ℂ) z / z ^ n := by
  have hq : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) ≠ 0 := by
    rw [map_pow, RatFunc.algebraMap_X]
    exact pow_ne_zero n RatFunc.X_ne_zero
  have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
  have hx : Polynomial.eval₂ (algebraMap ℚ ℂ) z (RatFunc.denom
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n))) ≠ 0 := by
    intro h
    have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_div_dvd p (Polynomial.X ^ n)) h
    rw [Polynomial.eval₂_X_pow] at h'
    exact hzn h'
  have hy : Polynomial.eval₂ (algebraMap ℚ ℂ) z
      (RatFunc.denom (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n))) ≠ 0 := by
    rw [RatFunc.denom_algebraMap]
    simp
  have hmul := RatFunc.eval_mul (algebraMap ℚ ℂ) z hx hy
  rw [div_mul_cancel₀ _ hq, RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hmul
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval₂_X_pow] at hmul
  rw [eq_div_iff hzn]
  exact hmul.symm

/-- The polynomial `J_2` of the trefoil in lowest terms: `(r¹² + r⁴ - 1) / r¹⁶`. -/
theorem coloredJonesPolynomial_trefoil_eq_div :
    coloredJonesPolynomial 2 2 [(0, true), (0, true), (0, true)] =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 12 + Polynomial.X ^ 4 - 1) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 16) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [coloredJonesPolynomial_trefoil]
  simp only [map_add, map_sub, map_pow, map_one, RatFunc.algebraMap_X, zpow_neg]
  field_simp

/-- **Values of the trefoil.**  At every complex number `z ≠ 0` the polynomial `J_2` of the
trefoil has the value `z⁻⁴ + z⁻¹² - z⁻¹⁶`: its value at `q = z⁴`. -/
theorem coloredJonesPolynomialAt_trefoil (z : ℂ) (hz : z ≠ 0) :
    coloredJonesPolynomialAt 2 2 [(0, true), (0, true), (0, true)] z =
      z ^ (-4 : ℤ) + z ^ (-12 : ℤ) - z ^ (-16 : ℤ) := by
  rw [coloredJonesPolynomialAt, coloredJonesPolynomial_trefoil_eq_div, eval_div_X_pow _ _ _ hz]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one, zpow_neg]
  field_simp

/-- At `z = 2`, that is `q = 16`, the trefoil has the value `2⁻⁴ + 2⁻¹² - 2⁻¹⁶`. -/
theorem coloredJonesPolynomialAt_trefoil_two :
    coloredJonesPolynomialAt 2 2 [(0, true), (0, true), (0, true)] 2 = 4111 / 65536 := by
  rw [coloredJonesPolynomialAt_trefoil 2 two_ne_zero]
  norm_num

/-- At a fourth root `z` of `-1`, that is at `q = -1`, the second root of unity, the trefoil has
the value `-3`. -/
theorem coloredJonesPolynomialAt_trefoil_of_pow_four (z : ℂ) (hz : z ^ 4 = -1) :
    coloredJonesPolynomialAt 2 2 [(0, true), (0, true), (0, true)] z = -3 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  rw [coloredJonesPolynomialAt_trefoil z hz0]
  have e4 : z ^ (-4 : ℤ) = (z ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have e12 : z ^ (-12 : ℤ) = ((z ^ 4) ^ 3)⁻¹ := by rw [zpow_neg, ← pow_mul]; norm_cast
  have e16 : z ^ (-16 : ℤ) = ((z ^ 4) ^ 4)⁻¹ := by rw [zpow_neg, ← pow_mul]; norm_cast
  rw [e4, e12, e16, hz]
  norm_num

/-- **A pole.**  The polynomial of the trefoil has the denominator `r¹⁶` in lowest terms, which
vanishes at `z = 0`: there the value is not defined, and it is set to `0`. -/
theorem coloredJonesPolynomialAt_trefoil_zero :
    coloredJonesPolynomialAt 2 2 [(0, true), (0, true), (0, true)] 0 = 0 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [coloredJonesPolynomialAt, coloredJonesPolynomial_trefoil_eq_div, RatFunc.eval]
  set f : RatFunc ℚ :=
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 12 + Polynomial.X ^ 4 - 1) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 16) with hf
  have hd : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
  have hpoly : (Polynomial.X ^ 12 + Polynomial.X ^ 4 - 1) * f.denom =
      f.num * Polynomial.X ^ 16 := by
    apply RatFunc.algebraMap_injective ℚ
    have h := RatFunc.num_div_denom f
    rw [hf, div_eq_div_iff hd (by simpa using pow_ne_zero 16 hX)] at h
    rw [map_mul, map_mul]
    exact h.symm
  have h0 := congrArg (Polynomial.eval 0) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h0
  have h1 : f.denom.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    linarith
  rw [Polynomial.eval₂_at_zero (p := f.denom), h1, map_zero, div_zero]

/-- **The unknot at every point.**  The polynomial of the unknot is `1` in lowest terms, so its
value is `1` at every `z`, also where `{N}` vanishes: at `z = i` the quotient `{1}/{2}` of the
complex numbers is `0/0`, but the value of `J_2` is `1`. -/
theorem coloredJonesPolynomialAt_unknot (N : ℕ) (hN : 1 ≤ N) (z : ℂ) :
    coloredJonesPolynomialAt N 1 [] z = 1 := by
  rw [coloredJonesPolynomialAt, coloredJonesPolynomial_unknot N hN, RatFunc.eval_one]

/-- At `r = i`, a fourth root of unity, the elements `{1}` and `{2}` of the complex numbers
both vanish: the formula of the polynomial cannot be used there with `i` in place of `r`. -/
theorem murakamiBracket_I :
    murakamiBracket (Units.mk0 Complex.I Complex.I_ne_zero) 1 = 0 ∧
      murakamiBracket (Units.mk0 Complex.I Complex.I_ne_zero) 2 = 0 := by
  constructor <;> simp [murakamiBracket, zpow_neg]

/-- The colour `0` has the value `0` at every point. -/
theorem coloredJonesPolynomialAt_zero (n : ℕ) (w : List (Fin (n - 1) × Bool)) (z : ℂ) :
    coloredJonesPolynomialAt 0 n w z = 0 := by
  rw [coloredJonesPolynomialAt, coloredJonesPolynomial_zero, RatFunc.eval_zero]

end Evaluation

section Normalized

open LaurentPolynomial

/-- **The polynomial of the R-matrix is the polynomial of the braiding operators.**  For a colour
`N ≥ 1` and a braid word on `n ≥ 1` strands the polynomial `coloredJonesPolynomial N n w` of
`ℚ(r)` is the value at `T = r⁻¹` of the Laurent polynomial `ColoredJones.normalized N n w`, the
coloured Jones polynomial of the state sum of Garoufalidis and Lê; in particular it is a Laurent
polynomial in `r` with integer coefficients. -/
theorem coloredJonesPolynomial_eq_eval₂_normalized (N n : ℕ) (hN : N ≠ 0) (hn : n ≠ 0)
    (w : List (Fin (n - 1) × Bool)) :
    coloredJonesPolynomial N n w =
      eval₂ (Int.castRingHom (RatFunc ℚ)) unitX⁻¹ (normalized N n w) :=
  _root_.ColoredJones.coloredJonesPolynomial_eq_eval₂_normalized N n hN hn w

/-- **Independence of the braid**: two braid words whose braids are Markov equivalent, that is,
whose closures are the same link, have the same polynomial, for every colour. -/
theorem coloredJonesPolynomial_eq_of_markovEquiv (N : ℕ) {m m' : ℕ}
    (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    coloredJonesPolynomial N m w = coloredJonesPolynomial N m' w' := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [coloredJonesPolynomial_zero, coloredJonesPolynomial_zero]
  have h0 := fst_eq_zero_iff_of_markovEquiv h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : m' = 0 := h0.mp rfl
    have : IsEmpty (Fin (0 - 1) × Bool) := ⟨fun x => Fin.elim0 x.1⟩
    rw [Subsingleton.elim w w']
  · have hm' : m' ≠ 0 := fun h' => hm.ne' (h0.mpr h')
    rw [coloredJonesPolynomial_eq_eval₂_normalized N m hN.ne' hm.ne',
      coloredJonesPolynomial_eq_eval₂_normalized N m' hN.ne' hm',
      normalized_eq_of_markovEquiv N w w' h]

/-- The value at `T = r⁻¹` of a power of the Laurent variable. -/
theorem eval₂_T_unitX_inv (a : ℤ) :
    eval₂ (Int.castRingHom (RatFunc ℚ)) unitX⁻¹ (T a) = (RatFunc.X : RatFunc ℚ) ^ (-a) := by
  rw [eval₂_T, inv_zpow', Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The polynomial of the closure of `σ₀³` for the colour `3` is
`q⁻² + q⁻⁵ - q⁻⁷ + q⁻⁸ - q⁻⁹ - q⁻¹⁰ + q⁻¹¹`, with `q = r⁴`. -/
theorem coloredJonesPolynomial_three_trefoil :
    coloredJonesPolynomial 3 2 [(0, true), (0, true), (0, true)] =
      (RatFunc.X : RatFunc ℚ) ^ (-8 : ℤ) + RatFunc.X ^ (-20 : ℤ) - RatFunc.X ^ (-28 : ℤ) +
        RatFunc.X ^ (-32 : ℤ) - RatFunc.X ^ (-36 : ℤ) - RatFunc.X ^ (-40 : ℤ) +
        RatFunc.X ^ (-44 : ℤ) := by
  rw [coloredJonesPolynomial_eq_eval₂_normalized 3 2 (by norm_num) (by norm_num),
    normalized_three_trefoil]
  simp only [map_add, map_sub, eval₂_T_unitX_inv]

/-- **The figure-eight knot**: the polynomial of the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` for the colour
`N` is Habiro's sum `∑_{k < N} ∏_{i = 1}^{k} (q^N + q^{-N} - q^i - q^{-i})`, with `q = r⁴`. -/
theorem coloredJonesPolynomial_figureEight (N : ℕ) :
    coloredJonesPolynomial N 3 [(0, true), (1, false), (0, true), (1, false)] =
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        ((RatFunc.X : RatFunc ℚ) ^ (4 * (N : ℤ)) + RatFunc.X ^ (-(4 * (N : ℤ))) -
          RatFunc.X ^ (4 * ((i : ℤ) + 1)) - RatFunc.X ^ (-(4 * ((i : ℤ) + 1)))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [coloredJonesPolynomial_zero, Finset.range_zero, Finset.sum_empty]
  rw [coloredJonesPolynomial_eq_eval₂_normalized N 3 hN.ne' (by norm_num),
    normalized_figureEight_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_add, map_sub, eval₂_T_unitX_inv, neg_neg]
  ring

/-- The polynomial of the figure-eight knot for the colour `2` is its Jones polynomial
`q² - q + 1 - q⁻¹ + q⁻²`, with `q = r⁴`. -/
theorem coloredJonesPolynomial_two_figureEight :
    coloredJonesPolynomial 2 3 [(0, true), (1, false), (0, true), (1, false)] =
      (RatFunc.X : RatFunc ℚ) ^ (8 : ℤ) - RatFunc.X ^ (4 : ℤ) + 1 - RatFunc.X ^ (-4 : ℤ) +
        RatFunc.X ^ (-8 : ℤ) := by
  rw [coloredJonesPolynomial_figureEight]
  simp [Finset.sum_range_succ]
  ring

end Normalized

end ColoredJones.Murakami
