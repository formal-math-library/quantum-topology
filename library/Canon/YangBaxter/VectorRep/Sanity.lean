import Canon.YangBaxter.VectorRep
import Canon.Lemmas.YangBaxter.VectorRep
import Canon.Lemmas.YangBaxter.VectorTraceSides
import Mathlib.Tactic

/-!
# Tests for the vector representations of the orthogonal and symplectic quantum groups

* The weights: the numbers `2 (ρ, wt e_i)` for `so_5`, `so_4` and `sp_4`, their symmetry, and
  the coefficients of the invariant vector for `sp_6` and `so_5`.
* The braiding in small cases: `so_1`, `so_2`, `sp_2 = sl_2`, two columns for `so_3`, and the
  flip at `q = 1`.
* The braiding for every `N`: the Yang–Baxter equation, invertibility, the three eigenvalues,
  the invariant vector, the skein relation, the partial trace against `K_{-2ρ}`, and the
  preservation of the pairing of the weight with `ρ`; it is not the flip, and the two series
  differ.
* The framed invariant: the circle (the quantum dimension), unlinks, the two curls, the Hopf
  link, and for `sp_2` the Kauffman bracket of the Hopf link and of the trefoil; it is the
  trace of Turaev's construction, is the same with `K_{2ρ}` in place of `K_{-2ρ}`, depends only
  on the braid, and changes under a curl.
* The invariant `Q_N`: the unknot (also at `q = 1`), unlinks, independence of curls, the Hopf
  link for `so_3` (which it separates from the unlink), invariance under the Markov moves, and
  Turaev's invariant of an enhanced Yang–Baxter operator.
-/

namespace YangBaxter

namespace VectorRepSanity

variable {K : Type*} [Field K]

/-! ### The weights -/

/-- For `so_5` the numbers `2 (ρ, wt e_i)` are `3, 1, 0, -1, -3`. -/
theorem vectorRho_so5 : (fun i => vectorRho 1 5 i) = ![3, 1, 0, -1, -3] := by
  ext i
  fin_cases i <;> simp [vectorRho]

/-- For `so_4` the numbers `2 (ρ, wt e_i)` are `2, 0, 0, -2`. -/
theorem vectorRho_so4 : (fun i => vectorRho 1 4 i) = ![2, 0, 0, -2] := by
  ext i
  fin_cases i <;> simp [vectorRho]

/-- For `sp_4` the numbers `2 (ρ, wt e_i)` are `4, 2, -2, -4`. -/
theorem vectorRho_sp4 : (fun i => vectorRho (-1) 4 i) = ![4, 2, -2, -4] := by
  ext i
  fin_cases i <;> simp [vectorRho]

/-- The weights of `e_i` and of the opposite basis vector `e_{i'}` are opposite. -/
theorem vectorRho_rev (ε : ℤˣ) (N : ℕ) (i : Fin N) :
    vectorRho ε N (Fin.rev i) = -vectorRho ε N i := by
  have h : (N : ℤ) - 1 - 2 * ((Fin.rev i : Fin N) : ℤ) = -((N : ℤ) - 1 - 2 * (i : ℤ)) := by
    rw [Fin.val_rev]
    have := i.isLt
    push_cast [Nat.cast_sub (show (i : ℕ) + 1 ≤ N by omega)]
    ring
  rw [vectorRho, vectorRho, h, Left.sign_neg]
  push_cast
  ring

/-- For `sp_6` the coefficients `γ_i` of the invariant vector `∑_i γ_i e_{i'} ⊗ e_i` are
`1, 1, 1, -q⁻², -q⁻⁴, -q⁻⁶`. -/
theorem vectorWeight_sp6 (q : K) :
    (fun i => vectorWeight (-1) 6 q i) = ![1, 1, 1, -q⁻¹ ^ 2, -q⁻¹ ^ 4, -q⁻¹ ^ 6] := by
  ext i
  fin_cases i <;> simp [vectorWeight, vectorRho]

/-- For `so_5` the coefficients `γ_i` of the invariant vector are `1, 1, 1, q⁻¹, q⁻³`. -/
theorem vectorWeight_so5 (q : K) :
    (fun i => vectorWeight 1 5 q i) = ![1, 1, 1, q⁻¹, q⁻¹ ^ 3] := by
  ext i
  fin_cases i <;> simp [vectorWeight, vectorRho]

/-! ### The braiding: small cases -/

/-- For `so_1` the space `V` is a line and the braiding is the identity. -/
theorem vectorBraiding_so1 (q : K) : vectorBraiding 1 1 q = 1 := by
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases a; fin_cases b; fin_cases c; fin_cases d
  simp [vectorBraiding]

/-- For `so_2`, whose quantum group is a torus, the braiding is the flip multiplied by `q` on
`e_a ⊗ e_a` and by `q⁻¹` on `e_a ⊗ e_{a'}`. -/
theorem vectorBraiding_so2 (q : K) (a b c d : Fin 2) :
    vectorBraiding 1 2 q (c, d) (a, b) =
      if c = b ∧ d = a then (if a = b then q else q⁻¹) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [vectorBraiding, vectorWeight, vectorRho, Fin.rev]

/-- For `sp_2 = sl_2` the braiding is that of the two-dimensional representation: `e_a ⊗ e_a`
is multiplied by `q`, the image of `e₀ ⊗ e₁` is `q⁻¹ e₁ ⊗ e₀ + (q - q⁻³) e₀ ⊗ e₁`, and the image
of `e₁ ⊗ e₀` is `q⁻¹ e₀ ⊗ e₁`. -/
theorem vectorBraiding_sp2 (q : K) (hq : q ≠ 0) (a b c d : Fin 2) :
    vectorBraiding (-1) 2 q (c, d) (a, b) =
      ![![![![q, 0], ![0, 0]], ![![0, q - q⁻¹ ^ 3], ![q⁻¹, 0]]],
        ![![![0, q⁻¹], ![0, 0]], ![![0, 0], ![0, q]]]] a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [vectorBraiding, vectorWeight, vectorRho, Fin.rev]
  field_simp
  ring

/-- For `so_3` the image of `e₁ ⊗ e₁`, the square of the vector of weight zero, is
`e₁ ⊗ e₁ - (1 - q⁻²) e₀ ⊗ e₂`. -/
theorem vectorBraiding_so3_mid (q : K) (hq : q ≠ 0) (c d : Fin 3) :
    vectorBraiding 1 3 q (c, d) (1, 1) =
      if c = 1 ∧ d = 1 then 1 else if c = 0 ∧ d = 2 then -(1 - q⁻¹ ^ 2) else 0 := by
  fin_cases c <;> fin_cases d <;>
    simp [vectorBraiding, vectorWeight, vectorRho, Fin.rev]
  field_simp
  ring

/-- For `so_3` the image of `e₀ ⊗ e₂`, the product of the vectors of highest and of lowest
weight, is `q⁻¹ e₂ ⊗ e₀ + (q - q⁻¹) (1 - q⁻¹) e₀ ⊗ e₂ - (q - q⁻¹) e₁ ⊗ e₁`. -/
theorem vectorBraiding_so3_top (q : K) (c d : Fin 3) :
    vectorBraiding 1 3 q (c, d) (0, 2) =
      if c = 2 ∧ d = 0 then q⁻¹ else if c = 0 ∧ d = 2 then (q - q⁻¹) * (1 - q⁻¹)
        else if c = 1 ∧ d = 1 then -(q - q⁻¹) else 0 := by
  fin_cases c <;> fin_cases d <;>
    simp [vectorBraiding, vectorWeight, vectorRho, Fin.rev]
  ring

/-- At `q = 1` the braiding is the flip of the two factors. -/
theorem vectorBraiding_at_one (ε : ℤˣ) (N : ℕ) (a b c d : Fin N) :
    vectorBraiding ε N (1 : K) (c, d) (a, b) = if c = b ∧ d = a then 1 else 0 := by
  simp [vectorBraiding]

/-! ### The braiding: properties for every `N` -/

/-- The braiding satisfies the Yang–Baxter equation in its braid form, for `so_N` and for
`sp_N` with `N` even: on three tensor factors, the braiding of the first two, then of the last
two, then of the first two is the braiding of the last two, then of the first two, then of the
last two.  The equation is written with the matrices of the two words `σ₀ σ₁ σ₀` and
`σ₁ σ₀ σ₁` on three strands. -/
theorem vectorBraiding_yang_baxter (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) :
    wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ 3
        [(0, true), (1, true), (0, true)] =
      wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ 3
        [(1, true), (0, true), (1, true)] := by
  refine wordMatrix_vectorBraiding_congr ε N q hq hz (h.imp id even_iff_two_dvd.mp) ?_
  have h1 := Braid.BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  rw [← Braid.BraidGroup.mk_of, ← Braid.BraidGroup.mk_of, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul] at h1
  exact h1

/-- The braiding is invertible for `q ≠ 0` and `q² ≠ 1`, for `so_N` and for `sp_N` with `N`
even. -/
theorem vectorBraiding_mul_inv_eq_one (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) :
    vectorBraiding ε N q * (vectorBraiding ε N q)⁻¹ = 1 :=
  vectorBraiding_mul_inv ε N q hq hz (h.imp id even_iff_two_dvd.mp)

/-- The eigenvalues of the braiding are among `q`, `-q⁻¹` and `ε q ^ (ε - N)`: the braiding `X`
satisfies `(X - q) (X + q⁻¹) (X - ε q ^ (ε - N)) = 0`.  The third eigenvalue is `q ^ (1 - N)`
for `so_N` and `-q ^ (-2 n - 1)` for `sp_{2 n}`. -/
theorem vectorBraiding_eigenvalues (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) :
    (vectorBraiding ε N q - q • 1) * (vectorBraiding ε N q + q⁻¹ • 1) *
      (vectorBraiding ε N q - (((ε : ℤ) : K) * q ^ ((ε : ℤ) - N)) • 1) = 0 := by
  have h1 := vectorBraiding_cubic ε N q hq hz (h.imp id even_iff_two_dvd.mp)
  have h2 : (vectorTwist ε N q)⁻¹ = ((ε : ℤ) : K) * q ^ ((ε : ℤ) - N) := by
    rw [vectorTwist, mul_inv, ← zpow_neg, neg_sub, BMW.intCast_units_inv]
  rw [h2] at h1
  exact h1

/-- For `sp_2` the eigenvalue `-q⁻¹` does not occur: the braiding `X` satisfies
`(X - q) (X + q⁻³) = 0`. -/
theorem vectorBraiding_sp2_quadratic (q : K) (hq : q ≠ 0) :
    (vectorBraiding (-1) 2 q - q • 1) * (vectorBraiding (-1) 2 q + q⁻¹ ^ 3 • 1) = 0 := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vectorBraiding_sp2 q hq, smul_eq_mul,
    Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> field_simp <;> ring

/-- The braiding multiplies the invariant vector `∑_x γ_x e_{x'} ⊗ e_x` of `V ⊗ V` by the third
eigenvalue `ε q ^ (ε - N)`, for `so_N` and for `sp_N` with `N` even. -/
theorem vectorBraiding_invariant_vector (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0)
    (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ Even N) (c d : Fin N) :
    ∑ x, vectorBraiding ε N q (c, d) (Fin.rev x, x) * vectorWeight ε N q x =
      ((ε : ℤ) : K) * q ^ ((ε : ℤ) - N) *
        (if c = Fin.rev d then vectorWeight ε N q d else 0) := by
  rw [sum_vectorBraiding_mul_vectorWeight ε N q hq hz (h.imp id even_iff_two_dvd.mp), vectorTwist,
    mul_inv, ← zpow_neg, neg_sub, BMW.intCast_units_inv]

/-- The skein relation of the braiding, for `so_N` and for `sp_N` with `N` even: the braiding
minus its inverse is `q - q⁻¹` times the identity minus the operator that sends `e_a ⊗ e_b` to
`0` unless `b = a'`, and `e_a ⊗ e_{a'}` to `∑_d (γ_d / γ_a) e_{d'} ⊗ e_d`. -/
theorem vectorBraiding_skein (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) (a b c d : Fin N) :
    (vectorBraiding ε N q - (vectorBraiding ε N q)⁻¹) (c, d) (a, b) =
      (q - q⁻¹) * ((if c = a ∧ d = b then 1 else 0) -
        (if c = Fin.rev d ∧ b = Fin.rev a then
          vectorWeight ε N q d / vectorWeight ε N q a else 0)) := by
  rw [vectorBraiding_inv ε N q hq hz (h.imp id even_iff_two_dvd.mp)]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    vectorCupCap, Prod.mk.injEq, smul_eq_mul]
  ring

/-- The partial trace of the braiding against `K_{-2ρ}` is the scalar `q ^ (N - ε)`, the factor
by which a positive curl multiplies the invariant of a framed link: `q ^ (N - 1)` for `so_N` and
`q ^ (2 n + 1)` for `sp_{2 n}`. -/
theorem vectorBraiding_partialTrace (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) (x u : Fin N) :
    ∑ l, vectorBraiding ε N q (x, l) (u, l) * q ^ (-vectorRho ε N l) =
      if x = u then q ^ ((N : ℤ) - ε) else 0 :=
  sum_vectorBraiding_mul ε N q hq hz (h.imp id even_iff_two_dvd.mp) x u

/-- The braiding preserves the pairing of the weight with `ρ`, for both signs and every `N`: if
the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b` is not zero, then the sum of the
numbers `2 (ρ, wt e_i)` is the same for `c, d` as for `a, b`. -/
theorem vectorBraiding_weight (ε : ℤˣ) (N : ℕ) (q : K) (a b c d : Fin N)
    (h : vectorBraiding ε N q (c, d) (a, b) ≠ 0) :
    vectorRho ε N c + vectorRho ε N d = vectorRho ε N a + vectorRho ε N b := by
  by_cases h1 : c = b ∧ d = a
  · rw [h1.1, h1.2, add_comm]
  by_cases h2 : c = a ∧ d = b
  · rw [h2.1, h2.2]
  by_cases h3 : b = Fin.rev a ∧ c = Fin.rev d
  · rw [h3.1, h3.2, vectorRho_rev, vectorRho_rev]
    ring
  refine absurd ?_ h
  simp only [vectorBraiding, Prod.mk.injEq]
  rw [if_neg h1, if_neg fun h' => h2 h'.1, if_neg fun h' => h3 ⟨h'.1, h'.2.1⟩]
  simp

/-- The braiding is not the flip of the two factors: for `so_2` and `q = 2` the vector
`e₀ ⊗ e₀` is multiplied by `2`. -/
theorem vectorBraiding_ne_flip :
    vectorBraiding 1 2 (2 : ℚ) ≠ fun cd ab => if cd.1 = ab.2 ∧ cd.2 = ab.1 then 1 else 0 := by
  intro h0
  have h1 := congrFun (congrFun h0 (0, 0)) (0, 0)
  rw [vectorBraiding_so2] at h1
  norm_num at h1

/-- The orthogonal and the symplectic braidings on a space of dimension two differ. -/
theorem vectorBraiding_so2_ne_sp2 :
    vectorBraiding 1 2 (2 : ℚ) ≠ vectorBraiding (-1) 2 (2 : ℚ) := by
  intro h0
  have h1 := congrFun (congrFun h0 (0, 1)) (0, 1)
  rw [vectorBraiding_so2, vectorBraiding_sp2 _ (by norm_num)] at h1
  norm_num at h1

/-! ### The framed invariant: values -/

/-- The invariant of the circle without crossings, for `so_N`, is the quantum dimension
`1 + (q ^ (N - 1) - q ^ (1 - N)) / (q - q⁻¹)` of the vector representation. -/
theorem vectorFramedInvariant_unknot_so (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    vectorFramedInvariant 1 N q 1 [] =
      1 + (q ^ ((N : ℤ) - 1) - q ^ (1 - (N : ℤ))) / (q - q⁻¹) := by
  rw [vectorFramedInvariant_nil, pow_one, sum_zpow_neg_vectorRho 1 N q hq hz (Or.inl rfl),
    vectorLoop, vectorTwist, Units.val_one, Int.cast_one, one_mul, one_mul, ← zpow_neg, neg_sub]

/-- The invariant of the circle without crossings, for `sp_{2 n}`, is the quantum dimension of
the vector representation: `-(1 + (a - a⁻¹) / (q - q⁻¹))` with `a = -q ^ (2 n + 1)`. -/
theorem vectorFramedInvariant_unknot_sp (n : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    vectorFramedInvariant (-1) (2 * n) q 1 [] =
      -(1 + (-q ^ (2 * (n : ℤ) + 1) - (-q ^ (2 * (n : ℤ) + 1))⁻¹) / (q - q⁻¹)) := by
  rw [vectorFramedInvariant_nil, pow_one,
    sum_zpow_neg_vectorRho (-1) (2 * n) q hq hz (Or.inr (dvd_mul_right 2 n)), vectorLoop,
    vectorTwist]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    Nat.cast_mul, Nat.cast_ofNat, sub_neg_eq_add]

/-- For `so_3` the invariant of the circle is `q + 1 + q⁻¹`. -/
theorem vectorFramedInvariant_unknot_so3 (q : K) :
    vectorFramedInvariant 1 3 q 1 [] = q + 1 + q⁻¹ := by
  rw [vectorFramedInvariant_nil, pow_one]
  simp [Fin.sum_univ_three, vectorRho]
  ring

/-- For `sp_2` the invariant of the circle is `q² + q⁻²`. -/
theorem vectorFramedInvariant_unknot_sp2 (q : K) :
    vectorFramedInvariant (-1) 2 q 1 [] = q ^ 2 + q⁻¹ ^ 2 := by
  rw [vectorFramedInvariant_nil, pow_one]
  simp [Fin.sum_univ_two, vectorRho]
  ring

/-- The invariant of the closure of the empty word on `m` strands, the unlink with `m`
components and no crossing, is the `m`-th power of the invariant of the circle. -/
theorem vectorFramedInvariant_unlink (ε : ℤˣ) (N : ℕ) (q : K) (m : ℕ) :
    vectorFramedInvariant ε N q m [] = vectorFramedInvariant ε N q 1 [] ^ m := by
  rw [vectorFramedInvariant_nil, vectorFramedInvariant_nil, pow_one]

/-- A positive curl multiplies the framed invariant by `q ^ (N - ε)`: the closure of `σ₀` on
two strands, a circle with one positive curl, has `q ^ (N - ε)` times the invariant of the
circle.  The factor is `q ^ (N - 1)` for `so_N` and `q ^ (2 n + 1)` for `sp_{2 n}`. -/
theorem vectorFramedInvariant_curl (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) :
    vectorFramedInvariant ε N q 2 [(0, true)] =
      q ^ ((N : ℤ) - ε) * vectorFramedInvariant ε N q 1 [] :=
  vectorFramedInvariant_pos_curl ε N q hq hz (h.imp id even_iff_two_dvd.mp)

/-- A negative curl multiplies the framed invariant by `q ^ (ε - N)`. -/
theorem vectorFramedInvariant_curl_inv (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0)
    (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ Even N) :
    vectorFramedInvariant ε N q 2 [(0, false)] =
      q ^ ((ε : ℤ) - N) * vectorFramedInvariant ε N q 1 [] :=
  vectorFramedInvariant_neg_curl ε N q hq hz (h.imp id even_iff_two_dvd.mp)

/-- The framed invariant of the closure of `σ₀ σ₀` on two strands, the Hopf link with the
blackboard framing of its diagram with two crossings: with the twist `a = ε q ^ (N - ε)` and the
loop value `δ = 1 + (a - a⁻¹) / (q - q⁻¹)`, it is `δ (δ + (q - q⁻¹) (a - a⁻¹))`. -/
theorem vectorFramedInvariant_hopf_eq (ε : ℤˣ) (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) (a δ : K) (ha : a = ((ε : ℤ) : K) * q ^ ((N : ℤ) - ε))
    (hδ : δ = 1 + (a - a⁻¹) / (q - q⁻¹)) :
    vectorFramedInvariant ε N q 2 [(0, true), (0, true)] = δ * (δ + (q - q⁻¹) * (a - a⁻¹)) := by
  subst hδ ha
  exact vectorFramedInvariant_hopf ε N q hq hz (h.imp id even_iff_two_dvd.mp)

/-- For `sp_2 = sl_2` the framed invariant of the Hopf link diagram with two crossings is
`(q² + q⁻²) (q⁴ + q⁻⁴)`: the Kauffman bracket `(-A² - A⁻²) (-A⁴ - A⁻⁴)` of the diagram at
`A = q`, with the bracket of the empty diagram equal to `1`. -/
theorem vectorFramedInvariant_hopf_sp2 (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    vectorFramedInvariant (-1) 2 q 2 [(0, true), (0, true)] =
      (q ^ 2 + q⁻¹ ^ 2) * (q ^ 4 + q⁻¹ ^ 4) := by
  rw [vectorFramedInvariant_hopf (-1) 2 q hq hz (Or.inr dvd_rfl), vectorLoop, vectorTwist]
  have hz' : q - q⁻¹ ≠ 0 := by
    intro h0
    apply hz
    have : q ^ 2 - 1 = q * (q - q⁻¹) := by field_simp
    rw [this, h0, mul_zero]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

/-- For `sp_2 = sl_2` the framed invariant of the closure of `σ₀ σ₀ σ₀` on two strands, a
trefoil diagram with three crossings, is `(-q² - q⁻²) (q⁻⁷ - q⁻³ - q⁵)`: the Kauffman bracket
`(-A² - A⁻²) (A⁻⁷ - A⁻³ - A⁵)` of the diagram at `A = q`. -/
theorem vectorFramedInvariant_trefoil_sp2 (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    vectorFramedInvariant (-1) 2 q 2 [(0, true), (0, true), (0, true)] =
      (-q ^ 2 - q⁻¹ ^ 2) * (q⁻¹ ^ 7 - q⁻¹ ^ 3 - q ^ 5) := by
  rw [vectorFramedInvariant_trefoil (-1) 2 q hq hz (Or.inr dvd_rfl), vectorLoop, vectorTwist]
  have hz' : q - q⁻¹ ≠ 0 := by
    intro h0
    apply hz
    have : q ^ 2 - 1 = q * (q - q⁻¹) := by field_simp
    rw [this, h0, mul_zero]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

/-- The framed invariant is not the plain trace of the operator of the braid: for `so_3` and
`q = 2` the circle has the invariant `7 / 2` and not the dimension `3`. -/
theorem vectorFramedInvariant_ne_dim : vectorFramedInvariant 1 3 (2 : ℚ) 1 [] ≠ 3 := by
  rw [vectorFramedInvariant_unknot_so3]
  norm_num

/-! ### The framed invariant: the Reshetikhin–Turaev invariant of a closed braid -/

/-- The state sum is the trace of the operator of the braid on the tensor power, composed with
`K_{-2ρ}` on every factor: over the complex numbers there is an enhanced Yang–Baxter operator on
the space with basis `e₀, …, e_{N-1}` whose `R`-matrix has the matrix `vectorBraiding ε N q`
in the basis `e_a ⊗ e_b`, whose enhancement is `K_{-2ρ}`, whose scalars are `q ^ (N - ε)` and
`1`, and the framed invariant of a word is `q ^ ((N - ε) e)`, with `e` the exponent sum, times
Turaev's invariant of this operator on the braid of the word. -/
theorem vectorFramedInvariant_eq_turaev (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0)
    (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ Even N) :
    ∃ E : EnhancedYangBaxterOperator (Fin N → ℂ),
      LinearMap.toMatrix ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
          ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) E.R.toLinearMap =
        vectorBraiding ε N q ∧
      LinearMap.toMatrix' E.μ.toLinearMap = Matrix.diagonal (fun i => q ^ (-vectorRho ε N i)) ∧
      (E.a : ℂ) = q ^ ((N : ℤ) - ε) ∧ E.b = 1 ∧
      ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
        vectorFramedInvariant ε N q m w =
          q ^ (((N : ℤ) - ε) * wordExponent w) *
            E.invariant (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  have h' : ε = 1 ∨ 2 ∣ N := h.imp id even_iff_two_dvd.mp
  refine ⟨vectorOperator ε N q hq hz h', ?_, ?_, vectorOperator_a ε N q hq hz h',
    vectorOperator_b ε N q hq hz h', vectorFramedInvariant_eq_invariant ε N q hq hz h'⟩
  · rw [show (vectorOperator ε N q hq hz h').R.toLinearMap =
      Matrix.toLin ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
        ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) (vectorBraiding ε N q)
      from vectorOperator_R ε N q hq hz h']
    exact LinearMap.toMatrix_toLin _ _ _
  · rw [vectorOperator_μ, LinearMap.toMatrix'_toLin']

/-- The quantum trace may be taken on either side of the braid: with `K_{2ρ}` in place of
`K_{-2ρ}` the state sum has the same value. -/
theorem vectorFramedInvariant_eq_sum_zpow_vectorRho (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0)
    (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ Even N) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    vectorFramedInvariant ε N q m w =
      ∑ f : Fin m → Fin N, wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ m w f f *
        ∏ j, q ^ vectorRho ε N (f j) :=
  (sum_wordMatrix_mul_zpow_vectorRho ε N hq hz (h.imp id even_iff_two_dvd.mp) m w).symm

/-- The framed invariant depends only on the braid of the word. -/
theorem vectorFramedInvariant_braid (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ Even N) {m : ℕ} (w w' : List (Fin (m - 1) × Bool))
    (e : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    vectorFramedInvariant ε N q m w = vectorFramedInvariant ε N q m w' :=
  vectorFramedInvariant_congr ε N q hq hz (h.imp id even_iff_two_dvd.mp) e

/-- Markov equivalent braids have closures with the same invariant, once the framed invariant
of a word with exponent sum `e` is divided by `q ^ ((N - ε) e)`. -/
theorem vectorFramedInvariant_markovEquiv (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0)
    (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ Even N) {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (hm : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    q ^ (-(((N : ℤ) - ε) * wordExponent w)) * vectorFramedInvariant ε N q m w =
      q ^ (-(((N : ℤ) - ε) * wordExponent w')) * vectorFramedInvariant ε N q m' w' :=
  vectorFramedInvariant_markov ε N q hq hz (h.imp id even_iff_two_dvd.mp) w w' hm

/-- The framed invariant is not an invariant of the link: the closures of the empty word on
one strand and of `σ₀` on two strands are both unknots, and for `so_3` and `q = 2` their framed
invariants are `7 / 2` and `14`. -/
theorem vectorFramedInvariant_not_invariant :
    vectorFramedInvariant 1 3 (2 : ℚ) 1 [] ≠
      vectorFramedInvariant 1 3 (2 : ℚ) 2 [(0, true)] := by
  rw [vectorFramedInvariant_pos_curl 1 3 (2 : ℚ) (by norm_num) (by norm_num) (Or.inl rfl),
    vectorFramedInvariant_unknot_so3]
  norm_num

/-! ### The invariant `Q_N` -/

/-- The invariant `Q_N` of the unknot, the closure of the empty word on one strand, is the
quantum dimension `1 + (q ^ (N - 1) - q ^ (1 - N)) / (q - q⁻¹)` of the vector representation. -/
theorem orthogonalInvariant_unknot (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    orthogonalInvariant N q 1 [] = 1 + (q ^ ((N : ℤ) - 1) - q ^ (1 - (N : ℤ))) / (q - q⁻¹) := by
  rw [orthogonalInvariant, wordExponent_nil, mul_zero, neg_zero, zpow_zero, one_mul,
    vectorFramedInvariant_unknot_so N q hq hz]

/-- The invariant `Q_N` of the unlink with `m` components, the closure of the empty word on `m`
strands, is the `m`-th power of the invariant of the unknot. -/
theorem orthogonalInvariant_unlink (N : ℕ) (q : K) (m : ℕ) :
    orthogonalInvariant N q m [] = orthogonalInvariant N q 1 [] ^ m := by
  rw [orthogonalInvariant, orthogonalInvariant, wordExponent_nil, wordExponent_nil, mul_zero,
    neg_zero, zpow_zero, one_mul, one_mul, vectorFramedInvariant_unlink]

/-- For `so_3` the invariant `Q_3` of the unknot is `q + 1 + q⁻¹`. -/
theorem orthogonalInvariant_unknot_so3 (q : K) : orthogonalInvariant 3 q 1 [] = q + 1 + q⁻¹ := by
  rw [orthogonalInvariant, wordExponent_nil, mul_zero, neg_zero, zpow_zero, one_mul,
    vectorFramedInvariant_unknot_so3]

/-- At `q = 1` the invariant `Q_N` of the unknot is `N`, the dimension of the vector
representation. -/
theorem orthogonalInvariant_unknot_at_one (N : ℕ) :
    orthogonalInvariant N (1 : K) 1 [] = N := by
  rw [orthogonalInvariant, wordExponent_nil, mul_zero, neg_zero, zpow_zero, one_mul,
    vectorFramedInvariant_nil, pow_one]
  simp

/-- The invariant `Q_N` does not see a positive curl: the closure of `σ₀` on two strands is an
unknot and has the invariant of the closure of the empty word on one strand. -/
theorem orthogonalInvariant_curl (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    orthogonalInvariant N q 2 [(0, true)] = orthogonalInvariant N q 1 [] := by
  have he : wordExponent ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 := rfl
  rw [orthogonalInvariant, orthogonalInvariant, he, wordExponent_nil,
    vectorFramedInvariant_pos_curl 1 N q hq hz (Or.inl rfl), ← mul_assoc, ← zpow_add₀ hq]
  simp

/-- The invariant `Q_N` does not see a negative curl either. -/
theorem orthogonalInvariant_curl_inv (N : ℕ) (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    orthogonalInvariant N q 2 [(0, false)] = orthogonalInvariant N q 1 [] := by
  have he : wordExponent ([(0, false)] : List (Fin (2 - 1) × Bool)) = -1 := rfl
  rw [orthogonalInvariant, orthogonalInvariant, he, wordExponent_nil,
    vectorFramedInvariant_neg_curl 1 N q hq hz (Or.inl rfl), ← mul_assoc, ← zpow_add₀ hq]
  simp

/-- The invariant `Q_3` of the Hopf link, the closure of `σ₀ σ₀` on two strands, is
`q⁻⁴ (q + 1 + q⁻¹) (q³ + 1 + q⁻³)`. -/
theorem orthogonalInvariant_hopf_so3 (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    orthogonalInvariant 3 q 2 [(0, true), (0, true)] =
      q⁻¹ ^ 4 * (q + 1 + q⁻¹) * (q ^ 3 + 1 + q⁻¹ ^ 3) := by
  have he : wordExponent ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = 2 := rfl
  rw [orthogonalInvariant, he, vectorFramedInvariant_hopf 1 3 q hq hz (Or.inl rfl), vectorLoop,
    vectorTwist]
  have hz' : q - q⁻¹ ≠ 0 := by
    intro h0
    apply hz
    have : q ^ 2 - 1 = q * (q - q⁻¹) := by field_simp
    rw [this, h0, mul_zero]
  simp only [Units.val_one, Int.cast_one, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

/-- The invariant `Q_3` separates the Hopf link from the unlink with two components: at `q = 2`
the closure of `σ₀ σ₀` on two strands has `Q_3 = 511 / 256`, and the closure of the empty word on
two strands has `Q_3 = 49 / 4`. -/
theorem orthogonalInvariant_hopf_unlink_so3 :
    orthogonalInvariant 3 (2 : ℚ) 2 [(0, true), (0, true)] = 511 / 256 ∧
      orthogonalInvariant 3 (2 : ℚ) 2 [] = 49 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [orthogonalInvariant_hopf_so3 (2 : ℚ) (by norm_num) (by norm_num)]
    norm_num
  · rw [orthogonalInvariant_unlink, orthogonalInvariant_unknot_so3]
    norm_num

/-- The invariant `Q_N` is invariant under the Markov moves: Markov equivalent braids, whose
closures are isotopic oriented links, have the same invariant. -/
theorem orthogonalInvariant_markovEquiv (N : ℕ) (q : ℂ) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    {m m' : ℕ} (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
    (hm : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    orthogonalInvariant N q m w = orthogonalInvariant N q m' w' :=
  orthogonalInvariant_markov N q hq hz w w' hm

/-- The invariant `Q_N` is Turaev's invariant of an enhanced Yang–Baxter operator: over the
complex numbers there is such an operator on the space with basis `e₀, …, e_{N-1}` whose
`R`-matrix has the matrix `vectorBraiding 1 N q` in the basis `e_a ⊗ e_b`, whose enhancement is
`K_{-2ρ}`, whose scalars are `q ^ (N - 1)` and `1`, and whose invariant on the braid of a word is
`Q_N` of the word. -/
theorem orthogonalInvariant_eq_turaev (N : ℕ) (q : ℂ) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    ∃ E : EnhancedYangBaxterOperator (Fin N → ℂ),
      LinearMap.toMatrix ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
          ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) E.R.toLinearMap =
        vectorBraiding 1 N q ∧
      LinearMap.toMatrix' E.μ.toLinearMap = Matrix.diagonal (fun i => q ^ (-vectorRho 1 N i)) ∧
      (E.a : ℂ) = q ^ ((N : ℤ) - 1) ∧ E.b = 1 ∧
      ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
        orthogonalInvariant N q m w = E.invariant (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  refine ⟨vectorOperator 1 N q hq hz (Or.inl rfl), ?_, ?_, ?_,
    vectorOperator_b 1 N q hq hz (Or.inl rfl), orthogonalInvariant_eq_invariant N q hq hz⟩
  · rw [show (vectorOperator 1 N q hq hz (Or.inl rfl)).R.toLinearMap =
      Matrix.toLin ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N)))
        ((Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))) (vectorBraiding 1 N q)
      from vectorOperator_R 1 N q hq hz (Or.inl rfl)]
    exact LinearMap.toMatrix_toLin _ _ _
  · rw [vectorOperator_μ, LinearMap.toMatrix'_toLin']
  · rw [vectorOperator_a, Units.val_one]

/-- The invariant `Q_N` differs from the framed invariant: for `so_3` and `q = 2` the closure
of `σ₀` on two strands has `Q_3 = 7 / 2`, and the framed invariant `14`. -/
theorem orthogonalInvariant_ne_framed :
    orthogonalInvariant 3 (2 : ℚ) 2 [(0, true)] ≠
      vectorFramedInvariant 1 3 (2 : ℚ) 2 [(0, true)] := by
  rw [orthogonalInvariant_curl 3 (2 : ℚ) (by norm_num) (by norm_num), orthogonalInvariant,
    wordExponent_nil, mul_zero, neg_zero, zpow_zero, one_mul,
    vectorFramedInvariant_pos_curl 1 3 (2 : ℚ) (by norm_num) (by norm_num) (Or.inl rfl),
    vectorFramedInvariant_unknot_so3]
  norm_num

end VectorRepSanity

end YangBaxter
