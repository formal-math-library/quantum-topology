import Canon.Skein.Cluster.FockGoncharov.ExchangeMonomial

/-!
# Tests for the monomials `A⁺_k` and `A⁻_k` of a seed

The exponents are the entries `ε_ki` of an integral row; the two monomials have disjoint sets of
variables; their quotient is `∏_j A_j ^ ε_kj`, the monomial of `p^*(e_k) = ∑_j ε_kj f_j`; and the
values are computed for the seed `B₂`, for a seed of rank three, for a frozen index with an
integral row and for a row that is not integral.
-/

noncomputable section

open Module

namespace ClusterEnsemble.MonomialSanity

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]

/-! ### The exponents -/

/-- `[e_i, e_j] = (e_i, e_j) d_j`. -/
theorem bracket_basis (s : LatticeSeed I Λ) (i j : I) :
    s.bracket (s.basis i) (s.basis j) = s.form (s.basis i) (s.basis j) * s.d j := by
  rw [LatticeSeed.bracket, LinearMap.compl₂_apply, Basis.constr_basis, map_zsmul, zsmul_eq_mul,
    mul_comm]

/-- When `ε_ki` is an integer, the exponent is `ε_ki`. -/
theorem rowExponent_cast (s : LatticeSeed I Λ) (k i : I)
    (h : ∃ n : ℤ, s.bracket (s.basis k) (s.basis i) = n) :
    (s.rowExponent k i : ℚ) = s.bracket (s.basis k) (s.basis i) := by
  obtain ⟨n, hn⟩ := h
  rw [LatticeSeed.rowExponent, hn, Int.floor_intCast]

/-- The exponent is the only integer equal to `ε_ki`. -/
theorem rowExponent_eq (s : LatticeSeed I Λ) (k i : I) (n : ℤ)
    (h : s.bracket (s.basis k) (s.basis i) = n) : s.rowExponent k i = n := by
  rw [LatticeSeed.rowExponent, h, Int.floor_intCast]

/-- The rows of the non-frozen indices are integral: there the exponents are the `ε_ki`. -/
theorem rowExponent_cast_of_not_frozen (s : LatticeSeed I Λ) {k : I} (hk : k ∉ s.frozen) (i : I) :
    (s.rowExponent k i : ℚ) = s.form (s.basis k) (s.basis i) * s.d i := by
  rw [rowExponent_cast s k i (by simpa only [bracket_basis] using s.integral k i fun h => hk h.1),
    bracket_basis]

/-- `ε_kk = 0`: the variable `A_k` occurs in neither monomial. -/
theorem rowExponent_self (s : LatticeSeed I Λ) (k : I) : s.rowExponent k k = 0 := by
  have h : s.form (s.basis k) (s.basis k) = 0 := by
    have := s.form_skew (s.basis k) (s.basis k)
    linarith
  exact rowExponent_eq s k k 0 (by rw [bracket_basis, h, zero_mul, Int.cast_zero])

/-- The sign of the exponent is the sign of `ε_ki`. -/
theorem rowExponent_pos_iff (s : LatticeSeed I Λ) (k i : I)
    (h : ∃ n : ℤ, s.bracket (s.basis k) (s.basis i) = n) :
    0 < s.rowExponent k i ↔ 0 < s.bracket (s.basis k) (s.basis i) := by
  rw [← rowExponent_cast s k i h, Int.cast_pos]

/-! ### The monomials as products over the positive and over the negative entries -/

/-- `A⁺_k` is the product of the `A_i ^ ε_ki` over the `i` with `ε_ki > 0`. -/
theorem aPlusMonomial_eq_prod_filter [DecidableEq I] (s : LatticeSeed I Λ) {M : Type*}
    [CommMonoid M] (k : I) (A : I → M) :
    s.aPlusMonomial k A =
      ∏ i ∈ Finset.univ.filter (fun i => 0 < s.rowExponent k i), A i ^ (s.rowExponent k i).toNat := by
  rw [LatticeSeed.aPlusMonomial, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]

/-- `A⁻_k` is the product of the `A_i ^ (-ε_ki)` over the `i` with `ε_ki < 0`. -/
theorem aMinusMonomial_eq_prod_filter [DecidableEq I] (s : LatticeSeed I Λ) {M : Type*}
    [CommMonoid M] (k : I) (A : I → M) :
    s.aMinusMonomial k A =
      ∏ i ∈ Finset.univ.filter (fun i => s.rowExponent k i < 0),
        A i ^ (-s.rowExponent k i).toNat := by
  rw [LatticeSeed.aMinusMonomial, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [Int.toNat_of_nonpos (by omega), pow_zero]

/-- No variable occurs in both monomials. -/
theorem toNat_rowExponent_disjoint (s : LatticeSeed I Λ) (k i : I) :
    (s.rowExponent k i).toNat = 0 ∨ (-s.rowExponent k i).toNat = 0 := by
  omega

/-- The two exponents of `A_i` differ by `ε_ki`. -/
theorem toNat_rowExponent_sub (s : LatticeSeed I Λ) (k i : I) :
    ((s.rowExponent k i).toNat : ℤ) - ((-s.rowExponent k i).toNat : ℤ) = s.rowExponent k i := by
  omega

/-- `A⁺_k / A⁻_k = ∏_j A_j ^ ε_kj`, in any commutative group. -/
theorem aPlusMonomial_div_aMinusMonomial (s : LatticeSeed I Λ) {G : Type*} [CommGroup G] (k : I)
    (A : I → G) :
    s.aPlusMonomial k A / s.aMinusMonomial k A = ∏ j, A j ^ s.rowExponent k j := by
  rw [LatticeSeed.aPlusMonomial, LatticeSeed.aMinusMonomial, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub, toNat_rowExponent_sub]

/-- For an integral row, `p^*(e_k) = ∑_j (e_k, e_j) e_j^* = ∑_j ε_kj f_j`: the exponents of
`A⁺_k / A⁻_k` are the coordinates of `p^*(e_k)` in the basis `f_j` of `Λ°`. -/
theorem form_basis_eq_sum_quasidual (s : LatticeSeed I Λ) (k : I)
    (hk : ∀ i, ∃ n : ℤ, s.bracket (s.basis k) (s.basis i) = n) :
    s.form (s.basis k) = ∑ j, s.rowExponent k j • s.quasidual j := by
  classical
  refine s.basis.ext fun i => ?_
  have hi : (s.d i : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos i).ne'
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LatticeSeed.quasidual,
    LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    Algebra.linearMap_apply, smul_eq_mul, zsmul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ i) h),
    rowExponent_cast s k i (hk i), bracket_basis]
  simp only [↓reduceIte, algebraMap_int_eq, Int.cast_one, eq_intCast, mul_one]
  field_simp

/-- For an integral row, `p^*(e_k)` lies in the lattice `Λ°`. -/
theorem form_basis_mem_quasidualLattice (s : LatticeSeed I Λ) (k : I)
    (hk : ∀ i, ∃ n : ℤ, s.bracket (s.basis k) (s.basis i) = n) :
    s.form (s.basis k) ∈ s.quasidualLattice := by
  rw [form_basis_eq_sum_quasidual s k hk]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-! ### Monomials: compatibility with products and homomorphisms -/

/-- `A⁺_k` is a monomial: it is multiplicative in the family of the variables. -/
theorem aPlusMonomial_mul (s : LatticeSeed I Λ) {M : Type*} [CommMonoid M] (k : I) (A B : I → M) :
    s.aPlusMonomial k (A * B) = s.aPlusMonomial k A * s.aPlusMonomial k B := by
  simp only [LatticeSeed.aPlusMonomial, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

/-- `A⁻_k` is a monomial: it is multiplicative in the family of the variables. -/
theorem aMinusMonomial_mul (s : LatticeSeed I Λ) {M : Type*} [CommMonoid M] (k : I)
    (A B : I → M) :
    s.aMinusMonomial k (A * B) = s.aMinusMonomial k A * s.aMinusMonomial k B := by
  simp only [LatticeSeed.aMinusMonomial, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

/-- A homomorphism of monoids carries `A⁺_k` and `A⁻_k` to the same monomials in the images. -/
theorem map_aPlusMonomial (s : LatticeSeed I Λ) {M N : Type*} [CommMonoid M] [CommMonoid N]
    (f : M →* N) (k : I) (A : I → M) :
    f (s.aPlusMonomial k A) = s.aPlusMonomial k (f ∘ A) ∧
      f (s.aMinusMonomial k A) = s.aMinusMonomial k (f ∘ A) := by
  simp only [LatticeSeed.aPlusMonomial, LatticeSeed.aMinusMonomial, map_prod, map_pow,
    Function.comp_apply, and_self]

/-! ### The monomials of the coordinate form of the seed -/

/-- For a non-frozen `k` the monomials are those of the seed `(I, I₀, ε, d)` in coordinate
form. -/
theorem aPlusMonomial_eq_toSeed_aPlus [DecidableEq I] (s : LatticeSeed I Λ) {M : Type*}
    [CommMonoid M] (k : I) (hk : k ∉ s.frozen) (A : I → M) :
    s.aPlusMonomial k A = s.toSeed.aPlus k (Seed.integral_row hk) A ∧
      s.aMinusMonomial k A = s.toSeed.aMinus k (Seed.integral_row hk) A := by
  have h (i : I) : s.rowExponent k i = s.toSeed.exchangeExponent k (Seed.integral_row hk) i :=
    rowExponent_eq s k i _
      ((bracket_basis s k i).trans (Seed.exchangeExponent_cast s.toSeed k (Seed.integral_row hk) i).symm)
  simp only [LatticeSeed.aPlusMonomial, LatticeSeed.aMinusMonomial, Seed.aPlus, Seed.aMinus, h,
    and_self]

/-! ### Values -/

/-- The seed `(I, I₀, ε, d)` on two indices with `ε = (0, a; b, 0)`, for `a d₀ = -b d₁`. -/
def rankTwo (F : Set (Fin 2)) (a b : ℚ) (d₀ d₁ : ℤ) (h₀ : 0 < d₀) (h₁ : 0 < d₁)
    (hg : (Finset.univ : Finset (Fin 2)).gcd ![d₀, d₁] = 1) (hab : a * d₀ = -(b * d₁))
    (hint : ¬ (0 ∈ F ∧ 1 ∈ F) → ∃ m n : ℤ, a = m ∧ b = n) : Seed (Fin 2) where
  frozen := F
  ε := !![0, a; b, 0]
  ε_int i j h := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · obtain ⟨m, -, hm, -⟩ := hint h; exact ⟨m, by simp [hm]⟩
    · obtain ⟨-, n, -, hn⟩ := hint fun h' => h ⟨h'.2, h'.1⟩; exact ⟨n, by simp [hn]⟩
    · exact ⟨0, by simp⟩
  d := ![d₀, d₁]
  d_pos i := by fin_cases i <;> simpa
  gcd_d _ := hg
  skew i j := by
    have h0 : (d₀ : ℚ) ≠ 0 := by exact_mod_cast h₀.ne'
    have h1 : (d₁ : ℚ) ≠ 0 := by exact_mod_cast h₁.ne'
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith

/-- `(e_i, e_j) = ε_ij / d_j` and `[e_i, e_j] = ε_ij` on the lattice seed `ℤ[I]` of
`(I, I₀, ε, d)`. -/
theorem toLatticeSeed_form_bracket [DecidableEq I] (t : Seed I) (i j : I) :
    t.toLatticeSeed.form (t.toLatticeSeed.basis i) (t.toLatticeSeed.basis j) = t.ε i j / t.d j ∧
      t.toLatticeSeed.bracket (t.toLatticeSeed.basis i) (t.toLatticeSeed.basis j) = t.ε i j := by
  have h : t.toLatticeSeed.form (t.toLatticeSeed.basis i) (t.toLatticeSeed.basis j) =
      t.ε i j / t.d j := by
    simp only [Seed.toLatticeSeed, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply,
      Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨h, ?_⟩
  rw [bracket_basis, h]
  exact div_mul_cancel₀ _ (by exact_mod_cast (t.d_pos j).ne')

/-- On two indices, with `ε₀₁ = n` an integer: `A⁺₀ = A₁ ^ n` for `n ≥ 0` and `A⁻₀ = A₁ ^ (-n)`
for `n ≤ 0`. -/
theorem aMonomial_zero_of_two (s : LatticeSeed (Fin 2) Λ) {M : Type*} [CommMonoid M]
    (A : Fin 2 → M) (n : ℤ) (h : s.bracket (s.basis 0) (s.basis 1) = n) :
    s.aPlusMonomial 0 A = A 1 ^ n.toNat ∧ s.aMinusMonomial 0 A = A 1 ^ (-n).toNat := by
  simp only [LatticeSeed.aPlusMonomial, LatticeSeed.aMinusMonomial, Fin.prod_univ_two,
    rowExponent_self, rowExponent_eq s 0 1 n h, Int.toNat_zero, neg_zero, pow_zero, one_mul,
    and_self]

/-- On two indices, with `ε₁₀ = n` an integer: `A⁺₁ = A₀ ^ n` for `n ≥ 0` and `A⁻₁ = A₀ ^ (-n)`
for `n ≤ 0`. -/
theorem aMonomial_one_of_two (s : LatticeSeed (Fin 2) Λ) {M : Type*} [CommMonoid M]
    (A : Fin 2 → M) (n : ℤ) (h : s.bracket (s.basis 1) (s.basis 0) = n) :
    s.aPlusMonomial 1 A = A 0 ^ n.toNat ∧ s.aMinusMonomial 1 A = A 0 ^ (-n).toNat := by
  simp only [LatticeSeed.aPlusMonomial, LatticeSeed.aMinusMonomial, Fin.prod_univ_two,
    rowExponent_self, rowExponent_eq s 1 0 n h, Int.toNat_zero, neg_zero, pow_zero, mul_one,
    and_self]

/-- The seed `B₂`: `d = (1, 2)`, `(e₀, e₁) = 1`, so `ε₀₁ = 2` and `ε₁₀ = -1`. At `A = (3, 5)`:
`A⁺₀ = A₁² = 25`, `A⁻₀ = 1`, `A⁺₁ = 1`, `A⁻₁ = A₀ = 3`. -/
theorem aMonomial_b2 : ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    s.d = ![1, 2] ∧ s.form (s.basis 0) (s.basis 1) = 1 ∧
      s.aPlusMonomial 0 (![3, 5] : Fin 2 → ℕ) = 25 ∧ s.aMinusMonomial 0 (![3, 5] : Fin 2 → ℕ) = 1 ∧
      s.aPlusMonomial 1 (![3, 5] : Fin 2 → ℕ) = 1 ∧ s.aMinusMonomial 1 (![3, 5] : Fin 2 → ℕ) = 3 := by
  let t : Seed (Fin 2) := rankTwo ∅ 2 (-1) 1 2 one_pos two_pos (by decide) (by norm_num)
    fun _ => ⟨2, -1, by norm_num, by norm_num⟩
  have h01 : t.toLatticeSeed.bracket (t.toLatticeSeed.basis 0) (t.toLatticeSeed.basis 1) =
      (2 : ℤ) := by rw [(toLatticeSeed_form_bracket t 0 1).2]; norm_num [t, rankTwo]
  have h10 : t.toLatticeSeed.bracket (t.toLatticeSeed.basis 1) (t.toLatticeSeed.basis 0) =
      (-1 : ℤ) := by rw [(toLatticeSeed_form_bracket t 1 0).2]; norm_num [t, rankTwo]
  refine ⟨t.toLatticeSeed, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(toLatticeSeed_form_bracket t 0 1).1]; norm_num [t, rankTwo]
  · rw [(aMonomial_zero_of_two _ _ 2 h01).1]; decide
  · rw [(aMonomial_zero_of_two _ _ 2 h01).2]; decide
  · rw [(aMonomial_one_of_two _ _ (-1) h10).1]; decide
  · rw [(aMonomial_one_of_two _ _ (-1) h10).2]; decide

/-- A frozen index whose row is integral: `I₀ = {0}`, `d = (1, 1)`, `(e₀, e₁) = 3`. At
`A = (2, 5)`: `A⁺₀ = A₁³ = 125` and `A⁻₀ = 1`. -/
theorem aMonomial_frozen : ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    s.frozen = {0} ∧ s.d = ![1, 1] ∧ s.form (s.basis 0) (s.basis 1) = 3 ∧
      s.aPlusMonomial 0 (![2, 5] : Fin 2 → ℕ) = 125 ∧
      s.aMinusMonomial 0 (![2, 5] : Fin 2 → ℕ) = 1 := by
  let t : Seed (Fin 2) := rankTwo {0} 3 (-3) 1 1 one_pos one_pos (by decide) (by norm_num)
    fun _ => ⟨3, -3, by norm_num, by norm_num⟩
  have h01 : t.toLatticeSeed.bracket (t.toLatticeSeed.basis 0) (t.toLatticeSeed.basis 1) =
      (3 : ℤ) := by rw [(toLatticeSeed_form_bracket t 0 1).2]; norm_num [t, rankTwo]
  refine ⟨t.toLatticeSeed, rfl, rfl, ?_, ?_, ?_⟩
  · rw [(toLatticeSeed_form_bracket t 0 1).1]; norm_num [t, rankTwo]
  · rw [(aMonomial_zero_of_two _ _ 3 h01).1]; decide
  · rw [(aMonomial_zero_of_two _ _ 3 h01).2]; decide

/-- A row that is not integral (both indices frozen, `d = (1, 1)`, `(e₀, e₁) = 1/2`): the
exponents are read off from `⌊1/2⌋ = 0` and `⌊-1/2⌋ = -1`. At `A = (3, 5)`: `A⁺₀ = A⁻₀ = 1`,
`A⁺₁ = 1` and `A⁻₁ = A₀ = 3`. -/
theorem aMonomial_not_integral : ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    s.frozen = Set.univ ∧ s.d = ![1, 1] ∧ s.form (s.basis 0) (s.basis 1) = 1 / 2 ∧
      s.aPlusMonomial 0 (![3, 5] : Fin 2 → ℕ) = 1 ∧ s.aMinusMonomial 0 (![3, 5] : Fin 2 → ℕ) = 1 ∧
      s.aPlusMonomial 1 (![3, 5] : Fin 2 → ℕ) = 1 ∧ s.aMinusMonomial 1 (![3, 5] : Fin 2 → ℕ) = 3 := by
  let t : Seed (Fin 2) := rankTwo Set.univ (1 / 2) (-(1 / 2)) 1 1 one_pos one_pos (by decide)
    (by norm_num) fun h => absurd ⟨Set.mem_univ _, Set.mem_univ _⟩ h
  have e01 : t.toLatticeSeed.rowExponent 0 1 = 0 := by
    rw [LatticeSeed.rowExponent, (toLatticeSeed_form_bracket t 0 1).2]; norm_num [t, rankTwo]
  have e10 : t.toLatticeSeed.rowExponent 1 0 = -1 := by
    rw [LatticeSeed.rowExponent, (toLatticeSeed_form_bracket t 1 0).2]
    norm_num [t, rankTwo, Int.floor_eq_iff]
  refine ⟨t.toLatticeSeed, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(toLatticeSeed_form_bracket t 0 1).1]; norm_num [t, rankTwo]
  all_goals
    simp only [LatticeSeed.aPlusMonomial, LatticeSeed.aMinusMonomial, Fin.prod_univ_two,
      rowExponent_self, e01, e10]
    norm_num

/-- The exchange matrix of the seed of rank three used below. -/
def rankThreeInt : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, -2; -1, 0, 3; 2, -3, 0]

/-- A seed on three indices with `d = (1, 1, 1)` and `ε = (0, 1, -2; -1, 0, 3; 2, -3, 0)`. -/
def rankThree : Seed (Fin 3) where
  frozen := ∅
  ε := rankThreeInt.map (↑)
  ε_int i j _ := ⟨rankThreeInt i j, rfl⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [rankThreeInt]

/-- A row with entries of both signs: `ε₀₁ = 1` and `ε₀₂ = -2` give `A⁺₀ = A₁` and `A⁻₀ = A₂²`;
at `A = (2, 3, 5)` these are `3` and `25`. -/
theorem aMonomial_rankThree : ∃ s : LatticeSeed (Fin 3) (Fin 3 → ℤ),
    (∀ i, s.d i = 1) ∧ s.form (s.basis 0) (s.basis 1) = 1 ∧ s.form (s.basis 0) (s.basis 2) = -2 ∧
      s.aPlusMonomial 0 (![2, 3, 5] : Fin 3 → ℕ) = 3 ∧
      s.aMinusMonomial 0 (![2, 3, 5] : Fin 3 → ℕ) = 25 := by
  have h01 : rankThree.ε 0 1 = ((1 : ℤ) : ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) (by decide : rankThreeInt 0 1 = 1)
  have h02 : rankThree.ε 0 2 = ((-2 : ℤ) : ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) (by decide : rankThreeInt 0 2 = -2)
  have hd (i : Fin 3) : (rankThree.d i : ℚ) = 1 := Int.cast_one
  have e01 : rankThree.toLatticeSeed.rowExponent 0 1 = 1 :=
    rowExponent_eq _ 0 1 1 (by rw [(toLatticeSeed_form_bracket rankThree 0 1).2, h01])
  have e02 : rankThree.toLatticeSeed.rowExponent 0 2 = -2 :=
    rowExponent_eq _ 0 2 (-2) (by rw [(toLatticeSeed_form_bracket rankThree 0 2).2, h02])
  refine ⟨rankThree.toLatticeSeed, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [(toLatticeSeed_form_bracket rankThree 0 1).1, h01, hd]; norm_num
  · rw [(toLatticeSeed_form_bracket rankThree 0 2).1, h02, hd]; norm_num
  all_goals
    simp only [LatticeSeed.aPlusMonomial, LatticeSeed.aMinusMonomial, Fin.prod_univ_three,
      rowExponent_self, e01, e02]
    decide

/-- The two monomials are different things: for `B₂`-like data (`ε₀₁ = 2`) and `A₁ = 5`,
`A⁺₀ = 25` while `A⁻₀ = 1`; and `A⁺₀` is not `∏_j A_j ^ |ε₀ⱼ|` when the row has a negative
entry. -/
theorem aPlusMonomial_ne_aMinusMonomial (s : LatticeSeed (Fin 2) Λ)
    (h : s.bracket (s.basis 0) (s.basis 1) = (2 : ℤ)) :
    s.aPlusMonomial 0 (![3, 5] : Fin 2 → ℕ) ≠ s.aMinusMonomial 0 (![3, 5] : Fin 2 → ℕ) := by
  rw [(aMonomial_zero_of_two s _ 2 h).1, (aMonomial_zero_of_two s _ 2 h).2]
  decide

end ClusterEnsemble.MonomialSanity

end
