/-
Tests for the values of the Hopf link and of the chains of unknots.
-/
import Canon.Published.QuantumGroup.HopfLink
import Canon.AffineSl2.ModularInvariant.Sanity
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.Racah
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Lemmas.Verlinde.TypeA2
import Canon.Published.QuantumGroup.SMatrixNumerator.Sanity

/-!
# Tests for the values of the Hopf link and of the chains of unknots

The value of the Hopf link is symmetric, it is the quantum dimension if one colour is trivial, and
for `sl₂` it is a quantum integer. The twists satisfy the balancing relation. For `sl₂` at level `k`
the values are given by the modular matrices `S` and `T` of affine `sl₂`: for a chain one gets the
entry of `S T^a₁ S T^a₂ ⋯ T^aₙ S` at the vacuum. An unknot with the framing `0` at the end of a
chain cancels its neighbour. At level `1` the surgeries on the unknot have the values `1 + i ^ n`,
and for `SU(3)` at level `1` the values of the Hopf link are cube roots of unity.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.CartanDatum

namespace HopfLinkSanity

open SMatrixNumeratorSanity

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K] (s : Kˣ)

/-- The value of the Hopf link is symmetric in the two colours. -/
theorem hopfLinkValue_comm (x y : I → ℤ) : hopfLinkValue C s x y = hopfLinkValue C s y x := by
  rw [hopfLinkValue, hopfLinkValue, sMatrixNumerator_comm]

/-- With the trivial colour on both components the Hopf link has the value `1`, unless the
alternating sum at `ρ` is `0`. -/
theorem hopfLinkValue_zero_zero (h : sMatrixNumerator C s C.rho C.rho ≠ 0) :
    hopfLinkValue C s 0 0 = 1 := by
  rw [hopfLinkValue, zero_add, div_self h]

/-- If one component of the Hopf link has the trivial colour, the value is the quantum dimension
of the other colour, the quotient of Weyl's products over the positive roots. -/
theorem hopfLinkValue_zero_right (hC : C.IsFiniteType) (x : I → ℤ) :
    hopfLinkValue C s x 0 =
      ∏ β ∈ hC.finite_positiveRoots.toFinset,
        ((((s ^ C.index) ^ C.form β (x + C.rho) : Kˣ) : K) -
          ((s ^ C.index) ^ (-C.form β (x + C.rho)) : Kˣ)) /
        ((((s ^ C.index) ^ C.form β C.rho : Kˣ) : K) -
          ((s ^ C.index) ^ (-C.form β C.rho) : Kˣ)) := by
  rw [hopfLinkValue, zero_add, sMatrixNumerator_rho C s hC, sMatrixNumerator_rho C s hC,
    Finset.prod_div_distrib]

end General

section RankOne

variable {K : Type*} [Field K] (s : Kˣ)

/-- For `sl₂` the Hopf link with the colours `a` and `b` has the value `[(a + 1) (b + 1)]`, the
quantum integer at `q = s ^ 2`. -/
theorem hopfLinkValue_typeA1 (a b : ℤ) :
    hopfLinkValue (typeA 1) s (fun _ => a) (fun _ => b) =
      (((s ^ 2) ^ ((a + 1) * (b + 1)) : Kˣ) - ((s ^ 2) ^ (-((a + 1) * (b + 1))) : Kˣ) : K) /
        ((s ^ 2 : Kˣ) - (s ^ 2 : Kˣ)⁻¹) := by
  rw [hopfLinkValue, sMatrixNumerator_typeA_one, sMatrixNumerator_typeA_one]
  simp [rho]

/-- For `sl₂` the twist of the colour `a` is `q ^ (a (a + 2) / 2) = s ^ (a (a + 2))`. -/
theorem twistScalar_typeA1 (a : ℤ) :
    twistScalar (typeA 1) s (fun _ => a) = s ^ (a * (a + 2)) := by
  rw [twistScalar, Verlinde.TypeA1.scaledWeightForm_eq]
  simp [rho]

/-- The twists and the Hopf link satisfy the balancing relation of a ribbon category: for `sl₂`
the colours `a` and `1` give the colours `a + 1` and `a - 1`. -/
theorem twistScalar_mul_hopfLinkValue_typeA1 (a : ℤ) :
    ((twistScalar (typeA 1) s (fun _ => a) : Kˣ) : K) *
        (twistScalar (typeA 1) s (fun _ => 1) : Kˣ) *
          hopfLinkValue (typeA 1) s (fun _ => a) (fun _ => 1) =
      (twistScalar (typeA 1) s (fun _ => a + 1) : Kˣ) *
          hopfLinkValue (typeA 1) s (fun _ => a + 1) (fun _ => 0) +
        (twistScalar (typeA 1) s (fun _ => a - 1) : Kˣ) *
          hopfLinkValue (typeA 1) s (fun _ => a - 1) (fun _ => 0) := by
  simp only [hopfLinkValue_typeA1, twistScalar_typeA1, mul_div_assoc', ← add_div, mul_sub,
    ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  ring_nf

end RankOne

section Level

open Complex Matrix AffineSl2

open scoped Real

/-- The root of unity `exp (π i / (2 (k + 2)))`, whose square is the parameter `q` of `sl₂` at
level `k`. -/
noncomputable def levelRoot (k : ℕ) : ℂˣ :=
  Units.mk0 (exp (π * I / (2 * (k + 2)))) (exp_ne_zero _)

/-- The powers of the root of unity of level `k`. -/
theorem coe_levelRoot_zpow (k : ℕ) (n : ℤ) :
    ((levelRoot k ^ n : ℂˣ) : ℂ) = exp (n * (π * I / (2 * (k + 2)))) := by
  rw [Units.val_zpow_eq_zpow_val, levelRoot, Units.val_mk0, ← exp_int_mul]

/-- For `sl₂` at level `k` the alternating sum is a sine. -/
theorem sMatrixNumerator_levelRoot (k : ℕ) (x y : Fin 1 → ℤ) :
    sMatrixNumerator (typeA 1) (levelRoot k) x y =
      2 * I * Complex.sin (π * (x 0 * y 0) / (k + 2)) := by
  have h0 (n : ℤ) : (levelRoot k ^ 2) ^ n = levelRoot k ^ (2 * n) := by
    rw [_root_.zpow_mul, zpow_ofNat]
  rw [sMatrixNumerator_typeA_one, h0, h0, coe_levelRoot_zpow, coe_levelRoot_zpow, Complex.sin]
  have h : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  have h1 : ((2 * (x 0 * y 0) : ℤ) : ℂ) * (π * I / (2 * (k + 2))) =
      π * (x 0 * y 0) / (k + 2) * I := by
    push_cast
    field_simp
  have h2 : ((2 * -(x 0 * y 0) : ℤ) : ℂ) * (π * I / (2 * (k + 2))) =
      -(π * (x 0 * y 0) / (k + 2)) * I := by
    push_cast
    field_simp
  rw [h1, h2]
  linear_combination (exp (π * (x 0 * y 0) / (k + 2) * I) -
    exp (-(π * (x 0 * y 0) / (k + 2)) * I)) * I_sq

/-- At level `k` the value of the Hopf link is the entry of the `S`-matrix, divided by the entry at
the vacuum. -/
theorem hopfLinkValue_levelRoot (k : ℕ) (a b : Fin (k + 1)) :
    hopfLinkValue (typeA 1) (levelRoot k) (fun _ => (a : ℤ)) (fun _ => (b : ℤ)) =
      sMatrix k a b / sMatrix k 0 0 := by
  have hr : ((Real.sqrt (2 / (k + 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  rw [hopfLinkValue, sMatrixNumerator_levelRoot, sMatrixNumerator_levelRoot,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero I_ne_zero), sMatrix, Matrix.of_apply,
    Matrix.of_apply, ofReal_mul, ofReal_mul, mul_div_mul_left _ _ hr, ofReal_sin, ofReal_sin]
  simp [rho]

/-- At level `k` the twist of a weight is its phase in the `T`-matrix, divided by the phase of the
vacuum. -/
theorem twistScalar_levelRoot (k : ℕ) (a : Fin (k + 1)) :
    ((twistScalar (typeA 1) (levelRoot k) (fun _ => (a : ℤ)) : ℂˣ) : ℂ) =
      tMatrix k a a / tMatrix k 0 0 := by
  have h : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  rw [twistScalar_typeA1, coe_levelRoot_zpow, tMatrix, diagonal_apply_eq, diagonal_apply_eq,
    ← exp_sub]
  congr 1
  push_cast [Fin.val_zero]
  field_simp
  ring

/-- At level `k` the square of `q` has the order `k + 2`. -/
theorem orderOf_levelRoot (k : ℕ) :
    orderOf (levelRoot k ^ (2 * (typeA 1).index)) = k + 2 := by
  rw [← orderOf_units, coe_levelRoot_zpow, Verlinde.TypeA1.index_eq]
  have h : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  have h1 := (isPrimitiveRoot_exp (k + 2) (k + 1).succ_ne_zero).eq_orderOf
  rw [h1]
  congr 2
  push_cast
  field_simp
  norm_num

/-- At level `k` the colours of `sl₂` are the weights `0, …, k`. -/
theorem finsum_alcove_levelRoot (k : ℕ) (f : (Fin 1 → ℤ) → ℂ) :
    ∑ᶠ y ∈ (typeA 1).alcove (orderOf (levelRoot k ^ (2 * (typeA 1).index))), f y =
      ∑ b : Fin (k + 1), f fun _ => (b : ℤ) := by
  have h : (typeA 1).alcove (k + 2) = Set.range fun (b : Fin (k + 1)) (_ : Fin 1) => (b : ℤ) := by
    ext x
    rw [alcove, typeA1_lacingNumber, if_pos (one_dvd _), Nat.div_one]
    refine (Verlinde.TypeA1.mem_alcoveLong (k + 2) x).trans ⟨fun hx => ?_, ?_⟩
    · refine ⟨⟨(x 0).toNat, by omega⟩, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact Int.toNat_of_nonneg hx.1
    · rintro ⟨b, rfl⟩
      have := b.isLt
      exact ⟨Int.natCast_nonneg _, by push_cast; omega⟩
  rw [orderOf_levelRoot, h, finsum_mem_range, finsum_eq_sum_of_fintype]
  intro a b hab
  exact Fin.ext (Int.natCast_inj.1 (congrFun hab 0))

/-- The entry of the `S`-matrix at the vacuum is not zero. -/
theorem sMatrix_zero_zero_ne_zero (k : ℕ) : sMatrix k 0 0 ≠ 0 := by
  have h : (1 : ℝ) < k + 2 := by
    have := k.cast_nonneg (α := ℝ)
    linarith
  rw [sMatrix, Matrix.of_apply, ofReal_ne_zero]
  refine mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
  · simp only [Fin.val_zero]
    positivity
  · simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, mul_one]
    exact div_lt_self Real.pi_pos h

/-- At level `k` the value of the chain with the framings `a₁, …, aₙ` is the entry of the matrix
`S T^a₁ S T^a₂ ⋯ T^aₙ S` in the column of the vacuum, up to the normalisation of `S` and `T`. -/
theorem chainLinkValue_levelRoot (k : ℕ) (l : List ℤ) (a : Fin (k + 1)) :
    chainLinkValue (typeA 1) (levelRoot k) l (fun _ => (a : ℤ)) =
      ((l.map fun n => sMatrix k * diagonal fun b => (tMatrix k b b / tMatrix k 0 0) ^ n).prod *
        sMatrix k) a 0 / sMatrix k 0 0 ^ (l.length + 1) := by
  induction l generalizing a with
  | nil =>
    rw [chainLinkValue, List.map_nil, List.prod_nil, one_mul, List.length_nil, zero_add, pow_one]
    exact hopfLinkValue_levelRoot k a 0
  | cons n l ih =>
    rw [chainLinkValue, finsum_alcove_levelRoot, List.map_cons, List.prod_cons, mul_assoc,
      Matrix.mul_apply, List.length_cons, pow_succ', ← div_div, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih, hopfLinkValue_levelRoot, Units.val_zpow_eq_zpow_val, twistScalar_levelRoot,
      mul_diagonal]
    ring

/-- An unknot with the framing `0` cancels its neighbour in a chain, the slam dunk: the framings
`0, n, a₁, …` give the value for the framings `a₁, …`, times the `n`-th power of the twist of the
first colour and the sum `(S_{0 0})⁻²` of the squares of the quantum dimensions. -/
theorem chainLinkValue_zero_cons_cons_levelRoot (k : ℕ) (n : ℤ) (l : List ℤ) (a : Fin (k + 1)) :
    chainLinkValue (typeA 1) (levelRoot k) (0 :: n :: l) (fun _ => (a : ℤ)) =
      (sMatrix k 0 0)⁻¹ ^ 2 *
        ((twistScalar (typeA 1) (levelRoot k) (fun _ => (a : ℤ)) ^ n : ℂˣ) : ℂ) *
          chainLinkValue (typeA 1) (levelRoot k) l (fun _ => (a : ℤ)) := by
  have h0 : (diagonal fun b => (tMatrix k b b / tMatrix k 0 0) ^ (0 : ℤ)) =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
    simp
  rw [chainLinkValue_levelRoot, chainLinkValue_levelRoot, List.map_cons, List.map_cons,
    List.prod_cons, List.prod_cons, h0, mul_one, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc,
    sMatrix_mul_self, one_mul, diagonal_mul, Units.val_zpow_eq_zpow_val, twistScalar_levelRoot,
    List.length_cons, List.length_cons]
  have := sMatrix_zero_zero_ne_zero k
  field_simp
  ring

/-- One unknot with the framing `0`, the surgery that makes the product of a circle and a sphere,
has at level `k` the value `(k + 2) / (2 sin² (π / (k + 2)))`. -/
theorem chainLinkValue_zero_levelRoot (k : ℕ) :
    chainLinkValue (typeA 1) (levelRoot k) [0] 0 =
      (((k + 2) / (2 * Real.sin (π / (k + 2)) ^ 2) : ℝ) : ℂ) := by
  have h := chainLinkValue_levelRoot k [0] 0
  have h0 : (diagonal fun b => (tMatrix k b b / tMatrix k 0 0) ^ (0 : ℤ)) =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
    simp
  rw [List.map_singleton, List.prod_singleton, h0, mul_one, sMatrix_mul_self, one_apply_eq,
    List.length_singleton, sMatrix, Matrix.of_apply, ← ofReal_pow, ← ofReal_one, ← ofReal_div] at h
  refine Eq.trans (congrArg _ (funext fun _ => ?_)) (h.trans (congrArg _ ?_))
  · simp
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp
    field_simp

/-- At level `1` an unknot with the framing `n` has the value `1 + i ^ n`.  It is `0` for the
framing `2`, the surgery that makes the real projective space. -/
theorem chainLinkValue_levelRoot_one (n : ℤ) :
    chainLinkValue (typeA 1) (levelRoot 1) [n] 0 = 1 + I ^ n := by
  have h2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (Real.sqrt_pos.2 two_pos) two_pos).ne'
  have hS : ∀ a b : Fin 2, sMatrix 1 a b / sMatrix 1 0 0 = !![1, 1; 1, -1] a b := by
    intro a b
    rw [sMatrix_level_one, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ h2]
    simp
  have hT : ((twistScalar (typeA 1) (levelRoot 1) (fun _ => 1) : ℂˣ) : ℂ) = I := by
    rw [twistScalar_typeA1, coe_levelRoot_zpow]
    refine Eq.trans (congrArg exp ?_) exp_pi_div_two_mul_I
    push_cast
    ring
  have h0 : (0 : Fin 1 → ℤ) = fun _ => (((0 : Fin 2) : ℕ) : ℤ) := rfl
  rw [chainLinkValue, finsum_alcove_levelRoot, Fin.sum_univ_two]
  simp only [chainLinkValue, h0, hopfLinkValue_levelRoot, hS]
  simp [hT, twistScalar_typeA1 (levelRoot 1) 0]

end Level

section SpecialUnitaryThree

open Complex

open scoped Real

/-- For `sl₃` the alternating sum has six terms. -/
theorem sMatrixNumerator_typeA2 (s : ℂˣ) (a b c d : ℤ) :
    sMatrixNumerator (typeA 2) s ![a, b] ![c, d] =
      (s : ℂ) ^ (2 * ((2 * a + b) * c + (a + 2 * b) * d)) -
        (s : ℂ) ^ (2 * (-(2 * a + b) * c + (a + 2 * b) * (c + d))) -
        (s : ℂ) ^ (2 * ((2 * a + b) * (c + d) - (a + 2 * b) * d)) +
        (s : ℂ) ^ (2 * (-(2 * a + b) * (c + d) + (a + 2 * b) * c)) +
        (s : ℂ) ^ (2 * ((2 * a + b) * d - (a + 2 * b) * (c + d))) -
        (s : ℂ) ^ (2 * (-(2 * a + b) * d - (a + 2 * b) * c)) := by
  have hC : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  rw [sMatrixNumerator, (typeA 2).finsum_weylGroup_of_typeA2 hC (fun w =>
    ((LinearEquiv.det w : ℤˣ) : ℤ) * ((s ^ (2 * (typeA 2).scaledWeightForm ![a, b] (w ![c, d])) :
      ℂˣ) : ℂ)), Fin.sum_univ_six]
  simp only [det_weylEltOfTypeA2, weylEltOfTypeA2_apply _ hC, Verlinde.TypeA2.scaledWeightForm_eq]
  simp [sub_eq_add_neg]
  ring_nf

/-- For `SU(3)` at level `1` the Hopf link with the vector representation on both components has
the value `exp (-2πi/3)`, and with the vector representation and its dual the value
`exp (2πi/3)`. -/
theorem hopfLinkValue_typeA2_level_one {s : ℂˣ} (hs : (s : ℂ) = exp (π * I / 12)) :
    hopfLinkValue (typeA 2) s ![1, 0] ![1, 0] = exp (-(2 * π * I / 3)) ∧
      hopfLinkValue (typeA 2) s ![1, 0] ![0, 1] = exp (2 * π * I / 3) := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = s := ⟨_, rfl⟩
  rw [← hu] at hs
  have hpow : ∀ n : ℕ, u ^ n = exp (n * (π * I / 12)) := fun n => by rw [hs, exp_nat_mul]
  have h6 : u ^ 6 = I := by
    refine (hpow 6).trans (Eq.trans (congrArg exp ?_) exp_pi_div_two_mul_I)
    push_cast
    ring
  have h12 : u ^ 12 = -1 := by linear_combination (u ^ 6 + I) * h6 + I_sq
  have h22 : u ^ 22 = -I * u ^ 4 := by linear_combination u ^ 10 * h12 - u ^ 4 * h6
  have h28 : u ^ 28 = u ^ 4 := by linear_combination u ^ 4 * (u ^ 12 - 1) * h12
  have h14 : u ^ 14 = -u ^ 2 := by linear_combination u ^ 2 * h12
  have h26 : u ^ 26 = u ^ 2 := by linear_combination u ^ 2 * (u ^ 12 - 1) * h12
  have i2 : (u ^ 2)⁻¹ = -I * u ^ 4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -I * h6 - I_sq)
  have i4 : (u ^ 4)⁻¹ = -I * u ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -I * h6 - I_sq)
  have e1 : exp (-(2 * π * I / 3)) = -u ^ 4 := by
    rw [hpow, ← exp_antiperiodic.sub_eq]
    congr 1
    push_cast
    ring
  have e2 : exp (2 * π * I / 3) = u ^ 2 * I := by
    rw [show u ^ 2 * I = u ^ 8 by linear_combination -u ^ 2 * h6, hpow]
    congr 1
    push_cast
    ring
  have hρ : (typeA 2).rho = ![1, 1] := by
    funext i
    fin_cases i <;> rfl
  have hD : sMatrixNumerator (typeA 2) s ![1, 1] ![1, 1] = -4 * I := by
    rw [sMatrixNumerator_typeA2, ← hu]
    norm_num [h6, h12]
    ring
  have hN : sMatrixNumerator (typeA 2) s ![2, 1] ![2, 1] = 4 * I * u ^ 4 := by
    rw [sMatrixNumerator_typeA2, ← hu]
    norm_num [h28, h22, h14, h26, i2]
    ring
  have hM : sMatrixNumerator (typeA 2) s ![2, 1] ![1, 2] = 4 * u ^ 2 := by
    rw [sMatrixNumerator_typeA2, ← hu]
    norm_num [h28, h22, h14, h26, i4]
    linear_combination -u ^ 2 * I_sq
  have a1 : (![1, 0] : Fin 2 → ℤ) + ![1, 1] = ![2, 1] := by decide
  have a2 : (![0, 1] : Fin 2 → ℤ) + ![1, 1] = ![1, 2] := by decide
  have h0 : -4 * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  rw [hopfLinkValue, hopfLinkValue, hρ, a1, a2, hD, hN, hM, e1, e2, div_eq_iff h0, div_eq_iff h0]
  exact ⟨by ring, by linear_combination 4 * u ^ 2 * I_sq⟩

end SpecialUnitaryThree

end HopfLinkSanity

end Published.QuantumGroup
