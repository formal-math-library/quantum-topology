/-
Tests for the Gauss sums of Murakami, Ohtsuki and Okada.
-/
import Canon.Lemmas.AbelianInvariant.NormalisedGaussSum
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.QuantumInvariant.MOO
import Canon.LinearAlgebra.Matrix.Inertia.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the Gauss sums of Murakami, Ohtsuki and Okada

* The root: it is `i` for `N = 2`, `exp (2πi / 3)` for `N = 3` and `exp (πi / 4)` for `N = 4`;
  it is a primitive `N`-th root of unity for odd `N` and a primitive `2N`-th one for even `N ≥ 2`.
* The terms of a symmetric matrix depend only on the vector modulo `N`, and the terms of a
  congruent vector of representatives may be used for the sum, so the sum over any integer lifts
  of the vectors modulo `N` is the Gauss sum.
* Values for `N = 2`, `q = i`: the sums of `(1)`, `(-1)`, `(2)` and of the hyperbolic plane are
  `1 + i`, `1 - i`, `0` and `2`; for `N = 3` and `q³ = 1` the sums of `(1)`, `(-1)` are `1 + 2q`
  and `1 + 2q²`.  The zero matrix of size `m` has `N ^ m` and the empty matrix `1`.
* Normalised values: `1` on the empty matrix, on `(1)`, on `(-1)`, on the 2 × 2 matrices
  `1` and `-1` and on the hyperbolic plane (six presentations of the 3-sphere), `N` on `(0)` and `0`
  on `(2)` for `N = 2`.
* The normalisation by phase and modulus: for every matrix it is the normalised sum divided by
  `|γ₊|` to the power of the nullity, `|γ₊| = √N`; so on `(0)` it is `√N`, and on nonsingular
  symmetric matrices the two agree.
* Kirby moves on matrices: the normalised sum is unchanged under unimodular congruence, under
  reversal of components and under adding or removing a `±1` block.
-/

namespace MurakamiOhtsukiOkada

open Matrix

theorem root_odd {N : ℕ} (h : Odd N) : root N = Complex.exp (2 * Real.pi * Complex.I / N) :=
  if_pos h

theorem root_even {N : ℕ} (h : Even N) : root N = Complex.exp (Real.pi * Complex.I / N) :=
  if_neg (Nat.not_odd_iff_even.mpr h)

theorem root_two : root 2 = Complex.I := by
  rw [root_even (by decide), show (Real.pi * Complex.I / (2 : ℕ) : ℂ) = (Real.pi / 2 : ℂ) *
    Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  simp

theorem root_three : root 3 = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [root_odd (by decide)]
  norm_num

theorem root_four : root 4 = Complex.exp (Real.pi * Complex.I / 4) := by
  rw [root_even (by decide)]
  norm_num

theorem isPrimitiveRoot_root_of_odd {N : ℕ} (h : Odd N) : IsPrimitiveRoot (root N) N := by
  rw [root_odd h]
  exact Complex.isPrimitiveRoot_exp N h.pos.ne'

theorem isPrimitiveRoot_root_of_even {N : ℕ} (h : Even N) (hN : N ≠ 0) :
    IsPrimitiveRoot (root N) (2 * N) := by
  have := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  rw [root_even h]
  convert this using 2
  push_cast
  field_simp

theorem root_ne_one {N : ℕ} (hN : 2 ≤ N) : root N ≠ 1 := by
  rcases N.even_or_odd with h | h
  · exact (isPrimitiveRoot_root_of_even h (by omega)).ne_one (by omega)
  · exact (isPrimitiveRoot_root_of_odd h).ne_one (by omega)

variable {N : ℕ} [NeZero N] (q : ℂ)

theorem gaussSum_empty (A : Matrix (Fin 0) (Fin 0) ℤ) : gaussSum N q A = 1 := by
  simp [gaussSum]

theorem gaussSum_zero (m : ℕ) : gaussSum N q (0 : Matrix (Fin m) (Fin m) ℤ) = (N : ℂ) ^ m := by
  simp [gaussSum]

theorem gaussSum_fin_one (a : ℤ) :
    gaussSum N q (!![a] : Matrix (Fin 1) (Fin 1) ℤ) =
      ∑ x : ZMod N, q ^ (a * (x.val : ℤ) ^ 2) := by
  rw [gaussSum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod N)) _ _ fun x => ?_
  simp [dotProduct, mulVec, Equiv.funUnique]
  ring_nf

theorem gaussSum_two_one :
    gaussSum 2 Complex.I (1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 + Complex.I := by
  rw [show (1 : Matrix (Fin 1) (Fin 1) ℤ) = !![1] by decide, gaussSum_fin_one,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  simp [ZMod.val_one]

theorem gaussSum_two_neg_one :
    gaussSum 2 Complex.I (-1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 - Complex.I := by
  rw [show (-1 : Matrix (Fin 1) (Fin 1) ℤ) = !![-1] by decide, gaussSum_fin_one,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  simp [ZMod.val_one, sub_eq_add_neg]

theorem gaussSum_two_two : gaussSum 2 Complex.I !![(2 : ℤ)] = 0 := by
  rw [gaussSum_fin_one, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide), show ((1 : ZMod 2).val : ℤ) = 1 from rfl,
    show ((0 : ZMod 2).val : ℤ) = 0 from rfl]
  norm_num

theorem gaussSum_two_hyperbolic : gaussSum 2 Complex.I !![(0 : ℤ), 1; 1, 0] = 2 := by
  rw [gaussSum, ← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have h1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  simp [dotProduct, mulVec, Fin.sum_univ_two, finTwoArrowEquiv, h1, -ZMod.natCast_val]
  norm_num

theorem gaussSum_three (h : q ^ 3 = 1) :
    gaussSum 3 q (1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 + 2 * q ∧
      gaussSum 3 q (-1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 + 2 * q ^ 2 := by
  have hq : q ≠ 0 := fun h0 => by simp [h0] at h
  have h4 : q ^ 4 = q := by rw [show q ^ 4 = q ^ 3 * q by ring, h, one_mul]
  have hm : q ^ (-1 : ℤ) = q ^ 2 := by
    rw [_root_.zpow_neg_one]; exact inv_eq_of_mul_eq_one_right (by rw [← h]; ring)
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  constructor
  · rw [show (1 : Matrix (Fin 1) (Fin 1) ℤ) = !![1] by decide, gaussSum_fin_one, hu,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show ((2 : ZMod 3).val : ℤ) = 2 from rfl, show ((1 : ZMod 3).val : ℤ) = 1 from rfl,
      show ((0 : ZMod 3).val : ℤ) = 0 from rfl]
    norm_num
    rw [h4]
    ring
  · rw [show (-1 : Matrix (Fin 1) (Fin 1) ℤ) = !![-1] by decide, gaussSum_fin_one, hu,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show ((2 : ZMod 3).val : ℤ) = 2 from rfl, show ((1 : ZMod 3).val : ℤ) = 1 from rfl,
      show ((0 : ZMod 3).val : ℤ) = 0 from rfl]
    norm_num
    rw [h4, show q⁻¹ = q ^ 2 by rw [← _root_.zpow_neg_one]; exact hm]
    ring

omit [NeZero N] in
/-- The terms of the Gauss sum of a symmetric matrix depend only on the vector modulo `N`. -/
theorem zpow_quadratic_congr (h : q ^ N = 1 ∨ Even N ∧ q ^ (2 * N) = 1)
    {m : Type*} [Fintype m] {A : Matrix m m ℤ} (hA : A.IsSymm) {x y : m → ℤ}
    (hxy : ∀ i, (x i : ZMod N) = y i) : q ^ (x ⬝ᵥ A *ᵥ x) = q ^ (y ⬝ᵥ A *ᵥ y) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; rw [show x = y from funext fun i => hxy i]
  have hdvd : ∀ i, (N : ℤ) ∣ y i - x i := fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hxy i)
  choose z hz using hdvd
  have hy : y = x + (N : ℤ) • z := funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hz i]; ring
  have hsymm : z ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have hexp : y ⬝ᵥ A *ᵥ y =
      x ⬝ᵥ A *ᵥ x + (2 * (N : ℤ) * (x ⬝ᵥ A *ᵥ z) + (N : ℤ) * N * (z ⬝ᵥ A *ᵥ z)) := by
    subst hy
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsymm]
    ring
  have hq : q ≠ 0 := fun h0 => by
    rcases h with h | ⟨-, h⟩ <;> simp [h0, zero_pow, hN.ne'] at h
  rw [hexp, zpow_add₀ hq]
  rcases h with h | ⟨⟨r, hr⟩, h⟩
  · rw [show 2 * (N : ℤ) * (x ⬝ᵥ A *ᵥ z) + (N : ℤ) * N * (z ⬝ᵥ A *ᵥ z) =
      (N : ℤ) * (2 * (x ⬝ᵥ A *ᵥ z) + N * (z ⬝ᵥ A *ᵥ z)) by ring, _root_.zpow_mul, zpow_natCast, h,
      _root_.one_zpow, mul_one]
  · rw [show 2 * (N : ℤ) * (x ⬝ᵥ A *ᵥ z) + (N : ℤ) * N * (z ⬝ᵥ A *ᵥ z) =
      ((2 * N : ℕ) : ℤ) * ((x ⬝ᵥ A *ᵥ z) + r * (z ⬝ᵥ A *ᵥ z)) by
        push_cast [hr]; ring, _root_.zpow_mul, zpow_natCast, h, _root_.one_zpow, mul_one]

/-- For a symmetric matrix and the roots of the convention, the sum over any integer lifts of the
vectors modulo `N` is the Gauss sum. -/
theorem sum_zpow_lift_eq_gaussSum (h : q ^ N = 1 ∨ Even N ∧ q ^ (2 * N) = 1)
    {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℤ} (hA : A.IsSymm)
    (lift : (m → ZMod N) → m → ℤ) (hl : ∀ x i, (lift x i : ZMod N) = x i) :
    ∑ x, q ^ (lift x ⬝ᵥ A *ᵥ lift x) = gaussSum N q A :=
  Finset.sum_congr rfl fun x _ => zpow_quadratic_congr q h hA fun i => by rw [hl]; simp

theorem normalisedGaussSum_empty (A : Matrix (Fin 0) (Fin 0) ℤ) :
    normalisedGaussSum N q A = 1 := by
  have h : A.map (Int.cast : ℤ → ℝ) = 0 := Subsingleton.elim _ _
  simp [normalisedGaussSum, gaussSum_empty, h, InertiaSanity.inertia_zero]

theorem normalisedGaussSum_zero :
    normalisedGaussSum N q (0 : Matrix (Fin 1) (Fin 1) ℤ) = N := by
  simp [normalisedGaussSum, gaussSum_zero, InertiaSanity.inertia_zero]

theorem inertia_cast_one :
    ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ)).negInertia = 0 := by
  have h : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) = diagonal fun _ => 1 := by
    ext i j; simp [Subsingleton.elim i j]
  rw [h, posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
  simp

theorem normalisedGaussSum_one (h : gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0) :
    normalisedGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 := by
  rw [normalisedGaussSum, inertia_cast_one.1, inertia_cast_one.2, pow_one, pow_zero, mul_one,
    div_self h]

theorem normalisedGaussSum_neg_one (h : gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0) :
    normalisedGaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 := by
  have h' : (-1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
      -((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ)) := by
    ext i j; simp [Subsingleton.elim i j]
  rw [normalisedGaussSum, h', (InertiaSanity.inertia_neg _).1, (InertiaSanity.inertia_neg _).2.1,
    inertia_cast_one.1, inertia_cast_one.2, pow_one, pow_zero, one_mul, div_self h]

theorem gaussSum_two_ne_zero :
    gaussSum 2 Complex.I (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
      gaussSum 2 Complex.I (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 := by
  rw [gaussSum_two_one, gaussSum_two_neg_one]
  constructor <;> intro h <;> simpa using congrArg Complex.re h

theorem normalisedGaussSum_two_one :
    normalisedGaussSum 2 Complex.I (1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 :=
  normalisedGaussSum_one _ gaussSum_two_ne_zero.1

theorem normalisedGaussSum_two_neg_one :
    normalisedGaussSum 2 Complex.I (-1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 :=
  normalisedGaussSum_neg_one _ gaussSum_two_ne_zero.2

theorem normalisedGaussSum_two_hyperbolic :
    normalisedGaussSum 2 Complex.I !![(0 : ℤ), 1; 1, 0] = 1 := by
  have h : (!![(0 : ℤ), 1; 1, 0]).map (Int.cast : ℤ → ℝ) = !![(0 : ℝ), 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [normalisedGaussSum, gaussSum_two_hyperbolic, gaussSum_two_one, gaussSum_two_neg_one, h,
    InertiaSanity.inertia_hyperbolic.1, InertiaSanity.inertia_hyperbolic.2.1, pow_one, pow_one,
    show (1 + Complex.I) * (1 - Complex.I) = 2 by linear_combination -Complex.I_mul_I]
  norm_num

theorem inertia_cast_one_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).posInertia = 2 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).negInertia = 0 := by
  have h : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) = diagonal fun _ => 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
  simp

theorem gaussSum_two_one_two :
    gaussSum 2 Complex.I (1 : Matrix (Fin 2) (Fin 2) ℤ) = (1 + Complex.I) ^ 2 ∧
      gaussSum 2 Complex.I (-1 : Matrix (Fin 2) (Fin 2) ℤ) = (1 - Complex.I) ^ 2 := by
  constructor <;>
  · rw [gaussSum, ← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have h1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
    simp [dotProduct, mulVec, Fin.sum_univ_two, finTwoArrowEquiv, h1, -ZMod.natCast_val]
    linear_combination -Complex.I_mul_I

/-- Each of several eigenvalues of one sign counts: the split links with framings `1, 1` and
`-1, -1` present the 3-sphere and have the value `1`. -/
theorem normalisedGaussSum_two_one_two :
    normalisedGaussSum 2 Complex.I (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∧
      normalisedGaussSum 2 Complex.I (-1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  have hneg : (-1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) =
      -((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hp := gaussSum_two_ne_zero
  rw [gaussSum_two_one, gaussSum_two_neg_one] at hp
  constructor
  · rw [normalisedGaussSum, inertia_cast_one_two.1, inertia_cast_one_two.2, gaussSum_two_one_two.1,
      gaussSum_two_one, gaussSum_two_neg_one, pow_zero, mul_one, div_self (pow_ne_zero _ hp.1)]
  · rw [normalisedGaussSum, hneg, (InertiaSanity.inertia_neg _).1,
      (InertiaSanity.inertia_neg _).2.1, inertia_cast_one_two.1, inertia_cast_one_two.2,
      gaussSum_two_one_two.2, gaussSum_two_one, gaussSum_two_neg_one, pow_zero, one_mul,
      div_self (pow_ne_zero _ hp.2)]

theorem normalisedGaussSum_two_two : normalisedGaussSum 2 Complex.I !![(2 : ℤ)] = 0 := by
  simp [normalisedGaussSum, gaussSum_two_two]

section PhaseModulus

open ComplexConjugate

variable (N)

/-- The Gauss sum of `(-1)` at the root is the conjugate of that of `(1)`. -/
theorem gaussSum_root_neg_one :
    gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) =
      conj (gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ)) := by
  have h1 : ‖root N‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one root_pow_two_mul (by simp [NeZero.ne N])
  rw [gaussSum_one_eq, gaussSum_neg_one_eq, map_sum]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [map_zpow₀, ← Complex.inv_eq_conj h1, _root_.inv_zpow, ← _root_.zpow_neg]
  ring_nf

/-- The modulus of the Gauss sum of `(1)` at the root is `√N`. -/
theorem norm_gaussSum_root_one :
    ‖gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ)‖ = Real.sqrt N := by
  have h := congrArg (‖·‖) (gaussSum_root_one_mul_neg_one (N := N))
  simp only [norm_mul, gaussSum_root_neg_one, Complex.norm_conj, Complex.norm_natCast] at h
  rw [← h, Real.sqrt_mul_self (norm_nonneg _)]

/-- Link.  The normalisation by phase and modulus, `(γ₊ / |γ₊|) ^ (σ₋ - σ₊) * |γ₊| ^ (-m) * G(A)`,
times `|γ₊|` to the power of the nullity is the normalised Gauss sum. -/
theorem normalisedGaussSum_eq_phase_modulus {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    let g := gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ)
    let p := (A.map (Int.cast : ℤ → ℝ)).posInertia
    let n := (A.map (Int.cast : ℤ → ℝ)).negInertia
    normalisedGaussSum N (root N) A =
      (‖g‖ : ℂ) ^ ((m : ℤ) - p - n) *
        ((g / (‖g‖ : ℂ)) ^ ((n : ℤ) - p) * (‖g‖ : ℂ) ^ (-(m : ℤ)) * gaussSum N (root N) A) := by
  intro g p n
  have hg : g ≠ 0 := gaussSum_root_one_ne_zero
  have hr : (‖g‖ : ℂ) ≠ 0 := by simpa using hg
  have hgm : gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) = (‖g‖ : ℂ) ^ 2 / g := by
    rw [gaussSum_root_neg_one, eq_div_iff hg, mul_comm, Complex.mul_conj']
  change gaussSum N (root N) A /
    (g ^ p * gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) ^ n) = _
  rw [hgm]
  simp only [div_zpow, zpow_sub₀ hr, zpow_sub₀ hg, _root_.zpow_neg, zpow_natCast, div_pow]
  field_simp
  ring

/-- Value.  On `(0)`, which presents `S² × S¹`, the normalisation by phase and modulus is `√N`:
the normalised Gauss sum divided by one factor `|γ₊|`. -/
theorem normalisedGaussSum_zero_div :
    normalisedGaussSum N (root N) (0 : Matrix (Fin 1) (Fin 1) ℤ) /
      (‖gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ)‖ : ℂ) = (Real.sqrt N : ℂ) := by
  have h : (Real.sqrt N : ℂ) ≠ 0 := by
    simp [NeZero.ne N]
  rw [normalisedGaussSum_zero, norm_gaussSum_root_one, div_eq_iff h, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

/-- Link.  On nonsingular symmetric matrices the two normalisations agree. -/
theorem normalisedGaussSum_eq_phase_modulus_of_det_ne_zero {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm) (hd : A.det ≠ 0) :
    let g := gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ)
    normalisedGaussSum N (root N) A =
      (g / (‖g‖ : ℂ)) ^ (((A.map (Int.cast : ℤ → ℝ)).negInertia : ℤ) -
          (A.map (Int.cast : ℤ → ℝ)).posInertia) *
        (‖g‖ : ℂ) ^ (-(m : ℤ)) * gaussSum N (root N) A := by
  intro g
  have h : (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia = m :=
    (posInertia_add_negInertia_map_intCast_of_det_ne_zero hA hd).trans (Fintype.card_fin m)
  rw [normalisedGaussSum_eq_phase_modulus N A, show ((m : ℤ) -
    (A.map (Int.cast : ℤ → ℝ)).posInertia - (A.map (Int.cast : ℤ → ℝ)).negInertia) = 0 by omega,
    _root_.zpow_zero, one_mul]

end PhaseModulus

section KirbyMoves

variable {m : ℕ} {A M : Matrix (Fin m) (Fin m) ℤ}

/-- Property.  A handle slide, that is a congruence by an integer matrix of determinant `±1`,
does not change the normalised Gauss sum. -/
theorem normalisedGaussSum_handleSlide (hA : A.IsSymm) (hM : IsUnit M.det) :
    normalisedGaussSum N (root N) (M * A * Mᵀ) = normalisedGaussSum N (root N) A :=
  normalisedGaussSum_eq_of_congr root_pow_two_mul root_pow_mul_self (Equiv.refl _) hA hM rfl

/-- Property.  Reversing some components, that is conjugating by signs, does not change the
normalised Gauss sum. -/
theorem normalisedGaussSum_reverse (hA : A.IsSymm) {d : Fin m → ℤ} (hd : ∀ i, IsUnit (d i)) :
    normalisedGaussSum N (root N) (diagonal d * A * diagonal d) =
      normalisedGaussSum N (root N) A := by
  have h := normalisedGaussSum_handleSlide (N := N) hA (M := diagonal d)
    (by rw [det_diagonal]; exact IsUnit.prod_univ_iff.2 hd)
  rwa [diagonal_transpose] at h

/-- Property.  A blow-up, that is a new block `±1`, does not change the normalised Gauss sum. -/
theorem normalisedGaussSum_blowUp {ε : ℤ} (hε : IsUnit ε) :
    normalisedGaussSum N (root N) (fromBlocks A 0 0 (diagonal fun _ : Fin 1 => ε)) =
      normalisedGaussSum N (root N) A := by
  have hq := ne_zero_of_pow_mul_self (N := N) root_pow_mul_self
  rw [normalisedGaussSum_fromBlocks hq, normalisedGaussSum_diagonal hq gaussSum_root_one_ne_zero
    gaussSum_root_neg_one_ne_zero fun _ => hε, mul_one]

end KirbyMoves

end MurakamiOhtsukiOkada
