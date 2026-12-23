/-
Tests for the Weyl denominator.
-/
import Canon.ChernSimons.UnitaryMatrixModel
import Canon.Lemmas.Export.Invariant.TypeALevelDimension
import Canon.Published3.LieGroup.WeylDenominator
import Canon.Published3.RootSystem.WeylDenominatorSquare
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Tests for the Weyl denominator

* Weyl's denominator formula: up to a phase it is the alternating sum of the characters
  `exp (2πi ∑ⱼ σ(j) tⱼ)`, a Vandermonde determinant.
* It changes sign when two coordinates are exchanged, vanishes exactly where two eigenvalues agree,
  and its square is the product of the squared distances of the eigenvalues.
* Its value at `-ρ / (k + n)` gives the vacuum entry of the modular data of `U(n)` at level `k`.
* Its square is the value of `Published3.weylDenominatorSquare`, an element of the group ring of the
  root lattice, up to sign.
-/

namespace Published3

namespace WeylDenominatorSanity

open Complex Finset

variable {n : ℕ} (t : Fin n → ℝ)

/-- The difference of two eigenvalues. -/
theorem exp_sub_exp (a b : ℝ) : cexp (2 * Real.pi * I * a) - cexp (2 * Real.pi * I * b) =
    I * cexp (Real.pi * I * (a + b)) * (2 * Real.sin (Real.pi * (a - b)) : ℝ) := by
  have h1 : cexp (2 * Real.pi * I * a) =
      cexp (Real.pi * I * (a + b)) * cexp (((Real.pi * (a - b) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : cexp (2 * Real.pi * I * b) =
      cexp (Real.pi * I * (a + b)) * cexp (-((Real.pi * (a - b) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : ((2 * Real.sin (Real.pi * (a - b)) : ℝ) : ℂ) =
      2 * Complex.sin ((Real.pi * (a - b) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, h2, h3, Complex.sin]
  linear_combination (cexp (Real.pi * I * (a + b)) *
    (cexp (((Real.pi * (a - b) : ℝ) : ℂ) * I) - cexp (-((Real.pi * (a - b) : ℝ) : ℂ) * I))) * I_sq

/-- The sum of `tᵢ + tⱼ` over the pairs `i < j`. -/
theorem sum_add_pairs : ∑ i, ∑ j ∈ Ioi i, (t i + t j) = ((n : ℝ) - 1) * ∑ i, t i := by
  have h : ∑ i, ∑ j ∈ Ioi i, t j = ∑ j, ∑ i ∈ Iio j, t j :=
    sum_comm' fun i j => by simp
  simp only [sum_add_distrib]
  rw [h, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, sum_const, Fin.card_Ioi, Fin.card_Iio, ← add_smul, nsmul_eq_mul]
  congr 1
  have := i.2
  rw [show n - 1 - (i : ℕ) + i = n - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]

/-- **Weyl's denominator formula**: the alternating sum of the characters `exp (2πi ⟨ρ, σ t⟩)` with
`ρⱼ = j - (n - 1) / 2` is the Weyl denominator times a power of `-i`. -/
theorem weylDenominator_formula : ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
      cexp (2 * Real.pi * I * ∑ j : Fin n, (((j : ℕ) : ℂ) - ((n : ℂ) - 1) / 2) * t (σ j)) =
    (-I) ^ (n * (n - 1) / 2) * weylDenominator t := by
  have h1 := Matrix.det_vandermonde fun i : Fin n => cexp (2 * Real.pi * I * t i)
  have h2 : ∀ i j, cexp (2 * Real.pi * I * t j) - cexp (2 * Real.pi * I * t i) =
      -I * (cexp (Real.pi * I * (t i + t j : ℝ)) * (2 * Real.sin (Real.pi * (t i - t j)) : ℝ)) :=
    fun i j => by rw [← neg_sub, exp_sub_exp]; push_cast; ring
  have h3 : ∀ σ : Equiv.Perm (Fin n),
      cexp (2 * Real.pi * I * ∑ j : Fin n, (((j : ℕ) : ℂ) - ((n : ℂ) - 1) / 2) * t (σ j)) =
        cexp (-(Real.pi * I * (((n : ℝ) - 1) * ∑ i, t i : ℝ))) *
          ∏ j, cexp (2 * Real.pi * I * t (σ j)) ^ (j : ℕ) := fun σ => by
    simp only [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have h4 : ∑ j, (t (σ j) : ℂ) = ∑ j, (t j : ℂ) := Equiv.sum_comp σ fun j => (t j : ℂ)
    push_cast
    rw [← h4, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h5 : ∏ i : Fin n, ∏ j ∈ Ioi i, (-I : ℂ) = (-I) ^ (n * (n - 1) / 2) := by
    simp only [prod_const, Fin.card_Ioi]
    rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range fun i => n - 1 - i, sum_range_reflect
      fun i => i, sum_range_id]
  have h6 : ∏ i : Fin n, ∏ j ∈ Ioi i, cexp (Real.pi * I * (t i + t j : ℝ)) =
      cexp (Real.pi * I * (((n : ℝ) - 1) * ∑ i, t i : ℝ)) := by
    rw [← sum_add_pairs]
    simp only [← Complex.exp_sum, ofReal_sum, mul_sum]
  rw [Matrix.det_apply'] at h1
  simp only [Matrix.vandermonde_apply, h2, prod_mul_distrib] at h1
  rw [h5, h6] at h1
  simp only [h3, mul_left_comm (Equiv.Perm.sign _ : ℂ)]
  rw [← mul_sum, h1, weylDenominator, Complex.exp_neg]
  push_cast
  field_simp

/-- Permuting the eigenvalues multiplies the Weyl denominator by the sign of the permutation. -/
theorem weylDenominator_comp_perm (σ : Equiv.Perm (Fin n)) :
    weylDenominator (t ∘ σ) = Equiv.Perm.sign σ * weylDenominator t := by
  let e : Equiv.Perm (Fin n) → ℂ := fun τ =>
    cexp (2 * Real.pi * I * ∑ j : Fin n, (((j : ℕ) : ℂ) - ((n : ℂ) - 1) / 2) * t (τ j))
  have h1 : ∑ τ, (Equiv.Perm.sign τ : ℂ) * e (σ * τ) =
      Equiv.Perm.sign σ * ∑ τ, (Equiv.Perm.sign τ : ℂ) * e τ := by
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) fun τ => (Equiv.Perm.sign τ : ℂ) * e τ, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Equiv.coe_mulLeft, Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h2 := (weylDenominator_formula (t ∘ σ)).symm.trans
    (h1.trans (congrArg _ (weylDenominator_formula t)))
  have h3 : (-I : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)
  have h4 : ((weylDenominator (t ∘ σ) : ℝ) : ℂ) = (Equiv.Perm.sign σ : ℂ) * weylDenominator t :=
    mul_left_cancel₀ h3 (h2.trans (by ring))
  exact_mod_cast h4

/-- Weyl's integration density: the square is the product of the squared distances of the
eigenvalues. -/
theorem weylDenominator_sq : weylDenominator t ^ 2 =
    ∏ i, ∏ j ∈ Ioi i, ‖cexp (2 * Real.pi * I * t i) - cexp (2 * Real.pi * I * t j)‖ ^ 2 := by
  rw [weylDenominator, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  have h : ‖cexp (Real.pi * I * (t i + t j))‖ = 1 := by
    rw [show (Real.pi * I * (t i + t j) : ℂ) = ((Real.pi * (t i + t j) : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  rw [exp_sub_exp, norm_mul, norm_mul, norm_I, h, norm_real, one_mul, one_mul, Real.norm_eq_abs,
    sq_abs]

/-- It vanishes exactly where two of the eigenvalues agree. -/
theorem weylDenominator_eq_zero_iff :
    weylDenominator t = 0 ↔ ∃ i j, i < j ∧ ∃ m : ℤ, t i - t j = m := by
  simp only [weylDenominator, prod_eq_zero_iff, mem_univ, true_and, mem_Ioi, mul_eq_zero,
    two_ne_zero, false_or, Real.sin_eq_zero_iff]
  refine exists_congr fun i => exists_congr fun j => and_congr_right fun _ =>
    exists_congr fun m => ?_
  rw [mul_comm Real.pi, mul_left_inj' Real.pi_ne_zero, eq_comm]

/-- For `SU(2)` it is `2 sin (π (t₀ - t₁))`. -/
theorem weylDenominator_two (t : Fin 2 → ℝ) :
    weylDenominator t = 2 * Real.sin (Real.pi * (t 0 - t 1)) := by
  rw [weylDenominator, Fin.prod_univ_two]
  simp [show Ioi (0 : Fin 2) = {1} by decide, show Ioi (1 : Fin 2) = ∅ by decide]

/-- The vacuum entry of the modular data of `U(N)` at level `k` is the value at `-ρ / (k + N)`. -/
theorem unitaryVacuumEntry_eq (N k : ℕ) : ChernSimons.unitaryVacuumEntry N k =
    ((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
      weylDenominator fun i : Fin N => -(i : ℝ) / ((k + N : ℕ) : ℝ) := by
  rw [ChernSimons.unitaryVacuumEntry, weylDenominator]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [← sub_div, mul_div_assoc]
  ring_nf

/-- The square of the Weyl denominator of type `Aₙ`, an element of the group ring of the root
lattice, has the value `± weylDenominator t ^ 2` at the character that sends the simple root `αₗ` to
`exp (2πi (tₗ - tₗ₊₁))`. -/
theorem map_weylDenominatorSquare_typeA (t : Fin (n + 1) → ℝ)
    (φ : AddMonoidAlgebra ℂ (Fin n → ℤ) →+* ℂ) (hφ : ∀ β, φ (.single β 1) =
      cexp (2 * Real.pi * I * ∑ l, (β l : ℂ) * (t l.castSucc - t l.succ))) :
    φ (weylDenominatorSquare ℂ (QuantumGroup.CartanDatum.typeA n)) =
      (-1) ^ ((n + 1) * n / 2) * (weylDenominator t : ℂ) ^ 2 := by
  have h1 : ∀ a : Fin (n + 1), ∑ l : Fin n, (if (a : ℕ) ≤ l then 1 else 0) *
      ((t l.castSucc : ℂ) - t l.succ) = t a - t (Fin.last n) := fun a => by
    let f : ℕ → ℂ := fun l => t ⟨min n (max a l), by omega⟩
    have h2 : ∀ l : Fin n, (if (a : ℕ) ≤ l then 1 else 0) * ((t l.castSucc : ℂ) - t l.succ) =
        f l - f (l + 1) := fun l => by
      have hl := l.2
      have ha := a.2
      simp only [f]
      split_ifs with h
      · rw [one_mul]
        congr 3 <;> refine Fin.ext ?_
        · change (l : ℕ) = min n (max a l)
          omega
        · change (l : ℕ) + 1 = min n (max a (l + 1))
          omega
      · rw [zero_mul, eq_comm, sub_eq_zero]
        congr 3
        omega
    rw [sum_congr rfl fun l _ => h2 l, Fin.sum_univ_eq_sum_range fun l => f l - f (l + 1),
      sum_range_sub']
    have ha := a.2
    congr 1 <;> refine congrArg (fun i => (t i : ℂ)) (Fin.ext ?_)
    · change min n (max (a : ℕ) 0) = a
      omega
    · change min n (max (a : ℕ) n) = n
      omega
  have h3 : ∀ a b : Fin (n + 1), φ (.single (QuantumGroup.CartanDatum.typeAPair n a b) 1) =
      cexp (2 * Real.pi * I * (t a - t b)) := fun a b => by
    rw [hφ]
    simp only [QuantumGroup.CartanDatum.typeAPair, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero, sub_mul, sum_sub_distrib]
    rw [h1, h1, sub_sub_sub_cancel_right]
  have h4 : ∀ a b : Fin (n + 1), -QuantumGroup.CartanDatum.typeAPair n a b =
      QuantumGroup.CartanDatum.typeAPair n b a := fun a b => by
    ext l
    simp [QuantumGroup.CartanDatum.typeAPair]
  have h5 : ∀ a b : ℝ, cexp (2 * Real.pi * I * (a - b)) - 2 + cexp (2 * Real.pi * I * (b - a)) =
      -1 * ((2 * Real.sin (Real.pi * (a - b)) : ℝ) : ℂ) ^ 2 := fun a b => by
    have h6 : cexp (2 * Real.pi * I * (a - b)) = cexp (Real.pi * (a - b) * I) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h7 : cexp (2 * Real.pi * I * (b - a)) = cexp (-(Real.pi * (a - b)) * I) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h8 : cexp (Real.pi * (a - b) * I) * cexp (-(Real.pi * (a - b)) * I) = 1 := by
      rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]
    push_cast
    rw [h6, h7, Complex.sin]
    linear_combination 2 * h8 + (cexp (-(Real.pi * (a - b)) * I) -
      cexp (Real.pi * (a - b) * I)) ^ 2 * I_sq
  rw [weylDenominatorSquare, Export.positiveRoots_typeA, finprod_mem_coe_finset,
    prod_image (Export.typeAPair_injOn n), map_prod]
  simp only [map_add, map_sub, map_ofNat, h4, h3, h5]
  rw [prod_finset_product' _ univ (fun i => Ioi i) (by simp [Export.orderedPairs])
    (f := fun i j => -1 * ((2 * Real.sin (Real.pi * (t i - t j)) : ℝ) : ℂ) ^ 2)]
  simp only [prod_mul_distrib, prod_pow, prod_const, Fin.card_Ioi]
  rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range fun i => n + 1 - 1 - i, sum_range_reflect
    fun i => i, sum_range_id, add_tsub_cancel_right, weylDenominator]
  push_cast
  rfl

end WeylDenominatorSanity

end Published3
