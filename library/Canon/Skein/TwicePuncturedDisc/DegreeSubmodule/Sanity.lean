/-
Tests for the submodules `V_n` of the polynomial ring in `x₁`, `x₂`, `y`.
-/
import Canon.Skein.TwicePuncturedDisc.DegreeSubmodule
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the submodules `V_n`

The tests spell out the two descriptions of `V_n`: by the monomials occurring in a polynomial,
and as the span of the monomials `x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` with `a₁ + b ≤ n`, `a₂ + b ≤ n` and
`a₁ + a₂` even.  They decide which of `1`, `x₁`, `x₂`, `y`, `x₁ * x₂`, `x₁ ^ 2`, `x₂ ^ 2` and
`x₁ * x₂ * y` lie in `V_n`, compute `V_0` (the constants) and `V_1` (spanned by `1`, `x₁ * x₂`
and `y`), and prove that the `V_n` increase with `n`, that `V_m * V_n ≤ V_(m + n)`, that `V_n` is
not closed under multiplication, that exchanging `x₁` and `x₂` keeps `V_n`, and that the union
of the `V_n` consists of the polynomials whose monomials have `a₁ + a₂` even.
-/

namespace Skein.TwicePuncturedDisc.DegreeSubmoduleSanity

open Finsupp MvPolynomial

variable (R : Type*) [CommRing R]

/-! ### The two descriptions -/

/-- A polynomial lies in `V_n` exactly when every monomial `x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` that
has a nonzero coefficient in it satisfies `a₁ + b ≤ n`, `a₂ + b ≤ n` and `a₁ + a₂ + 2 b`
even. -/
theorem mem_degreeSubmodule_iff (n : ℕ) (p : MvPolynomial (Fin 3) R) :
    p ∈ degreeSubmodule R n ↔
      ∀ m : Fin 3 →₀ ℕ, coeff m p ≠ 0 →
        m 0 + m 2 ≤ n ∧ m 1 + m 2 ≤ n ∧ Even (m 0 + m 1 + 2 * m 2) := by
  rw [degreeSubmodule, mem_restrictSupport_iff]
  have h : ∀ m : Fin 3 →₀ ℕ, doubleDegree m = m 0 + m 1 + 2 * m 2 := fun m => by
    simp only [doubleDegree, leftDegree, rightDegree]
    ring
  constructor
  · intro hp m hm
    have := hp (Finset.mem_coe.mpr (MvPolynomial.mem_support_iff.mpr hm))
    simpa only [Set.mem_ofPred_eq, leftDegree, rightDegree, h] using this
  · intro hp m hm
    have := hp m (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    simpa only [Set.mem_ofPred_eq, leftDegree, rightDegree, h] using this

/-- `V_n` is the submodule spanned by the monomials `x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` with
`a₁ + b ≤ n`, `a₂ + b ≤ n` and `a₁ + a₂` even. -/
theorem degreeSubmodule_eq_span (n : ℕ) :
    degreeSubmodule R n = Submodule.span R
      {p | ∃ a₁ a₂ b : ℕ, a₁ + b ≤ n ∧ a₂ + b ≤ n ∧ Even (a₁ + a₂) ∧
        p = X 0 ^ a₁ * X 1 ^ a₂ * X 2 ^ b} := by
  rw [degreeSubmodule, restrictSupport_eq_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, doubleDegree, leftDegree, rightDegree]
  constructor
  · rintro ⟨m, ⟨hl, hr, he⟩, rfl⟩
    refine ⟨m 0, m 1, m 2, hl, hr, ?_, ?_⟩
    · have h2 : m 0 + m 2 + (m 1 + m 2) = m 0 + m 1 + 2 * m 2 := by ring
      rw [h2, Nat.even_add] at he
      exact he.mpr (even_two_mul _)
    · have hm : m = single 0 (m 0) + single 1 (m 1) + single 2 (m 2) := by
        ext i
        fin_cases i <;> simp
      conv_lhs => rw [hm]
      simp only [X_pow_eq_monomial, monomial_mul, mul_one]
  · rintro ⟨a₁, a₂, b, hl, hr, he, rfl⟩
    refine ⟨single 0 a₁ + single 1 a₂ + single 2 b, ⟨by simpa using hl, by simpa using hr, ?_⟩, ?_⟩
    · have h2 : a₁ + b + (a₂ + b) = a₁ + a₂ + 2 * b := by ring
      simpa [h2, Nat.even_add] using he
    · simp only [X_pow_eq_monomial, monomial_mul, mul_one]

/-- The monomial `x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` lies in `V_n` exactly when `a₁ + b ≤ n`,
`a₂ + b ≤ n` and `a₁ + a₂` is even, if the ring `R` is not zero. -/
theorem monomial_mem_degreeSubmodule_iff [Nontrivial R] (n a₁ a₂ b : ℕ) :
    (X 0 ^ a₁ * X 1 ^ a₂ * X 2 ^ b : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R n ↔
      a₁ + b ≤ n ∧ a₂ + b ≤ n ∧ Even (a₁ + a₂) := by
  have h : (X 0 ^ a₁ * X 1 ^ a₂ * X 2 ^ b : MvPolynomial (Fin 3) R) =
      monomial (single 0 a₁ + single 1 a₂ + single 2 b) 1 := by
    simp only [X_pow_eq_monomial, monomial_mul, mul_one]
  rw [h, degreeSubmodule, monomial_mem_restrictSupport]
  simp [doubleDegree, leftDegree, rightDegree, Nat.even_add]

/-! ### Which monomials lie in `V_n` -/

/-- The constant polynomial `1` lies in every `V_n`. -/
theorem one_mem_degreeSubmodule (n : ℕ) : (1 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R n := by
  rw [mem_degreeSubmodule_iff]
  intro m hm
  rw [coeff_one] at hm
  have h0 : m = 0 := by
    by_contra h
    exact hm (if_neg fun h' => h h'.symm)
  simp [h0]

/-- The variable `x₁`, whose double degree is odd, lies in no `V_n`. -/
theorem X_zero_notMem_degreeSubmodule [Nontrivial R] (n : ℕ) :
    (X 0 : MvPolynomial (Fin 3) R) ∉ degreeSubmodule R n := by
  have h := monomial_mem_degreeSubmodule_iff R n 1 0 0
  simp only [pow_one, pow_zero, mul_one] at h
  rw [h]
  simp

/-- The variable `x₂`, whose double degree is odd, lies in no `V_n`. -/
theorem X_one_notMem_degreeSubmodule [Nontrivial R] (n : ℕ) :
    (X 1 : MvPolynomial (Fin 3) R) ∉ degreeSubmodule R n := by
  have h := monomial_mem_degreeSubmodule_iff R n 0 1 0
  simp only [pow_one, pow_zero, mul_one, one_mul] at h
  rw [h]
  simp

/-- The variable `y` lies in `V_n` exactly when `1 ≤ n`. -/
theorem X_two_mem_degreeSubmodule_iff [Nontrivial R] (n : ℕ) :
    (X 2 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R n ↔ 1 ≤ n := by
  have h := monomial_mem_degreeSubmodule_iff R n 0 0 1
  simp only [pow_one, pow_zero, one_mul] at h
  rw [h]
  simp

/-- The product `x₁ * x₂` lies in `V_n` exactly when `1 ≤ n`. -/
theorem X_zero_mul_X_one_mem_degreeSubmodule_iff [Nontrivial R] (n : ℕ) :
    (X 0 * X 1 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R n ↔ 1 ≤ n := by
  have h := monomial_mem_degreeSubmodule_iff R n 1 1 0
  simp only [pow_one, pow_zero, mul_one] at h
  rw [h]
  simp

/-- The square `x₁ ^ 2` lies in `V_n` exactly when `2 ≤ n`. -/
theorem X_zero_sq_mem_degreeSubmodule_iff [Nontrivial R] (n : ℕ) :
    (X 0 ^ 2 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R n ↔ 2 ≤ n := by
  have h := monomial_mem_degreeSubmodule_iff R n 2 0 0
  simp only [pow_zero, mul_one] at h
  rw [h]
  simp

/-- The square `x₂ ^ 2` lies in `V_n` exactly when `2 ≤ n`. -/
theorem X_one_sq_mem_degreeSubmodule_iff [Nontrivial R] (n : ℕ) :
    (X 1 ^ 2 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R n ↔ 2 ≤ n := by
  have h := monomial_mem_degreeSubmodule_iff R n 0 2 0
  simp only [pow_zero, mul_one, one_mul] at h
  rw [h]
  simp

/-- The product `x₁ * x₂ * y` lies in `V_n` exactly when `2 ≤ n`. -/
theorem X_zero_mul_X_one_mul_X_two_mem_degreeSubmodule_iff [Nontrivial R] (n : ℕ) :
    (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R n ↔ 2 ≤ n := by
  have h := monomial_mem_degreeSubmodule_iff R n 1 1 1
  simp only [pow_one] at h
  rw [h]
  simp

/-- The sum `1 + x₁` does not lie in `V_n`, although `1` does: membership is decided monomial by
monomial. -/
theorem one_add_X_zero_notMem_degreeSubmodule [Nontrivial R] (n : ℕ) :
    (1 + X 0 : MvPolynomial (Fin 3) R) ∉ degreeSubmodule R n := fun h =>
  X_zero_notMem_degreeSubmodule R n <| by
    simpa using (degreeSubmodule R n).sub_mem h (one_mem_degreeSubmodule R n)

/-! ### `V_0` and `V_1` -/

/-- `V_0` consists of the constant polynomials. -/
theorem degreeSubmodule_zero : degreeSubmodule R 0 = 1 := by
  rw [degreeSubmodule, ← restrictSupport_zero]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, leftDegree, rightDegree, doubleDegree, Set.mem_zero]
  constructor
  · rintro ⟨hl, hr, -⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    simp

/-- `V_1` is spanned by `1`, `x₁ * x₂` and `y`. -/
theorem degreeSubmodule_one :
    degreeSubmodule R 1 = Submodule.span R {1, X 0 * X 1, X 2} := by
  rw [degreeSubmodule_eq_span]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a₁, a₂, b, hl, hr, he, rfl⟩
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · obtain rfl | rfl : a₁ = 0 ∨ a₁ = 1 := by omega
      · obtain rfl | rfl : a₂ = 0 ∨ a₂ = 1 := by omega
        · simp
        · simp at he
      · obtain rfl | rfl : a₂ = 0 ∨ a₂ = 1 := by omega
        · simp at he
        · simp
    · obtain rfl : a₁ = 0 := by omega
      obtain rfl : a₂ = 0 := by omega
      simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 0, 0, by simp⟩
    · exact ⟨1, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩

/-! ### Properties -/

/-- The submodules `V_n` increase with `n`. -/
theorem degreeSubmodule_mono {m n : ℕ} (h : m ≤ n) : degreeSubmodule R m ≤ degreeSubmodule R n :=
  restrictSupport_mono R fun _ hk => ⟨hk.1.trans h, hk.2.1.trans h, hk.2.2⟩

/-- The product of an element of `V_m` and an element of `V_n` lies in `V_(m + n)`. -/
theorem mul_mem_degreeSubmodule {m n : ℕ} {p q : MvPolynomial (Fin 3) R}
    (hp : p ∈ degreeSubmodule R m) (hq : q ∈ degreeSubmodule R n) :
    p * q ∈ degreeSubmodule R (m + n) := by
  have h : degreeSubmodule R m * degreeSubmodule R n ≤ degreeSubmodule R (m + n) := by
    rw [degreeSubmodule, degreeSubmodule, ← restrictSupport_add]
    refine restrictSupport_mono R ?_
    rintro _ ⟨k, ⟨hkl, hkr, hke⟩, l, ⟨hll, hlr, hle⟩, rfl⟩
    simp only [doubleDegree, leftDegree, rightDegree, Set.mem_ofPred_eq, Finsupp.add_apply]
      at hkl hkr hke hll hlr hle ⊢
    refine ⟨by omega, by omega, ?_⟩
    have h2 : k 0 + l 0 + (k 2 + l 2) + (k 1 + l 1 + (k 2 + l 2)) =
        k 0 + k 2 + (k 1 + k 2) + (l 0 + l 2 + (l 1 + l 2)) := by ring
    rw [h2]
    exact hke.add hle
  exact h (Submodule.mul_mem_mul hp hq)

/-- `V_1` is not closed under multiplication: it contains `x₁ * x₂` and not its square. -/
theorem sq_notMem_degreeSubmodule_one [Nontrivial R] :
    (X 0 * X 1 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R 1 ∧
      ((X 0 * X 1) ^ 2 : MvPolynomial (Fin 3) R) ∉ degreeSubmodule R 1 := by
  refine ⟨(X_zero_mul_X_one_mem_degreeSubmodule_iff R 1).mpr le_rfl, ?_⟩
  have h := monomial_mem_degreeSubmodule_iff R 1 2 2 0
  simp only [pow_zero, mul_one] at h
  rw [mul_pow, h]
  simp

/-- Exchanging the variables `x₁` and `x₂` maps `V_n` onto itself. -/
theorem map_rename_swap_degreeSubmodule (n : ℕ) :
    (degreeSubmodule R n).map (rename (Equiv.swap (0 : Fin 3) 1)).toLinearMap =
      degreeSubmodule R n := by
  have hle : ∀ n, (degreeSubmodule R n).map (rename (Equiv.swap (0 : Fin 3) 1)).toLinearMap ≤
      degreeSubmodule R n := by
    intro n
    rw [degreeSubmodule_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a₁, a₂, b, hl, hr, he, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨a₂, a₁, b, hr, hl, by rwa [add_comm], ?_⟩
    have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, h2]
    ring
  refine le_antisymm (hle n) fun p hp => ?_
  refine ⟨rename (Equiv.swap (0 : Fin 3) 1) p, hle n ⟨p, hp, rfl⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply, rename_rename]
  have : (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) ∘ Equiv.swap (0 : Fin 3) 1 = id := by
    funext i
    simp
  rw [this, rename_id_apply]

/-- The union of the `V_n` consists of the polynomials all of whose monomials
`x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` have `a₁ + a₂` even. -/
theorem exists_mem_degreeSubmodule_iff (p : MvPolynomial (Fin 3) R) :
    (∃ n, p ∈ degreeSubmodule R n) ↔ ∀ m : Fin 3 →₀ ℕ, coeff m p ≠ 0 → Even (m 0 + m 1) := by
  have h : ∀ m : Fin 3 →₀ ℕ, Even (m 0 + m 1 + 2 * m 2) ↔ Even (m 0 + m 1) := fun m => by
    rw [Nat.even_add]
    simp
  constructor
  · rintro ⟨n, hn⟩ m hm
    exact (h m).mp (((mem_degreeSubmodule_iff R n p).mp hn m hm).2.2)
  · intro hp
    refine ⟨p.support.sup fun m => m 0 + m 1 + m 2, (mem_degreeSubmodule_iff R _ p).mpr ?_⟩
    intro m hm
    have hle : m 0 + m 1 + m 2 ≤ p.support.sup fun m => m 0 + m 1 + m 2 :=
      Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 0 + m 1 + m 2)
        (MvPolynomial.mem_support_iff.mpr hm)
    exact ⟨by omega, by omega, (h m).mpr (hp m hm)⟩

end Skein.TwicePuncturedDisc.DegreeSubmoduleSanity
