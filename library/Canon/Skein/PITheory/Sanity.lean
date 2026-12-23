import Canon.Skein.PITheory
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Canon.Algebra.Central.Simple
import Canon.RingTheory.PolynomialIdentity.Basic

namespace PITheorySanity

open Canon.Skein

/-- The generator `xᵢ` of `ℤ⟨x₀, …, x_{n-1}⟩`. -/
abbrev gen {n : ℕ} (i : Fin n) : NCPoly n := FreeAlgebra.ι ℤ i

/-- The commutator `x₀x₁ - x₁x₀ ∈ ℤ⟨x₀, x₁⟩`. -/
abbrev comm₂ : NCPoly 2 := gen 0 * gen 1 - gen 1 * gen 0

/-- The word `x₀x₁x₀`. -/
abbrev word010 : FreeMonoid (Fin 2) := FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 0

/-- The matrix unit `E_{ij}` of `M₂(ℤ)`. -/
abbrev unit₂ (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single i j 1

/-- The multilinear monomial `x₀x₁x₂x₃`, in the `2·1² + 2 = 4` variables of `g₁`. -/
abbrev prod₄ : NCPoly 4 := gen 0 * gen 1 * gen 2 * gen 3

/-- The monomial `x₀²x₂x₃`: homogeneous of degree 4 but not multilinear. -/
abbrev sq₄ : NCPoly 4 := gen 0 * gen 0 * gen 2 * gen 3

/-- The relabelling `e` of the docstring of `razmyslov`: `xᵢ ↦ i`, `yᵢ ↦ n² + i`, `z ↦ 2n²`,
`w ↦ 2n² + 1`, from the variables of `FreeAlgebra.razmyslov n` to `Fin (2n² + 2)`. -/
abbrev razmyslovRelabel (n : ℕ) : Fin (n ^ 2) ⊕ Fin (n ^ 2) ⊕ Fin 2 ≃ Fin (2 * n ^ 2 + 2) :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by ring))

theorem equiv_gen {n : ℕ} (i : Fin n) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℤ i) =
      MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem mem_support_single {α : Type*} (v w : FreeMonoid α) :
    v ∈ (MonoidAlgebra.single w (1 : ℤ)).coeff.support ↔ v = w := by
  rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_single]
  simp

theorem word01_ne : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 ≠
    FreeMonoid.of 1 * FreeMonoid.of 0 := fun h => by
  simpa using congrArg FreeMonoid.toList h

theorem single_zero_ne_single_one : unit₂ 0 0 ≠ unit₂ 1 1 := fun h => by
  simpa [Matrix.single_apply] using congrFun (congrFun h 0) 0

/-- The monomial expansion of the commutator. Catches a `monomials` that negates or reorders
words. Catalogue: qt-def-monic-polynomial-noncommutative--skein-flat. -/
theorem coeff_comm₂ : (monomials comm₂).coeff =
    Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 1) 1 -
      Finsupp.single (FreeMonoid.of 1 * FreeMonoid.of 0) 1 := by
  simp only [monomials, comm₂, gen, map_sub, map_mul, equiv_gen, MonoidAlgebra.single_mul_single,
    mul_one, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]

/-- The commutator's support is `{x₀x₁, x₁x₀}`. Catalogue:
qt-def-multilinear-polynomial--skein-flat. -/
theorem support_comm₂ : ∀ w ∈ (monomials comm₂).coeff.support,
    w = FreeMonoid.of 0 * FreeMonoid.of 1 ∨ w = FreeMonoid.of 1 * FreeMonoid.of 0 := by
  classical
  intro w hw
  rw [coeff_comm₂] at hw
  rcases Finset.mem_union.1 (Finsupp.support_sub hw) with h | h
  · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))

/-- The support of `x₀x₁x₂x₃` is that one word. Catalogue:
qt-def-razmyslov-polynomial--skein-flat. -/
theorem mem_support_prod₄ (w : FreeMonoid (Fin 4)) : w ∈ (monomials prod₄).coeff.support ↔
    w = FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 * FreeMonoid.of 3 := by
  simp only [monomials, prod₄, gen, map_mul, equiv_gen, MonoidAlgebra.single_mul_single, mul_one,
    mem_support_single]

/-- The word `x₀²x₂x₃` lies in the support of `x₀²x₂x₃`. Catalogue:
qt-def-razmyslov-polynomial--skein-flat. -/
theorem mem_support_sq₄ : FreeMonoid.of 0 * FreeMonoid.of 0 * FreeMonoid.of 2 * FreeMonoid.of 3 ∈
    (monomials sq₄).coeff.support := by
  simp only [monomials, sq₄, gen, map_mul, equiv_gen, MonoidAlgebra.single_mul_single, mul_one,
    mem_support_single]

/-- Agreement with Mathlib's `FreeAlgebra`: in `ℤ⟨x₀, x₁⟩` the variables do not commute, so
`NCPoly` is not a commutative polynomial ring. Catalogue:
qt-not-free-associative-ring-on-n-generators--skein-flat. -/
theorem ncPoly_noncomm :
    (FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 : NCPoly 2) ≠ FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0 := by
  intro h
  have h' := congrArg (fun p => (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff
    (FreeMonoid.of 0 * FreeMonoid.of 1)) h
  simp [equiv_gen, MonoidAlgebra.single_mul_single, word01_ne] at h'

/-- In `x₀x₁x₀` the exponent of `x₀` is `2` and that of `x₁` is `1`, the number of times each
letter occurs in `FreeMonoid.toList`. Catches an exponent that ignores the variable (the word
length). Catalogue: qt-def-linear-polynomial-in-a-variable--skein-flat. -/
theorem monomialExponent_word : monomialExponent word010 0 = 2 ∧
    monomialExponent word010 1 = (FreeMonoid.toList word010).count 1 ∧
      monomialExponent word010 1 = 1 := by
  refine ⟨by decide, rfl, by decide⟩

/-- `x₀x₁x₀` has total degree `3`, Mathlib's `FreeMonoid.length`. Catches a degree that
counts distinct variables. Catalogue: qt-def-monic-polynomial-noncommutative--skein-flat. -/
theorem monomialDegree_word : monomialDegree word010 = FreeMonoid.length word010 ∧
    monomialDegree word010 = 3 :=
  ⟨rfl, by decide⟩

/-- The expansion of `x₀x₁` is the single word `x₀x₁` with coefficient `1`, as Mathlib's
`FreeAlgebra.equivMonoidAlgebraFreeMonoid` gives it. Catches a sign flip. Catalogue:
qt-not-free-associative-ring-on-n-generators--skein-flat. -/
theorem monomials_gen_mul_gen :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (gen 0 * gen 1 : NCPoly 2) =
        monomials (gen 0 * gen 1) ∧
      monomials (gen 0 * gen 1 : NCPoly 2) =
        MonoidAlgebra.single (FreeMonoid.of 0 * FreeMonoid.of 1) 1 := by
  refine ⟨rfl, ?_⟩
  simp only [monomials, gen, map_mul, equiv_gen, MonoidAlgebra.single_mul_single, mul_one]

/-- `x₀x₁` is linear in `x₀`. Catches a reading of ⸢linear⸣ under which `x₀x₁` would not count.
Catalogue: qt-def-linear-polynomial-in-a-variable--skein-flat. -/
theorem isLinearIn_gen_mul_gen : IsLinearIn (gen 0 * gen 1 : NCPoly 2) 0 := by
  intro w hw
  rw [monomials_gen_mul_gen.2, mem_support_single] at hw
  subst hw
  decide

/-- `x₁` is not linear in `x₀`: `x₀` must occur exactly once, not at most once.
Catalogue: qt-def-linear-polynomial-in-a-variable--skein-flat. -/
theorem not_isLinearIn_gen_one : ¬ IsLinearIn (gen 1 : NCPoly 2) 0 := fun h =>
  absurd (h (FreeMonoid.of 1) (by simp only [monomials, gen, equiv_gen, mem_support_single]))
    (by decide)

/-- The zero polynomial is linear in every variable, vacuously: it has no monomials. Catches a definition asking for some monomial with exponent
`1`. Catalogue: qt-def-linear-polynomial-in-a-variable--skein-flat. -/
theorem isLinearIn_zero {n : ℕ} (i : Fin n) : IsLinearIn (0 : NCPoly n) i := by
  intro w hw
  simp [monomials] at hw

/-- The commutator `x₀x₁ - x₁x₀` is multilinear. Catalogue:
qt-def-multilinear-polynomial--skein-flat. -/
theorem isMultilinear_comm₂ : IsMultilinear comm₂ := by
  intro i w hw
  rcases support_comm₂ w hw with rfl | rfl <;> fin_cases i <;> decide

/-- `x₀ ∈ ℤ⟨x₀, x₁⟩` is not multilinear: it is not linear in `x₁`. Catches a definition that asks
for linearity in only some variable rather than in every variable.
Catalogue: qt-def-multilinear-polynomial--skein-flat. -/
theorem not_isMultilinear_gen : ¬ IsMultilinear (gen 0 : NCPoly 2) := fun h =>
  absurd (h 1 (FreeMonoid.of 0) (by simp only [monomials, gen, equiv_gen, mem_support_single]))
    (by decide)

/-- The zero polynomial is multilinear, vacuously: it is linear in every variable
(`isLinearIn_zero`). Catches a definition asking for some monomial linear in every variable.
Catalogue: qt-def-multilinear-polynomial--skein-flat. -/
theorem isMultilinear_zero (n : ℕ) : IsMultilinear (0 : NCPoly n) :=
  fun i => isLinearIn_zero i

/-- The commutator is monic: its top-degree word `x₀x₁` has coefficient `1`. Catalogue:
qt-def-monic-polynomial-noncommutative--skein-flat. -/
theorem isMonic_comm₂ : IsMonic comm₂ := by
  classical
  have hmem : FreeMonoid.of 0 * FreeMonoid.of 1 ∈ (monomials comm₂).coeff.support := by
    rw [coeff_comm₂]
    simp [word01_ne]
  refine ⟨_, hmem, le_antisymm (Finset.le_sup hmem) (Finset.sup_le fun v hv => ?_), Or.inl ?_⟩
  · rcases support_comm₂ v hv with rfl | rfl <;> decide
  · rw [coeff_comm₂]
    simp [word01_ne]

/-- `-x₀` is monic: a top coefficient `-1` counts. Catches ⸢coefficient 1⸣ alone.
Catalogue: qt-def-monic-polynomial-noncommutative--skein-flat. -/
theorem isMonic_neg_gen : IsMonic (-gen 0 : NCPoly 1) := by
  have hc : (monomials (-gen 0 : NCPoly 1)).coeff = Finsupp.single (FreeMonoid.of 0) (-1) := by
    simp [monomials, equiv_gen, MonoidAlgebra.coeff_neg]
  refine ⟨FreeMonoid.of 0, by simp [hc], by simp [hc], Or.inr (by simp [hc])⟩

/-- The zero polynomial is not monic (else every ring would be PI). Catalogue:
qt-def-monic-polynomial-noncommutative--skein-flat. -/
theorem not_isMonic_zero : ¬ IsMonic (0 : NCPoly 1) := by
  rintro ⟨w, hw, -⟩
  simp [monomials] at hw

/-- `2x₀² + x₀` is not monic: its coefficient `1` sits below the top degree. Catches a
definition that does not require the coefficient `1` to sit on a monomial of top degree.
Catalogue: qt-def-monic-polynomial-noncommutative--skein-flat. -/
theorem not_isMonic_two_sq_add :
    ¬ IsMonic (gen 0 * gen 0 + gen 0 * gen 0 + gen 0 : NCPoly 1) := by
  classical
  rintro ⟨w, hu, hdeg, hc⟩
  have hne : FreeMonoid.of (0 : Fin 1) * FreeMonoid.of 0 ≠ FreeMonoid.of 0 := fun h => by
    simpa using congrArg FreeMonoid.toList h
  have hco : (monomials (gen 0 * gen 0 + gen 0 * gen 0 + gen 0 : NCPoly 1)).coeff =
      Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 0) 1 +
        Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 0) 1 +
          Finsupp.single (FreeMonoid.of 0) 1 := by
    simp only [monomials, gen, map_add, map_mul, equiv_gen, MonoidAlgebra.single_mul_single,
      mul_one, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
  have hmem : FreeMonoid.of 0 * FreeMonoid.of 0 ∈
      (monomials (gen 0 * gen 0 + gen 0 * gen 0 + gen 0 : NCPoly 1)).coeff.support := by
    rw [hco, Finsupp.mem_support_iff]
    simp [hne]
  have hle := Finset.le_sup (f := monomialDegree) hmem
  rw [← hdeg] at hle
  rw [hco] at hu hc
  by_cases h : w = FreeMonoid.of 0 * FreeMonoid.of 0
  · subst h
    simp [hne] at hc
  · by_cases h' : w = FreeMonoid.of 0
    · subst h'
      exact absurd hle (by decide)
    · simp [Ne.symm h, Ne.symm h'] at hu

/-- `x₀x₁` at `(E₀₁, E₁₀)` in `M₂(ℤ)` is `E₀₀`, as Mathlib's `FreeAlgebra.lift` computes it.
Catches a reversed variable order or product order. Catalogue:
qt-not-f-r-evaluations-of-a-polynomial-on-a-ring--skein-flat. -/
theorem polyEval_matrix :
    polyEval (gen 0 * gen 1 : NCPoly 2) ![unit₂ 0 1, unit₂ 1 0] = unit₂ 0 0 ∧
      FreeAlgebra.lift ℤ ![unit₂ 0 1, unit₂ 1 0] (gen 0 * gen 1 : NCPoly 2) = unit₂ 0 0 := by
  constructor <;> simp [polyEval, gen, unit₂, Matrix.single_mul_single_same]

/-- A ring homomorphism carries `f(r)` to `f(φ ∘ r)` (characterisation item 2). Catalogue:
qt-not-f-r-evaluations-of-a-polynomial-on-a-ring--skein-flat. -/
theorem polyEval_map {n : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (p : NCPoly n)
    (r : Fin n → R) : φ (polyEval p r) = polyEval p (φ ∘ r) := by
  induction p using FreeAlgebra.induction with
  | grade0 c => simp [polyEval]
  | grade1 i => simp [polyEval]
  | mul a b ha hb => simp_all [polyEval]
  | add a b ha hb => simp_all [polyEval]

/-- Evaluating at the generators themselves returns the polynomial. Catches an evaluation that
permutes the variables. Catalogue:
qt-not-f-r-evaluations-of-a-polynomial-on-a-ring--skein-flat. -/
theorem polyEval_gen_self {n : ℕ} (p : NCPoly n) : polyEval p (FreeAlgebra.ι ℤ) = p := by
  induction p using FreeAlgebra.induction with
  | grade0 c => simp [polyEval, eq_intCast]
  | grade1 i => simp [polyEval]
  | mul a b ha hb => simp_all [polyEval]
  | add a b ha hb => simp_all [polyEval]

/-- The commutator is an identity of every commutative ring. Catalogue:
qt-def-polynomial-identity--skein-flat. -/
theorem isPolynomialIdentity_comm₂ (R : Type*) [CommRing R] : IsPolynomialIdentity comm₂ R := by
  intro r
  simp only [polyEval, comm₂, gen, map_sub, map_mul, FreeAlgebra.lift_ι_apply]
  rw [mul_comm, sub_self]

/-- The commutator is an identity of `ℤ`. Catalogue: qt-def-polynomial-identity--skein-flat. -/
theorem isPolynomialIdentity_comm₂_int : IsPolynomialIdentity comm₂ ℤ :=
  isPolynomialIdentity_comm₂ ℤ

/-- The commutator is not an identity of `M₂(ℤ)`: `E₀₁E₁₀ - E₁₀E₀₁ = E₀₀ - E₁₁`. Catches a
definition that asks the polynomial to vanish under only some substitution rather than under
every substitution. Catalogue: qt-def-polynomial-identity--skein-flat. -/
theorem not_isPolynomialIdentity_comm₂_matrix :
    ¬ IsPolynomialIdentity comm₂ (Matrix (Fin 2) (Fin 2) ℤ) := fun h =>
  single_zero_ne_single_one (by
    simpa [polyEval, gen, unit₂, Matrix.single_mul_single_same, sub_eq_zero] using
      h ![unit₂ 0 1, unit₂ 1 0])

/-- The zero polynomial is an identity of every ring: every substitution sends `0` to `0`.
Catches an identity notion that excludes `0` or asks for a nonzero value somewhere. Catalogue:
qt-def-polynomial-identity--skein-flat. -/
theorem isPolynomialIdentity_zero (n : ℕ) (R : Type*) [Ring R] :
    IsPolynomialIdentity (0 : NCPoly n) R := fun r => by
  simp [polyEval]

/-- Every commutative ring is PI, via the monic identity `x₀x₁ - x₁x₀`. Catalogue:
qt-def-pi-ring-ring-satisfying-a-polynomial-identity--skein-flat. -/
theorem isPIRing_of_commRing (R : Type*) [CommRing R] : Canon.Skein.IsPIRing R :=
  ⟨2, comm₂, isMonic_comm₂, isPolynomialIdentity_comm₂ R⟩

/-- `ℤ` is a PI ring. Catalogue:
qt-def-pi-ring-ring-satisfying-a-polynomial-identity--skein-flat. -/
theorem isPIRing_int : Canon.Skein.IsPIRing ℤ :=
  isPIRing_of_commRing ℤ

/-- The zero ring is PI: every polynomial is an identity of `PUnit`, the monic `-x₀` among them.
Catalogue: qt-def-pi-ring-ring-satisfying-a-polynomial-identity--skein-flat. -/
theorem isPIRing_punit : Canon.Skein.IsPIRing PUnit :=
  ⟨1, -gen 0, isMonic_neg_gen, fun _ => Subsingleton.elim _ _⟩

/-- The free ring on countably many letters is not PI: a polynomial vanishing at distinct letters
is zero, and a monic one is not. Catches dropping ⸢monic⸣ (the zero identity). Catalogue:
qt-def-pi-ring-ring-satisfying-a-polynomial-identity--skein-flat. -/
theorem not_isPIRing_freeAlgebra : ¬ Canon.Skein.IsPIRing (FreeAlgebra ℤ ℕ) := by
  rintro ⟨n, p, ⟨w, hw, -⟩, hp⟩
  let φ : FreeAlgebra ℤ ℕ →+* NCPoly n :=
    (FreeAlgebra.lift ℤ fun i => if h : i < n then FreeAlgebra.ι ℤ ⟨i, h⟩ else 0).toRingHom
  have h := congrArg φ (hp fun i => FreeAlgebra.ι ℤ (i : ℕ))
  have hφ : φ ∘ (fun i : Fin n => FreeAlgebra.ι ℤ (i : ℕ)) = FreeAlgebra.ι ℤ := by
    funext i
    simp [φ]
  rw [polyEval_map, map_zero, hφ, polyEval_gen_self] at h
  simp [h, monomials] at hw

/-- The commutator is homogeneous of degree `2`. Catalogue:
qt-def-central-polynomial--skein-flat. -/
theorem isHomogeneousOfDegree_comm₂ : IsHomogeneousOfDegree comm₂ 2 := fun w hw => by
  rcases support_comm₂ w hw with rfl | rfl <;> decide

/-- `x₀` is not homogeneous of degree `2`. Catches a definition of homogeneity that does not
check the degree of each monomial against the given degree.
Catalogue: qt-def-central-polynomial--skein-flat. -/
theorem not_isHomogeneousOfDegree_gen : ¬ IsHomogeneousOfDegree (gen 0 : NCPoly 1) 2 := fun h =>
  absurd (h (FreeMonoid.of 0) (by simp only [monomials, gen, equiv_gen, mem_support_single]))
    (by decide)

/-- `x₀` is a central polynomial for `ℤ`. Catalogue: qt-def-central-polynomial--skein-flat. -/
theorem isCentralPolynomial_gen_int : IsCentralPolynomial (gen 0 : NCPoly 1) ℤ := by
  refine ⟨⟨1, one_pos, fun w hw => ?_⟩, fun r => Subring.mem_center_iff.2 fun g => mul_comm g _,
    fun h => ?_⟩
  · rw [(by simpa only [monomials, gen, equiv_gen, mem_support_single] using hw :
      w = FreeMonoid.of 0)]
    decide
  · simpa [polyEval, gen] using h fun _ => 1

/-- The constant `1`, of degree `0`, is not a central polynomial, though its values are central
and nonzero. Catches a definition that admits polynomials of degree `0`.
Catalogue: qt-def-central-polynomial--skein-flat. -/
theorem not_isCentralPolynomial_one : ¬ IsCentralPolynomial (1 : NCPoly 1) ℤ := by
  rintro ⟨⟨d, hd, h⟩, -, -⟩
  have h1 : monomialDegree (1 : FreeMonoid (Fin 1)) = d :=
    h 1 (by simp [monomials, MonoidAlgebra.one_def])
  rw [show monomialDegree (1 : FreeMonoid (Fin 1)) = 0 by decide] at h1
  omega

/-- `x₀` is not central for `M₂(ℤ)`: `E₀₁` does not commute with `E₁₀`. Catches dropping
`f(R) ⊆ Z(R)`. Catalogue: qt-def-central-polynomial--skein-flat. -/
theorem not_isCentralPolynomial_gen_matrix :
    ¬ IsCentralPolynomial (gen 0 : NCPoly 1) (Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨-, hc, -⟩
  have h := Subring.mem_center_iff.1 (hc fun _ => unit₂ 0 1) (unit₂ 1 0)
  exact single_zero_ne_single_one
    (by simpa [polyEval, gen, unit₂, Matrix.single_mul_single_same] using h.symm)

/-- The commutator is not central for `ℤ`: it is an identity there. Catches dropping
`f(R) ≠ {0}`. Catalogue: qt-def-central-polynomial--skein-flat. -/
theorem not_isCentralPolynomial_comm₂_int : ¬ IsCentralPolynomial comm₂ ℤ := fun h =>
  h.2.2 isPolynomialIdentity_comm₂_int

/-- `M₂(ℚ)` is central simple over `ℚ` (and Mathlib's `Algebra.IsCentral` holds). Catches
⸢central⸣ read as ⸢commutative⸣. Catalogue: qt-def-pi-degree--skein-flat. -/
theorem isCentralSimpleAlgebra_matrix : Algebra.IsCentral ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
    IsCentralSimpleAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `ℂ` is not central simple over `ℝ`: `i` is central and not real. Catches dropping
`Algebra.IsCentral`. Catalogue: qt-def-pi-degree--skein-flat. -/
theorem not_isCentralSimpleAlgebra_complex : ¬ IsCentralSimpleAlgebra ℝ ℂ := by
  rintro ⟨hc, -, -⟩
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1
    (hc.out (Subalgebra.mem_center_iff.2 fun z => mul_comm z Complex.I))
  simpa using congrArg Complex.im hr

/-- Agreement with the library's `Algebra.IsCentralSimple`: the same three conditions.
Catalogue: qt-def-pi-degree--skein-flat. -/
theorem isCentralSimpleAlgebra_iff_isCentralSimple (k D : Type*) [Field k] [Ring D]
    [Algebra k D] : IsCentralSimpleAlgebra k D ↔ Algebra.IsCentralSimple k D :=
  ⟨fun ⟨hc, hs, hf⟩ => ⟨hc, hs, hf⟩, fun ⟨hc, hs, hf⟩ => ⟨hc, hs, hf⟩⟩

/-- `ℚ` has PI degree `1`: `ℚ ⊗ ℚ̄ ≅ ℚ̄ ≅ M₁(ℚ̄)`. Catalogue: qt-def-pi-degree--skein-flat. -/
theorem isPIDegree_rat_one : IsPIDegree ℚ ℚ 1 := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℚ) (A := ℚ) (B := AlgebraicClosure ℚ)
  have hbij : Function.Bijective
      (Algebra.ofId (AlgebraicClosure ℚ) (Matrix (Fin 1) (Fin 1) (AlgebraicClosure ℚ))) := by
    refine ⟨fun a b h => by simpa [Matrix.algebraMap_matrix_apply] using congrFun (congrFun h 0) 0,
      fun M => ⟨M 0 0, ?_⟩⟩
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.algebraMap_matrix_apply]
  refine ⟨one_pos, ⟨(AlgEquiv.ofRingEquiv
    (f := (Algebra.TensorProduct.lid ℚ (AlgebraicClosure ℚ)).toRingEquiv) fun x => ?_).trans
      (AlgEquiv.ofBijective _ hbij)⟩⟩
  show Algebra.TensorProduct.lid ℚ (AlgebraicClosure ℚ) ((1 : ℚ) ⊗ₜ x) = x
  simp

/-- `Mₙ(K)` has PI degree `n` for every field `K` and `n ≥ 1` (the source's example and
characterisation item 2): `Mₙ(K) ⊗ K̄ ≅ K̄ ⊗ Mₙ(K) ≅ Mₙ(K̄)` as `K̄`-algebras, via Mathlib's
`matrixEquivTensor`. Catches a PI degree read as the dimension, whether the matrix size is
`√n` or `n²`. Catalogue: qt-def-pi-degree--skein-flat. -/
theorem isPIDegree_matrix (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    IsPIDegree K (Matrix (Fin n) (Fin n) K) n := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := K) (A := Matrix (Fin n) (Fin n) K)
    (B := AlgebraicClosure K)
  refine ⟨hn, ⟨AlgEquiv.ofRingEquiv
    (f := ((Algebra.TensorProduct.comm K _ _).trans
      (matrixEquivTensor (Fin n) K (AlgebraicClosure K)).symm).toRingEquiv) fun a => ?_⟩⟩
  show (matrixEquivTensor (Fin n) K (AlgebraicClosure K)).symm
    (Algebra.TensorProduct.comm K _ _ (1 ⊗ₜ a)) = _
  rw [Algebra.TensorProduct.comm_tmul, matrixEquivTensor_apply_symm]
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]

/-- `ℚ` does not have PI degree `2`: `ℚ ⊗ ℚ̄` is commutative and `M₂(ℚ̄)` is not. Catches a PI
degree read as the dimension `n²`. Catalogue: qt-def-pi-degree--skein-flat. -/
theorem not_isPIDegree_rat_two : ¬ IsPIDegree ℚ ℚ 2 := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℚ) (A := ℚ) (B := AlgebraicClosure ℚ)
  rintro ⟨-, ⟨e⟩⟩
  have h := congrArg e
    (mul_comm (e.symm (Matrix.single 0 1 1)) (e.symm (Matrix.single 1 0 1)))
  simp only [map_mul, AlgEquiv.apply_symm_apply, Matrix.single_mul_single_same] at h
  simpa [Matrix.single_apply] using congrFun (congrFun h 0) 0

/-- No algebra has PI degree `0` (the zero ring included, where `0 ⊗ k̄ ≅ M₀(k̄)`). Catches
dropping `0 < n`. Catalogue: qt-def-pi-degree--skein-flat. -/
theorem not_isPIDegree_zero (k D : Type*) [Field k] [Ring D] [Algebra k D] :
    ¬ IsPIDegree k D 0 := fun h =>
  lt_irrefl 0 h.1

/-- An algebra of PI degree `1` is commutative: it embeds in `D ⊗ k̄ ≅ M₁(k̄)`. Catalogue:
qt-def-pi-degree--skein-flat. -/
theorem commute_of_isPIDegree_one {k D : Type*} [Field k] [Ring D] [Algebra k D]
    (h : IsPIDegree k D 1) (a b : D) : a * b = b * a := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := k) (A := D) (B := AlgebraicClosure k)
  obtain ⟨-, ⟨e⟩⟩ := h
  apply Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := D)
    (B := AlgebraicClosure k) (algebraMap k (AlgebraicClosure k)).injective
  apply e.injective
  simp only [map_mul]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- `g₀ = 0`: for `n = 0` the sum over the positions `k : Fin 0` is empty. This is the junk
value (the source's `n` is a PI degree, so `n ≥ 1`). Catalogue:
qt-def-razmyslov-polynomial--skein-flat. -/
theorem razmyslov_zero : razmyslov 0 = 0 := by
  simp only [razmyslov]
  exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun k _ => absurd k.2 (by simp)

/-- `g₁ = x w y z = x₀x₃x₁x₂`: one permutation and one position, so a single multilinear
monomial with coefficient `+1`. Catches a sign flip `g ↦ -g` and a relabelling that swaps
`z` and `w`. Catalogue: qt-def-razmyslov-polynomial--skein-flat. -/
theorem razmyslov_one : razmyslov 1 = gen 0 * gen 3 * gen 1 * gen 2 := by
  simp only [razmyslov]
  rw [Fintype.sum_eq_single 1 (fun σ h => absurd ((by decide :
      ∀ τ : Equiv.Perm (Fin (1 ^ 2)), τ = 1) σ) h),
    Fintype.sum_eq_single 0 (fun k h => absurd ((by decide : ∀ j : Fin (1 ^ 2), j = 0) k) h)]
  simp [List.finRange_succ, List.insertIdx, mul_assoc]
  rfl

/-- The support of `g₁` is the one word `x₀x₃x₁x₂`. Catalogue:
qt-def-razmyslov-polynomial--skein-flat. -/
theorem mem_support_razmyslov_one (w : FreeMonoid (Fin (2 * 1 ^ 2 + 2))) :
    w ∈ (monomials (razmyslov 1)).coeff.support ↔
      w = FreeMonoid.of 0 * FreeMonoid.of 3 * FreeMonoid.of 1 * FreeMonoid.of 2 := by
  rw [razmyslov_one]
  simp only [monomials, gen, map_mul, equiv_gen, MonoidAlgebra.single_mul_single, mul_one,
    mem_support_single]

/-- `g₁` is multilinear. Catalogue: qt-def-razmyslov-polynomial--skein-flat. -/
theorem isMultilinear_razmyslov_one : IsMultilinear (razmyslov 1) := by
  intro i w hw
  rw [(mem_support_razmyslov_one w).1 hw]
  revert i
  decide

/-- `g₁` is homogeneous of degree `2·1² + 2 = 4`. Catalogue:
qt-def-razmyslov-polynomial--skein-flat. -/
theorem isHomogeneousOfDegree_razmyslov_one : IsHomogeneousOfDegree (razmyslov 1) 4 := by
  intro w hw
  rw [(mem_support_razmyslov_one w).1 hw]
  decide

/-- `g₁` has the defining properties: multilinear, homogeneous of degree `4`, and central for
every central simple algebra of PI degree `1`. Catalogue:
qt-def-razmyslov-polynomial--skein-flat. -/
theorem isRazmyslovPolynomial_razmyslov_one : IsRazmyslovPolynomial 1 (razmyslov 1) := by
  refine ⟨isMultilinear_razmyslov_one, isHomogeneousOfDegree_razmyslov_one,
    fun k D _ _ _ hD h1 => ⟨⟨4, by norm_num, isHomogeneousOfDegree_razmyslov_one⟩,
      fun r => Subring.mem_center_iff.2 fun a => commute_of_isPIDegree_one h1 a _, fun h => ?_⟩⟩
  have := hD.isSimpleRing
  simpa [polyEval, razmyslov_one, gen] using h fun _ => (1 : D)

/-- `x₀x₁x₂x₃` satisfies the helper predicate `IsRazmyslovPolynomial 1`: it is multilinear of
degree `2·1² + 2 = 4` and central for every central simple algebra of PI degree `1` (these are
commutative). It is NOT the first Razmyslov polynomial, which is `g₁ = x₀x₃x₁x₂`
(`razmyslov_one`); so the predicate does not determine `g₁`. Catches a wrong degree `2n²`.
Catalogue: qt-def-razmyslov-polynomial--skein-flat. -/
theorem isRazmyslovPolynomial_one : IsRazmyslovPolynomial 1 prod₄ := by
  refine ⟨fun i w hw => ?_, fun w hw => ?_, fun k D _ _ _ hD h1 =>
    ⟨⟨4, by norm_num, fun w hw => ?_⟩,
      fun r => Subring.mem_center_iff.2 fun a => commute_of_isPIDegree_one h1 a _, fun h => ?_⟩⟩
  · rw [(mem_support_prod₄ w).1 hw]
    revert i
    decide
  · rw [(mem_support_prod₄ w).1 hw]
    decide
  · rw [(mem_support_prod₄ w).1 hw]
    decide
  · have := hD.isSimpleRing
    simpa [polyEval, prod₄, gen] using h fun _ => (1 : D)

/-- `0` is not a first Razmyslov polynomial: it is an identity of `ℚ`, which is central simple
of PI degree `1`. Catches dropping centrality. Catalogue:
qt-def-razmyslov-polynomial--skein-flat. -/
theorem not_isRazmyslovPolynomial_zero : ¬ IsRazmyslovPolynomial.{0, 0} 1 0 := fun h =>
  (h.2.2 ℚ ℚ ⟨inferInstance, inferInstance, inferInstance⟩ isPIDegree_rat_one).2.2
    fun r => by simp [polyEval]

/-- `x₀²x₂x₃` is not a Razmyslov polynomial: it is not linear in `x₀`, though it is homogeneous
of degree `4` and central on commutative algebras. Catches dropping multilinearity.
Catalogue: qt-def-razmyslov-polynomial--skein-flat. -/
theorem not_isRazmyslovPolynomial_sq : ¬ IsRazmyslovPolynomial 1 sq₄ := by
  rintro ⟨h, -⟩
  exact absurd (h (0 : Fin 4) _ mem_support_sq₄) (by decide)

/-- Agreement with `FreeAlgebra.IsLinearIn`: the same predicate on `ℤ⟨x₀, …, x_{n-1}⟩`.
Catalogue: qt-def-linear-polynomial-in-a-variable--skein-flat. -/
theorem isLinearIn_iff {n : ℕ} (p : NCPoly n) (i : Fin n) :
    IsLinearIn p i ↔ FreeAlgebra.IsLinearIn p i :=
  Iff.rfl

/-- Agreement with `FreeAlgebra.IsMultilinear`. Catalogue:
qt-def-multilinear-polynomial--skein-flat. -/
theorem isMultilinear_iff {n : ℕ} (p : NCPoly n) :
    IsMultilinear p ↔ FreeAlgebra.IsMultilinear p :=
  Iff.rfl

/-- Agreement with `FreeAlgebra.Monic`, which asks for a word of maximal length with unit
coefficient: the units of `ℤ` are `±1`, and a word of maximal length in the support attains the
supremum of the degrees. Catalogue:
qt-def-monic-polynomial-noncommutative--skein-flat. -/
theorem isMonic_iff {n : ℕ} (p : NCPoly n) : IsMonic p ↔ FreeAlgebra.Monic p := by
  constructor
  · rintro ⟨w, -, hdeg, hc⟩
    refine ⟨w, Int.isUnit_iff.2 hc, fun v hv => ?_⟩
    have := Finset.le_sup (f := monomialDegree) hv
    exact (hdeg ▸ this :)
  · rintro ⟨w, hu, hle⟩
    have hw : w ∈ (monomials p).coeff.support := Finsupp.mem_support_iff.2 hu.ne_zero
    exact ⟨w, hw, le_antisymm (Finset.le_sup hw) (Finset.sup_le hle), Int.isUnit_iff.1 hu⟩

/-- The set `f(R)` of the definition is `Set.range (polyEval p)`, which is the library's
`FreeAlgebra.evalSet R p`. Catalogue:
qt-not-f-r-evaluations-of-a-polynomial-on-a-ring--skein-flat. -/
theorem range_polyEval {n : ℕ} (p : NCPoly n) (R : Type*) [Ring R] :
    Set.range (fun r : Fin n → R => polyEval p r) = FreeAlgebra.evalSet R p :=
  rfl

/-- Agreement with `FreeAlgebra.IsPolynomialIdentity` (`f(R) = {0}`): `f(R)` is never empty.
Catalogue: qt-def-polynomial-identity--skein-flat. -/
theorem isPolynomialIdentity_iff {n : ℕ} (p : NCPoly n) (R : Type*) [Ring R] :
    IsPolynomialIdentity p R ↔ FreeAlgebra.IsPolynomialIdentity R p := by
  rw [FreeAlgebra.IsPolynomialIdentity, ← range_polyEval, Set.eq_singleton_iff_unique_mem]
  exact ⟨fun h => ⟨⟨0, h 0⟩, by rintro _ ⟨r, rfl⟩; exact h r⟩, fun h r => h.2 _ ⟨r, rfl⟩⟩

/-- Agreement with the library's root `IsPIRing`, through `isMonic_iff` and
`isPolynomialIdentity_iff`. Catalogue:
qt-def-pi-ring-ring-satisfying-a-polynomial-identity--skein-flat. -/
theorem isPIRing_iff (R : Type*) [Ring R] : Canon.Skein.IsPIRing R ↔ _root_.IsPIRing R := by
  simp only [Canon.Skein.IsPIRing, _root_.IsPIRing, isMonic_iff, isPolynomialIdentity_iff]

/-- Agreement with `FreeAlgebra.IsCentralPolynomial`.
Catalogue: qt-def-central-polynomial--skein-flat. -/
theorem isCentralPolynomial_iff {n : ℕ} (p : NCPoly n) (R : Type*) [Ring R] :
    IsCentralPolynomial p R ↔ FreeAlgebra.IsCentralPolynomial R p := by
  rw [IsCentralPolynomial, FreeAlgebra.IsCentralPolynomial, ← isPolynomialIdentity_iff,
    ← range_polyEval, Set.range_subset_iff]
  rfl

/-- The relabelling equation: `razmyslov n` is the library's `FreeAlgebra.razmyslov n` with its
variables `Fin (n²) ⊕ Fin (n²) ⊕ Fin 2` renamed along `e = razmyslovRelabel n`.
Catalogue: qt-def-razmyslov-polynomial--skein-flat. -/
theorem razmyslov_eq_lift (n : ℕ) : razmyslov n =
    FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ razmyslovRelabel n) (FreeAlgebra.razmyslov n) := by
  simp only [razmyslov, FreeAlgebra.razmyslov, FreeAlgebra.razmyslovWord, map_sum, map_zsmul,
    map_list_prod]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
  rw [List.map_map]
  congr 2
  simp only [Function.comp_def, FreeAlgebra.lift_ι_apply]
  rw [show (fun x => FreeAlgebra.ι ℤ (razmyslovRelabel n x)) =
      FreeAlgebra.ι ℤ ∘ razmyslovRelabel n from rfl, ← List.map_map]
  congr 1
  rw [List.map_insertIdx, List.map_rotate, List.map_append, List.map_flatMap]
  rfl

end PITheorySanity
