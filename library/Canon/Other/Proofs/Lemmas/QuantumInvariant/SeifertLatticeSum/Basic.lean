import Canon.Other.Proofs.Lemmas.LinearAlgebra.Alternant
import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.Torus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lattice sums of Seifert type

For `s` exceptional fibres over a surface of genus `h` the invariant of `SU(n)` at `r` is, up to
elementary factors, the sum over `λ ∈ ℤ ^ n` modulo `r` of the product over the fibres of finite
combinations of `exp (2πi r θ)` times the alternant of `λ` at `exp (2πi (ξ + δ / r))`, divided by
the `s + 2h - 2` power of the Weyl denominator at `λ / r`. A tuple of terms is realisable when
unitary matrices conjugate to its points and `h` commutators multiply to one.

## Main definitions

* `Canon.SeifertSumData`, `Canon.SeifertSumData.latticeSum`,
`Canon.SeifertSumData.IsPeriodicFamily`,
  `Canon.SeifertSumData.IsRealisable`
-/

noncomputable section

namespace Canon

/-- The point `exp (2πi u)` of the torus. -/
def expTorus {n : ℕ} (u : Fin n → ℝ) : Fin n → Circle :=
  fun j => Circle.exp (2 * Real.pi * u j)

/-- The product of `2 sin (π (tᵢ - tⱼ))` over `i < j`. -/
def weylSine {n : ℕ} (t : Fin n → ℝ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    ((2 * Real.sin (Real.pi * (t p.1 - t p.2)) : ℝ) : ℂ)

/-- The data of the lattice sum of a Seifert fibred space with `s` exceptional fibres over a
surface of genus `h`: for each fibre finitely many coefficients, phases, points `ξ` and first
order shifts `δ`; `power` is the negative of the Euler characteristic of the punctured surface. -/
structure SeifertSumData (n : ℕ) where
  s : ℕ
  h : ℕ
  power : ℕ
  power_add_two : power + 2 = s + 2 * h
  terms : Fin s → ℕ
  coeff : ∀ i, Fin (terms i) → ℂ
  phase : ∀ i, Fin (terms i) → ℝ
  point : ∀ i, Fin (terms i) → Fin n → ℝ
  shift : ∀ i, Fin (terms i) → Fin n → ℝ

namespace SeifertSumData

variable {n : ℕ} (d : SeifertSumData n)

/-- The factor of the `i`th fibre. -/
def fibreFactor (i : Fin d.s) (r : ℕ) (l : Fin n → ℤ) : ℂ :=
  ∑ t, d.coeff i t * (Circle.exp (2 * Real.pi * d.phase i t) : ℂ) ^ r *
    alternant l (expTorus (d.point i t + (r : ℝ)⁻¹ • d.shift i t))

/-- The summand at `l`; it is zero where the Weyl denominator vanishes and the power is positive. -/
def summand (r : ℕ) (l : Fin n → ℤ) : ℂ :=
  (∏ i, d.fibreFactor i r l) / weylSine ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) ^ d.power

/-- The summand of a finite family of sums; for `SU(n)` the family is indexed by the centre. -/
def familySummand {κ : Type*} [Fintype κ] (D : κ → SeifertSumData n) (r : ℕ) (l : Fin n → ℤ) : ℂ :=
  ∑ k, (D k).summand r l

/-- The summand of the family is periodic modulo `r` in every coordinate. -/
def IsPeriodicFamily {κ : Type*} [Fintype κ] (D : κ → SeifertSumData n) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ l β : Fin n → ℤ,
    familySummand D r (l + (r : ℤ) • β) = familySummand D r l

/-- The sum of a family over `ℤ ^ n` modulo `r`. -/
def latticeSum {κ : Type*} [Fintype κ] (D : κ → SeifertSumData n) (r : ℕ) : ℂ :=
  ∑ l : Fin n → Fin r, familySummand D r fun j => (l j : ℤ)

/-- The phase of a tuple of terms, as a point of the circle. -/
def tuplePhase (t : ∀ i, Fin (d.terms i)) : Circle :=
  Circle.exp (2 * Real.pi * ∑ i, d.phase i (t i))

/-- The summand expanded over tuples. -/
theorem summand_eq_sum (r : ℕ) (l : Fin n → ℤ) :
    d.summand r l = ∑ t : ∀ i, Fin (d.terms i), (d.tuplePhase t : ℂ) ^ r * (∏ i, d.coeff i (t i)) *
      ((∏ i, alternant l (expTorus (d.point i (t i) + (r : ℝ)⁻¹ • d.shift i (t i)))) *
        (weylSine ((r : ℝ)⁻¹ • fun j => (l j : ℝ)) ^ d.power)⁻¹) := by
  rw [summand, div_eq_mul_inv]
  simp only [fibreFactor, Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : (d.tuplePhase t : ℂ) =
      ∏ i, (Circle.exp (2 * Real.pi * d.phase i (t i)) : ℂ) := by
    simp only [tuplePhase, Circle.coe_exp, ← Complex.exp_sum, ← Finset.sum_mul, Finset.mul_sum]
    push_cast
    rfl
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, ← he]
  ring

/-- A tuple of terms is realisable when unitary conjugates of its points and `h` commutators have
product one. -/
def IsRealisable (t : ∀ i, Fin (d.terms i)) : Prop :=
  ∃ (g : Fin d.s → Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin d.h → Matrix.unitaryGroup (Fin n) ℂ),
    (List.ofFn fun i => g i * UnitaryGroup.torus (expTorus (d.point i (t i))) * (g i)⁻¹).prod *
      (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1

end SeifertSumData

end Canon
