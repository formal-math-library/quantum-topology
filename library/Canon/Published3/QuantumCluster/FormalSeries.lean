/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-!
# Formal power series in quasi-commuting variables

The completion of the positive part of a quantum torus: formal power series in monomials `X a`, one
for every vector `a` with non-negative integer coordinates, which are multiplied by the rule
`X a * X b = q ^ ω a b • X (a + b)` of the quantum torus of the form `ω`.

## Main definitions

* `Published3.QuantumPowerSeries R q ω`: these series, with their ring structure
  `Published3.QuantumPowerSeries.instRing`.
* `Published3.QuantumPowerSeries.coeff n`: the coefficient of the monomial `X n`.
* `Published3.QuantumPowerSeries.X a`: the monomials.
-/

namespace Published3

variable (R : Type*) [CommRing R] {σ : Type*}

/-- Formal sums `∑ n, f n • X n` with coefficients in `R` over the vectors `n` with coordinates in
`ℕ`, almost all of them `0`, given by the family `f` of their coefficients. The parameters `q` and
`ω` determine how these series are multiplied. -/
def QuantumPowerSeries (_q : Rˣ) (_ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ) : Type _ :=
  (σ →₀ ℕ) → R

namespace QuantumPowerSeries

variable {R} {q : Rˣ} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ}

/-- Series are added coefficient by coefficient. -/
instance instAddCommGroup : AddCommGroup (QuantumPowerSeries R q ω) :=
  inferInstanceAs (AddCommGroup ((σ →₀ ℕ) → R))

/-- Series are multiplied by scalars coefficient by coefficient. -/
instance instModule : Module R (QuantumPowerSeries R q ω) :=
  inferInstanceAs (Module R ((σ →₀ ℕ) → R))

/-- The coefficient of the monomial `X n` in a series. -/
def coeff (n : σ →₀ ℕ) : QuantumPowerSeries R q ω →ₗ[R] R :=
  LinearMap.proj n

/-- Series with the same coefficients are equal. -/
@[ext]
theorem ext {f g : QuantumPowerSeries R q ω} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  funext h

/-- The monomial `X a`. -/
noncomputable def X (a : σ →₀ ℕ) : QuantumPowerSeries R q ω :=
  letI := Classical.decEq σ
  fun n => if n = a then 1 else 0

/-- The factor `q ^ ω a b` in the rule `X a * X b = q ^ ω a b • X (a + b)`. -/
noncomputable def factor (q : Rˣ) (ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ) (a b : σ →₀ ℕ) : Rˣ :=
  q ^ ω a b

/-- The product of two series, by the rule `X a * X b = q ^ ω a b • X (a + b)`. -/
noncomputable def mul (f g : QuantumPowerSeries R q ω) : QuantumPowerSeries R q ω :=
  letI := Classical.decEq σ
  fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    (factor q ω p.1 p.2 : R) * (coeff p.1 f * coeff p.2 g)

/-- The coefficients of a monomial. -/
theorem coeff_X [hσ : DecidableEq σ] (a n : σ →₀ ℕ) :
    coeff n (X a : QuantumPowerSeries R q ω) = if n = a then 1 else 0 := by
  obtain rfl : hσ = Classical.decEq σ := Subsingleton.elim _ _
  rfl

private theorem coeff_mul' [DecidableEq σ] (n : σ →₀ ℕ) (f g : QuantumPowerSeries R q ω) :
    coeff n (mul f g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (factor q ω p.1 p.2 : R) * (coeff p.1 f * coeff p.2 g) := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  rw [Subsingleton.elim (Classical.decEq σ) ‹DecidableEq σ›]

private theorem mul_assoc' (f g h : QuantumPowerSeries R q ω) :
    mul (mul f g) h = mul f (mul g h) := by
  ext n
  classical
  simp only [coeff_mul', Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) ?_ ?_ ?_ ?_ ?_
  · aesop (add simp [add_assoc])
  · aesop (add simp [add_assoc])
  · aesop (add simp [add_assoc])
  · aesop (add simp [add_assoc])
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hx
    obtain ⟨-, rfl⟩ : i + j = n ∧ k + l = i := by simpa using hx
    simp only [factor, map_add, AddMonoidHom.add_apply, zpow_add, Units.val_mul]
    ring

private theorem one_mul' (f : QuantumPowerSeries R q ω) : mul (X 0) f = f := by
  ext n
  classical
  rw [coeff_mul', Finset.sum_eq_single (0, n)]
  · simp [factor, coeff_X]
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [coeff_X, ha]
  · simp

private theorem mul_one' (f : QuantumPowerSeries R q ω) : mul f (X 0) = f := by
  ext n
  classical
  rw [coeff_mul', Finset.sum_eq_single (n, 0)]
  · simp [factor, coeff_X]
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [coeff_X, hb]
  · simp

/-- The **ring of formal power series in quasi-commuting variables**: for a commutative ring `R`
with a unit `q`, a set `σ` of indices and a biadditive form `ω` with integer values on the vectors
with coordinates in `ℕ`, almost all of them `0`, its elements are the formal sums `∑ n, f n • X n`
over all these vectors, with arbitrary coefficients in `R`, and they are multiplied by the rule
`X a * X b = q ^ ω a b • X (a + b)`. So the coefficient of `X n` in `f * g` is the finite sum of the
`q ^ ω a b * f a * g b` over the pairs `(a, b)` with `a + b = n`, and `X 0` is the unit.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.9
Convention: the exponent of `q` is `ω a b`, with no factor `1 / 2`; the source takes the Laurent series in `q` over `ℚ` for `R` and a skew-symmetric form, which the definition does not need. -/
noncomputable instance instRing : Ring (QuantumPowerSeries R q ω) where
  __ := instAddCommGroup
  mul := mul
  one := X 0
  left_distrib f g h := by
    change mul f (g + h) = mul f g + mul f h
    ext n
    classical
    simp only [coeff_mul', map_add, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    change mul (f + g) h = mul f h + mul g h
    ext n
    classical
    simp only [coeff_mul', map_add, add_mul, mul_add, Finset.sum_add_distrib]
  zero_mul f := by
    change mul 0 f = 0
    ext n
    classical
    simp [coeff_mul']
  mul_zero f := by
    change mul f 0 = 0
    ext n
    classical
    simp [coeff_mul']
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'

/-- The coefficients of a product. -/
theorem coeff_mul [DecidableEq σ] (n : σ →₀ ℕ) (f g : QuantumPowerSeries R q ω) :
    coeff n (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (factor q ω p.1 p.2 : R) * (coeff p.1 f * coeff p.2 g) :=
  coeff_mul' n f g

/-- The series form an algebra over the ring of coefficients, which acts on each coefficient. -/
noncomputable instance instAlgebra : Algebra R (QuantumPowerSeries R q ω) :=
  Algebra.ofModule
    (fun r f g => by
      ext n
      classical
      simp only [coeff_mul, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring)
    (fun r f g => by
      ext n
      classical
      simp only [coeff_mul, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring)

end QuantumPowerSeries

end Published3
