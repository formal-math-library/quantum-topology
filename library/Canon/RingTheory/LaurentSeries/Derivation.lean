/-
The derivative of Laurent series as a derivation.
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The derivation `d/dt` of Laurent series

For a commutative `k`-algebra `R`, the derivative of Laurent series with coefficients in `R`
satisfies the Leibniz rule, so it is a `k`-derivation of `R⸨X⸩`.  It extends the derivative of
power series.

## Main definitions

* `LaurentSeries.derivationT k R`: `d/dt` as a `k`-derivation of `R⸨X⸩`.
* `LaurentSeries.mapCoeffAlgHom f`: an algebra map applied to the coefficients.
* `PowerSeries.derivationT k R`: `d/dt` as a `k`-derivation of `R⟦X⟧`.
-/

open scoped LaurentSeries PowerSeries

noncomputable section

variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R]

namespace LaurentSeries

variable {R}

theorem coeff_single_one_mul_derivative (f : R⸨X⸩) (n : ℤ) :
    (HahnSeries.single 1 1 * derivative R f).coeff n = n * f.coeff n := by
  conv_lhs => rw [show n = (n - 1) + 1 by ring]
  rw [HahnSeries.coeff_single_mul_add, one_mul, derivative_apply, hasseDeriv_coeff, Nat.cast_one,
    sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul]

theorem derivative_mul (a b : R⸨X⸩) :
    derivative R (a * b) = a * derivative R b + b * derivative R a := by
  have hu : IsUnit (HahnSeries.single (1 : ℤ) (1 : R)) :=
    IsUnit.of_mul_eq_one (HahnSeries.single (-1 : ℤ) 1)
      (by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl)
  have hs : ∀ f : R⸨X⸩, (HahnSeries.single 1 1 * derivative R f).support ⊆ f.support := by
    intro f n hn
    rw [HahnSeries.mem_support, coeff_single_one_mul_derivative] at hn
    exact right_ne_zero_of_mul hn
  apply hu.mul_left_cancel
  rw [mul_add, mul_left_comm _ a, mul_left_comm _ b]
  ext n
  rw [coeff_single_one_mul_derivative, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_right' b.isPWO_support (hs b), mul_comm b,
    HahnSeries.coeff_mul_left' a.isPWO_support (hs a), HahnSeries.coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [coeff_single_one_mul_derivative, coeff_single_one_mul_derivative,
    ← (Finset.mem_antidiagonal.mp hij).2.2]
  push_cast
  ring

theorem derivative_algebraMap (c : k) : derivative R (algebraMap k R⸨X⸩ c) = 0 := by
  ext n
  rw [derivative_apply, hasseDeriv_coeff, HahnSeries.coeff_zero]
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  rcases eq_or_ne (n + ((1 : ℕ) : ℤ)) 0 with h | h
  · rw [Ring.choose_one_right, h, zero_smul]
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h, smul_zero]

variable (R)

/-- The differential in the coordinate `t` of Laurent series over `R`: differentiation term by
term, which sends `∑ aₙ t ^ n` to `∑ n aₙ t ^ (n - 1)`. It is linear over `R`, hence over any ring `k`
of which `R` is an algebra.

See more: frenkel-gaitsgory-local-geometric-langlands p.16
See more: frenkel-gaitsgory-local-geometric-langlands p.15
Convention: a one-form `f dt` is identified with its coefficient `f`, so `d` is the derivation `d/dt`; `R` is any commutative algebra over a ring `k`, and `k = R` gives the `R`-linear differential. -/
def derivationT :
    @Derivation k R⸨X⸩ R⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  letI : Module k R⸨X⸩ := Algebra.toModule
  Derivation.mk'
    { toFun := fun f => derivative R f
      map_add' := fun f g => map_add _ f g
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, derivative_mul,
          derivative_algebraMap, mul_zero, add_zero] }
    fun a b => derivative_mul a b

@[simp]
theorem derivationT_apply (f : R⸨X⸩) : derivationT k R f = derivative R f :=
  rfl

variable {k R}

/-- The map of Laurent series given by applying an algebra map to the coefficients. -/
def mapCoeffAlgHom {R' : Type*} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R') :
    R⸨X⸩ →ₐ[k] R'⸨X⸩ where
  toFun x := x.map f
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (f.toRingHom : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp
  commutes' c := by
    ext n
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.map_coeff,
      HahnSeries.coeff_single]
    split_ifs <;> simp

@[simp]
theorem coeff_mapCoeffAlgHom {R' : Type*} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (x : R⸨X⸩) (n : ℤ) : (mapCoeffAlgHom f x).coeff n = f (x.coeff n) :=
  rfl

end LaurentSeries

namespace PowerSeries

/-- `d/dt` as a `k`-derivation of the power series over a `k`-algebra `R`. -/
def derivationT : Derivation k R⟦X⟧ R⟦X⟧ :=
  (derivative R).restrictScalars k

end PowerSeries
