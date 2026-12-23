import Canon.RepresentationTheory.QuantumGroup.Ribbon.Carrier

open PowerSeries

namespace UniversalEnvelopingAlgebra

/-- `h ∈ k⟦h⟧` acts on `U(𝔤)⟦h⟧` as the formal variable `h`.
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem algebraMap_X (k : Type*) [Field k] (L : Type*) [LieRing L] [LieAlgebra k L] :
    algebraMap (PowerSeries k) (PowerSeries (UniversalEnvelopingAlgebra k L)) PowerSeries.X =
      PowerSeries.X :=
  PowerSeries.map_X _

/-- `k⟦h⟧` acts on `U(𝔤)⟦h⟧` coefficientwise through `k → U(𝔤)`: the `n`-th coefficient of `f • p`
is `∑_{i + j = n} f_i p_j`.
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem coeff_powerSeries_smul (k : Type*) [Field k] (L : Type*) [LieRing L] [LieAlgebra k L]
    (f : PowerSeries k) (p : PowerSeries (UniversalEnvelopingAlgebra k L)) (n : ℕ) :
    PowerSeries.coeff n (f • p) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      algebraMap k (UniversalEnvelopingAlgebra k L) (PowerSeries.coeff x.1 f) *
        PowerSeries.coeff x.2 p := by
  rw [Algebra.smul_def, PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun x _ => congrArg (· * _) (PowerSeries.coeff_map _ _ _)

variable (k : Type*) [Field k] (L : Type*) [LieRing L] [LieAlgebra k L]

/-- `h • p` shifts the coefficients of `p` up by one: `(h • p)_{n+1} = p_n`.
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem coeff_succ_X_smul (p : PowerSeries (UniversalEnvelopingAlgebra k L)) (n : ℕ) :
    coeff (n + 1) ((X : PowerSeries k) • p) = coeff n p := by
  rw [Algebra.smul_def, show algebraMap (PowerSeries k) (PowerSeries
    (UniversalEnvelopingAlgebra k L)) X = X from map_X _, coeff_succ_X_mul]

/-- A constant `c ∈ k` acts coefficientwise: `(c • p)_n = c p_n`.
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem coeff_C_smul (c : k) (p : PowerSeries (UniversalEnvelopingAlgebra k L)) (n : ℕ) :
    coeff n (C c • p) = algebraMap k (UniversalEnvelopingAlgebra k L) c * coeff n p := by
  rw [Algebra.smul_def, show algebraMap (PowerSeries k) (PowerSeries
    (UniversalEnvelopingAlgebra k L)) (C c) = C (algebraMap k _ c) from map_C _ _, coeff_C_mul]

/-- The structure map is `PowerSeries.map (algebraMap k U(𝔤))`, the formula of Mathlib's
`PowerSeries.algebraPowerSeries` (which needs a commutative target; `U(𝔤)` is not).
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem algebraMap_eq_map (f : PowerSeries k) :
    algebraMap (PowerSeries k) (PowerSeries (UniversalEnvelopingAlgebra k L)) f =
      PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k L)) f :=
  rfl

/-- Restricted along `C : k → k⟦h⟧`, the structure is Mathlib's `k`-algebra `U(𝔤)⟦h⟧`.
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem algebraMap_C (c : k) :
    algebraMap (PowerSeries k) (PowerSeries (UniversalEnvelopingAlgebra k L)) (C c) =
      algebraMap k (PowerSeries (UniversalEnvelopingAlgebra k L)) c := by
  rw [PowerSeries.algebraMap_apply]
  exact map_C _ _

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `h` does not act by `0`: `h • 1 ≠ 0` in `U(𝔤)⟦h⟧` (`U(𝔤) ≠ 0`: it maps onto `k`).
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem X_smul_one_ne_zero :
    (X : PowerSeries k) • (1 : PowerSeries (UniversalEnvelopingAlgebra k L)) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [Algebra.smul_def, mul_one, show algebraMap (PowerSeries k) (PowerSeries
    (UniversalEnvelopingAlgebra k L)) X = X from map_X _, coeff_one_X, map_zero] at h1
  have h2 := congrArg (lift k (0 : L →ₗ⁅k⁆ k)) h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

end UniversalEnvelopingAlgebra

