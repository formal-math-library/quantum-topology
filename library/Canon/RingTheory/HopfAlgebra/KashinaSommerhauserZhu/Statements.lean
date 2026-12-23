/-
Frobenius–Schur indicators and exponents of semisimple Hopf algebras over an algebraically
closed field of characteristic zero: statements.
-/
import Canon.Hopf.Irreducible
import Canon.Hopf.TensorPowerRep
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Higher indicators and exponents

`K` is an algebraically closed field of characteristic zero and `H` a Hopf algebra over `K`
that is semisimple as a ring; its dimension is not assumed finite, and `Module.finrank K H` is
`0` when it is infinite. An infinite exponent is recorded as `0`.

* `Hopf.frobeniusSchur_trichotomy`: the theorem of Frobenius and Schur.
* `Hopf.frobeniusSchurIndicator_eq_trace_cyclicShift`: the first formula for the indicators.
* `Hopf.exponent_dvd_finrank_pow_three`: the exponent is finite and divides the cube of the
  dimension.
* `Hopf.prime_dvd_exponent_of_dvd_finrank`, `Hopf.prime_dvd_finrank_and_exponent`: Cauchy's
  theorem, and the equality of the prime divisors.
-/

open Coalgebra

namespace Hopf

variable {K H V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
  [IsSemisimpleRing H] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Exactly one of three things happens to a finite-dimensional simple module over a semisimple
Hopf algebra: it is not isomorphic to its dual, it has a non-degenerate symmetric invariant
form, or it has a non-degenerate skew-symmetric invariant form; and the second indicator is
then `0`, `1` or `-1` respectively.

Catalogue: qt-thm-w-ref-add-frobeniusschurtheorem -/
theorem frobeniusSchur_trichotomy (ρ : H →ₐ[K] Module.End K V) (hρ : IsIrreducibleRep ρ) :
    let a := ¬ ∃ e : V ≃ₗ[K] Module.Dual K V, IsRepHom ρ (dualRep ρ) e.toLinearMap
    let b := ∃ B : V →ₗ[K] V →ₗ[K] K,
      Function.Bijective B ∧ IsInvariantForm ρ B ∧ ∀ x y, B y x = B x y
    let c := ∃ B : V →ₗ[K] V →ₗ[K] K,
      Function.Bijective B ∧ IsInvariantForm ρ B ∧ ∀ x y, B y x = -B x y
    ((a ∨ b ∨ c) ∧ ¬ (a ∧ b) ∧ ¬ (a ∧ c) ∧ ¬ (b ∧ c)) ∧
      (a → frobeniusSchurIndicator 2 ρ = 0) ∧ (b → frobeniusSchurIndicator 2 ρ = 1) ∧
        (c → frobeniusSchurIndicator 2 ρ = -1) := sorry

/-- The first formula: `H` acts on `V^{⊗m}` linearly through the iterated coproduct, the cyclic
shift `v₁ ⊗ v₂ ⊗ ⋯ ⊗ vₘ ↦ v₂ ⊗ ⋯ ⊗ vₘ ⊗ v₁` preserves the invariants, those `x` with
`h • x = ε h • x` for every `h`, and the `m`-th indicator is its trace on them.

Catalogue: qt-thm-w-ref-add-firstformula -/
theorem frobeniusSchurIndicator_eq_trace_cyclicShift
    (ρ : H →ₐ[K] Module.End K V) (m : ℕ) (hm : 1 ≤ m) :
    let α := (PiTensorProduct.reindex K (fun _ : Fin m => V) (finRotate m).symm).toLinearMap
    let W := ⨅ h : H, Module.End.eigenspace (tensorPowerRep ρ m h) (counit (R := K) h)
    (∀ (c : K) (h : H) x, tensorPowerRep ρ m (c • h) x = c • tensorPowerRep ρ m h x) ∧
      ∃ hα : ∀ x ∈ W, α x ∈ W,
        frobeniusSchurIndicator m ρ = LinearMap.trace K W (α.restrict hα) := sorry

/-- The exponent of a semisimple Hopf algebra is finite and divides the cube of the dimension.

Catalogue: qt-thm-w-ref-add-exponentdividesdimcubed -/
theorem exponent_dvd_finrank_pow_three :
    exponent K H ≠ 0 ∧ exponent K H ∣ Module.finrank K H ^ 3 := sorry

/-- Cauchy's theorem: when a prime divides the dimension, the exponent is finite and the prime
divides it.

Catalogue: qt-thm-w-ref-add-cauchy -/
theorem prime_dvd_exponent_of_dvd_finrank (p : ℕ) (hp : p.Prime)
    (h : p ∣ Module.finrank K H) : exponent K H ≠ 0 ∧ p ∣ exponent K H := sorry

/-- A prime that divides the dimension divides the exponent, and one that divides the exponent
divides the dimension. As an infinite exponent is `0`, every prime divides it.

Catalogue: qt-thm-w-ref-add-primedividesdimiffexponent -/
theorem prime_dvd_finrank_and_exponent (p : ℕ) (hp : p.Prime) :
    (p ∣ Module.finrank K H → p ∣ exponent K H) ∧
      (p ∣ exponent K H → p ∣ Module.finrank K H) := sorry

end Hopf
