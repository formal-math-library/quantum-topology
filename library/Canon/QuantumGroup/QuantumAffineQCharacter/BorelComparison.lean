/-
The ℓ-weight of a monomial in the variables of q-characters.
-/
import Canon.QuantumGroup.QuantumAffine
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.LaurentSeries

/-!
# Monomials evaluated on `φ(z)`

The q-character of a finite-dimensional module is a Laurent polynomial in variables `Y_{i,a}`, and
that of a module over the Borel algebra a formal sum of ℓ-weights.  A Laurent monomial `m` becomes
the ℓ-weight `m(φ(z))`.

## Main definitions

* `ComparisonTheorems.QCharacter.evalPhi C q m`: the ℓ-weight `m(φ(z))`.
-/

namespace ComparisonTheorems.QCharacter

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The rational function `∏_a (q_i (1 - a q_i⁻¹ z) / (1 - a q_i z)) ^ u_{i,a}` in `z`. -/
noncomputable def monomialFunction (u : I × ℂˣ →₀ ℤ) (i : I) : RatFunc ℂ :=
  ∏ᶠ a : ℂˣ, (RatFunc.C (qPow C q i : ℂ) *
    (1 - RatFunc.C ((a : ℂ) * (qPow C q i : ℂ)⁻¹) * RatFunc.X) /
      (1 - RatFunc.C ((a : ℂ) * qPow C q i) * RatFunc.X)) ^ u (i, a)

/-- The ℓ-weight `m(φ(z))` of a Laurent monomial `m = ∏ Y_{i,a}^{u_{i,a}}`: its component at `i` is
the expansion at `z = 0` of `∏_a (q_i (1 - a q_i⁻¹ z) / (1 - a q_i z)) ^ u_{i,a}`.

See more: frenkel-hernandez-baxter-s-relations p.11
Convention: a monomial is given by the finitely supported family `u` of its exponents. -/
noncomputable def evalPhi (u : I × ℂˣ →₀ ℤ) (i : I) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (monomialFunction C q u i : LaurentSeries ℂ).coeff n

end ComparisonTheorems.QCharacter
