import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Canon.RingTheory.Frobenius.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The Larson–Sweedler theorems

Integrals, the Frobenius property, the antipode and semisimplicity of a finite-dimensional Hopf
algebra over a field. Here `HopfAlgebra k H` is Mathlib's: a bialgebra with an antipode, whose
bijectivity is not assumed.
-/

universe u v

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

namespace HopfAlgebra

/-- The left integrals of a finite-dimensional Hopf algebra over a field form a line: there is a
non-zero one, and every other is a scalar multiple of it. So do the right integrals.

Catalogue: qt-thm-w-uniqueness-of-left-integrals-in-a-finite-dimensi

First proved or stated (we believe): Larson, Sweedler (1969), An associative orthogonal bilinear form for Hopf algebras.
See more: egno-tensor-categories p.144 -/
theorem finrank_leftIntegrals_eq_one :
    (Module.finrank k (Bialgebra.counitAlgHom k H).leftIntegrals = 1 ∧
      ∃ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, ∃ c : k, Λ' = c • Λ) ∧
    (Module.finrank k (Bialgebra.counitAlgHom k H).rightIntegrals = 1 ∧
      ∃ Λ ∈ (Bialgebra.counitAlgHom k H).rightIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).rightIntegrals, ∃ c : k, Λ' = c • Λ) :=
  sorry

/-- A finite-dimensional Hopf algebra `H` over a field is a Frobenius algebra: there is a
bijection from `H` onto its linear dual that is linear for left multiplication on `H` and the
action `(a • f) x = f (x * a)` on the dual, and some linear form on `H` is a Frobenius trace.

Catalogue: qt-thm-w-finite-dimensional-hopf-algebras-are-frobenius

First proved or stated (we believe): Larson, Sweedler (1969), An associative orthogonal bilinear form for Hopf algebras.
See more: egno-tensor-categories p.144 -/
theorem exists_linearEquiv_dual_and_isFrobeniusTrace :
    (∃ e : H ≃ₗ[k] Module.Dual k H, ∀ a x y : H, e (a * x) y = e x (y * a)) ∧
      ∃ θ : H →ₗ[k] k, θ.IsFrobeniusTrace :=
  sorry

/-- The antipode of a finite-dimensional bialgebra over a field that has one is bijective.

Catalogue: qt-thm-w-invertibility-of-the-antipode-in-finite-dimensio

First proved or stated (we believe): Larson–Sweedler (1969), An associative orthogonal bilinear form for Hopf algebras.
See more: egno-tensor-categories p.113 -/
theorem antipode_bijective_of_finiteDimensional :
    Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
  sorry

/-- Maschke's theorem for Hopf algebras: a finite-dimensional Hopf algebra over a field is
semisimple exactly when its counit is non-zero on some left integral, equivalently on every
non-zero left integral, these being proportional to one another; equivalently, when the square of
a non-zero left integral is not zero; equivalently, when it can be normalised to an idempotent.

Catalogue: qt-thm-w-maschke-theorem-for-finite-dimensional-hopf-alge

First proved or stated (we believe): Larson–Sweedler (1969), An associative orthogonal bilinear form for Hopf algebras.
See more: egno-tensor-categories p.145 -/
theorem isSemisimpleRing_iff_counit_leftIntegral_ne_zero :
    (IsSemisimpleRing H ↔
        ∃ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, Coalgebra.counit (R := k) Λ ≠ 0) ∧
      (IsSemisimpleRing H ↔
        ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
          Λ ≠ 0 → Coalgebra.counit (R := k) Λ ≠ 0) ∧
      (IsSemisimpleRing H ↔
        ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, Λ ≠ 0 → Λ * Λ ≠ 0) ∧
      (IsSemisimpleRing H ↔
        ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
          Λ ≠ 0 → ∃ c : k, c ≠ 0 ∧ IsIdempotentElem (c • Λ)) ∧
      ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
        ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
          Λ ≠ 0 → ∃ c : k, Λ' = c • Λ :=
  sorry

end HopfAlgebra
