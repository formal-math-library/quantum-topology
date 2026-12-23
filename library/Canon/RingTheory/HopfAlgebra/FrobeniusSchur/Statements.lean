/-
The Frobenius–Schur theorem and Cauchy's theorem for semisimple Hopf algebras: statements.
-/
import Canon.Hopf.Irreducible
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Frobenius–Schur and Cauchy theorems for semisimple Hopf algebras

Linchenko and Montgomery's theorem on the second Frobenius–Schur indicator of a simple module,
and the theorem of Kashina, Sommerhäuser and Zhu that the dimension and the exponent of a
semisimple Hopf algebra have the same prime divisors, both over `ℂ`.
-/

open Coalgebra

namespace Hopf

/-- A simple module over a finite-dimensional semisimple complex Hopf algebra is
finite-dimensional, and its second Frobenius–Schur indicator vanishes exactly when it is not
isomorphic to its dual.

Catalogue: qt-thm-w-vanishing-of-the-second-frobeniusschur-indicator
First proved or stated (we believe): Linchenko, Montgomery (2000), A Frobenius–Schur theorem for Hopf algebras; Fuchs, Ganchev, Szlachányi, Vecsernyés (1999), S4-symmetry of 6j-symbols and Frobenius–Schur indicators in rigid monoidal C*-categories (earlier, for C*-Hopf algebras). -/
theorem frobeniusSchurIndicator_two_eq_zero_iff
    {H V : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V) (hρ : IsIrreducibleRep ρ) :
    FiniteDimensional ℂ V ∧
      (frobeniusSchurIndicator 2 ρ = 0 ↔
        ¬ ∃ e : V ≃ₗ[ℂ] Module.Dual ℂ V, IsRepHom ρ (dualRep ρ) e.toLinearMap) := sorry

/-- A simple module over a finite-dimensional semisimple complex Hopf algebra is
finite-dimensional, and its second Frobenius–Schur indicator is `1` exactly when it carries a
non-degenerate symmetric invariant bilinear form.

Catalogue: qt-thm-w-frobeniusschur-indicator-one-detects-symmetric-i
First proved or stated (we believe): Linchenko, Montgomery (2000), A Frobenius–Schur theorem for Hopf algebras; Fuchs, Ganchev, Szlachányi, Vecsernyés (1999), S4-symmetry of 6j-symbols and Frobenius–Schur indicators in rigid monoidal C*-categories (similar form, for C*-Hopf algebras). -/
theorem frobeniusSchurIndicator_two_eq_one_iff
    {H V : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V) (hρ : IsIrreducibleRep ρ) :
    FiniteDimensional ℂ V ∧
      (frobeniusSchurIndicator 2 ρ = 1 ↔
        ∃ β : LinearMap.BilinForm ℂ V,
          β.Nondegenerate ∧ (∀ v w, β v w = β w v) ∧ IsInvariantForm ρ β) := sorry

/-- The second Frobenius–Schur indicator of a simple module over a finite-dimensional semisimple
complex Hopf algebra is `0`, `1` or `-1`, and it is `-1` exactly when the module carries a
non-zero, non-degenerate, skew-symmetric invariant bilinear form.

Catalogue: qt-thm-w-frobeniusschur-indicator-equal-to-1-detects-symp
First proved or stated (we believe): Linchenko, Montgomery (2000), A Frobenius–Schur theorem for Hopf algebras; Fuchs, Ganchev, Szlachányi, Vecsernyés (1999), S4-symmetry of 6j-symbols and Frobenius–Schur indicators in rigid monoidal C*-categories (indicator values earlier, C*-Hopf algebras). -/
theorem frobeniusSchurIndicator_two_mem_and_eq_neg_one_iff
    {H V : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V)
    (hρ : IsIrreducibleRep ρ) :
    (frobeniusSchurIndicator 2 ρ = 0 ∨ frobeniusSchurIndicator 2 ρ = 1 ∨
        frobeniusSchurIndicator 2 ρ = -1) ∧
      (frobeniusSchurIndicator 2 ρ = -1 ↔
        ∃ b : LinearMap.BilinForm ℂ V,
          b ≠ 0 ∧ IsInvariantForm ρ b ∧ b.Nondegenerate ∧ ∀ v w, b w v = -b v w) := sorry

/-- **Cauchy's theorem for semisimple Hopf algebras.** A finite-dimensional semisimple complex
Hopf algebra has a positive integer `n` whose Sweedler power map is `h ↦ ε h • 1`, and a prime
divides its dimension exactly when it divides its exponent, the least such `n`.

Catalogue: qt-thm-w-cauchy-theorem-for-semisimple-hopf-algebras
First proved or stated (we believe): Etingof–Gelaki (1999), On the exponent of finite-dimensional Hopf algebras (primes of the exponent divide the dimension); Kashina–Sommerhäuser–Zhu (2006), On higher Frobenius–Schur indicators (converse). -/
theorem prime_dvd_finrank_iff_dvd_exponent
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      ∀ p : ℕ, p.Prime → (p ∣ Module.finrank ℂ H ↔ p ∣ exponent ℂ H) := sorry

end Hopf
