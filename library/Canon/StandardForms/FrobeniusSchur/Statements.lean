/-
The Frobenius–Schur theorem of Linchenko and Montgomery over an algebraically closed field:
statement.
-/
import Canon.HandleCalculus.Cosemisimple
import Canon.Hopf.Irreducible
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Frobenius–Schur theorem for semisimple Hopf algebras

* `StandardForms.FrobeniusSchur.frobeniusSchur_theorem`: the values of the second indicator of
  an irreducible representation, what they say about invariant forms, and the trace of the
  antipode.
-/

universe u v w

open Coalgebra

namespace StandardForms.FrobeniusSchur

/-- The Frobenius–Schur theorem of Linchenko and Montgomery. Let `H` be a semisimple Hopf algebra
of finite dimension over an algebraically closed field `k`; in positive characteristic suppose
also that the characteristic is not `2` and that `H` is cosemisimple, which in finite dimension
says that the dual algebra `H*` is semisimple. An irreducible
representation is finite-dimensional, its second indicator is `0`, `1` or `-1`, it is non-zero
exactly for a self-dual representation, and it is `1`, respectively `-1`, exactly when a
non-degenerate symmetric, respectively skew-symmetric, invariant bilinear form exists. There are
finitely many irreducible characters, and the trace of the antipode is the sum over them of
`ν₂ χ * χ 1`.

Catalogue: qt-thm-w-std-frobeniusschur-indicator-equal-to-1-detects-symp -/
theorem frobeniusSchur_theorem {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → p ≠ 2 ∧ HandleCalculus.IsCosemisimple k H) :
    (∀ (V : Type w) [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V),
      Hopf.IsIrreducibleRep ρ →
        FiniteDimensional k V ∧
          (Hopf.frobeniusSchurIndicator 2 ρ = 0 ∨ Hopf.frobeniusSchurIndicator 2 ρ = 1 ∨
            Hopf.frobeniusSchurIndicator 2 ρ = -1) ∧
          (Hopf.frobeniusSchurIndicator 2 ρ ≠ 0 ↔
            ∃ e : V ≃ₗ[k] Module.Dual k V, Hopf.IsRepHom ρ (Hopf.dualRep ρ) e.toLinearMap) ∧
          (Hopf.frobeniusSchurIndicator 2 ρ = 1 ↔
            ∃ b : LinearMap.BilinForm k V,
              b.Nondegenerate ∧ Hopf.IsInvariantForm ρ b ∧ ∀ x y, b y x = b x y) ∧
          (Hopf.frobeniusSchurIndicator 2 ρ = -1 ↔
            ∃ b : LinearMap.BilinForm k V,
              b.Nondegenerate ∧ Hopf.IsInvariantForm ρ b ∧ ∀ x y, b y x = -b x y)) ∧
    ∃ (m : ℕ) (d : Fin m → ℕ) (ρ : ∀ i, H →ₐ[k] Module.End k (Fin (d i) → k)),
      (∀ i, Hopf.IsIrreducibleRep (ρ i)) ∧
      (Function.Injective fun i (h : H) => LinearMap.trace k (Fin (d i) → k) (ρ i h)) ∧
      (∀ (e : ℕ) (σ : H →ₐ[k] Module.End k (Fin e → k)),
        Hopf.IsIrreducibleRep σ → ∃ i, ∀ h : H,
          LinearMap.trace k (Fin e → k) (σ h) = LinearMap.trace k (Fin (d i) → k) (ρ i h)) ∧
      LinearMap.trace k H (HopfAlgebra.antipode k) =
        ∑ i, Hopf.frobeniusSchurIndicator 2 (ρ i) *
          LinearMap.trace k (Fin (d i) → k) (ρ i 1) := sorry

end StandardForms.FrobeniusSchur
