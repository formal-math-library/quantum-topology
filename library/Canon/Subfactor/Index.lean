import Canon.Subfactor.Factor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Jones index of a subfactor

For von Neumann algebras `N ≤ M` on a Hilbert space, `M` is a left `N`-module by multiplication.
Following Jones, the index `[M : N]` is finite exactly when this module is finitely generated and
projective, and it is then the trace of an idempotent matrix over `N` presenting the module.
We phrase this with finite dual bases (`IsDualBasis`): the idempotent attached to a dual basis
`(b, f)` is the matrix `(f j (b i))`, whose trace is `∑ i, τ (f i (b i))`.
-/

open scoped ENNReal

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite *dual basis* of `M` as a left module over `N`: elements `b i` of `M` and maps `f i`
that send `M` into `N`, are additive on `M` and left `N`-linear on `M`, such that
`x = ∑ i, f i x * b i` for every `x` in `M`. By the dual basis lemma such a family exists exactly
when `M` is a finitely generated projective left `N`-module. -/
def IsDualBasis (N M : VonNeumannAlgebra H) {n : ℕ} (b : Fin n → H →L[ℂ] H)
    (f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H) : Prop :=
  (∀ i, b i ∈ M) ∧ (∀ i, ∀ x ∈ M, f i x ∈ N) ∧
    (∀ i, ∀ x ∈ M, ∀ y ∈ M, f i (x + y) = f i x + f i y) ∧
    (∀ i, ∀ a ∈ N, ∀ x ∈ M, f i (a * x) = a * f i x) ∧ ∀ x ∈ M, ∑ i, f i x * b i = x

/-- The *Jones index* `[M : N]` of von Neumann algebras `N ≤ M`, with values in `[0, ∞]`: the
trace `∑ i, τ (f i (b i))` of the idempotent matrix `(f j (b i))` over `N` attached to a finite
dual basis `(b, f)` of the left `N`-module `M`, for a trace `τ` of `N`; it is `∞` when `M` is not
a finitely generated projective left `N`-module.

Convention: the value is an infimum over all finite dual bases and all traces of `N`, so no choice is made: for a factor `N` of type II₁ they all give the same number; it is `∞` without a dual basis or a trace; the real part of the trace sum, cut off at `0`, is taken; `N ≤ M` is not imposed but intended.

See more: jones-morrison-snyder-index-5 p.2 -/
noncomputable def jonesIndex (N M : VonNeumannAlgebra H) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (b : Fin n → H →L[ℂ] H) (f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H)
    (τ : (H →L[ℂ] H) → ℂ) (_ : IsDualBasis N M b f) (_ : N.IsTrace τ),
    ENNReal.ofReal (∑ i, τ (f i (b i))).re

end VonNeumannAlgebra
