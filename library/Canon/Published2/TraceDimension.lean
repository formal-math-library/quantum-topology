import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Real

/-!
# The dimension of a module over an algebra with a trace

A finitely generated projective module over an algebra is given by an idempotent matrix.  When the
algebra has a trace, such as a factor of type II₁, the trace of this matrix is the dimension of the
module.  The index of a subfactor `N ⊆ M` is the dimension of `M` over `N`.

## Main definition

* `Published2.traceDimension τ V`: the dimension of the module `V` for the trace `τ`.
-/

open scoped ENNReal

namespace Published2

/-- The **dimension** `dim_A V` of a left module `V` over a complex algebra `A` with a trace `τ`: if
`V` is finitely generated and projective, the trace `∑ i, τ (e i i)` of an idempotent matrix `e`
over `A` that presents `V`, and `∞` otherwise.

An idempotent matrix that presents `V` is the same thing as a finite dual basis: elements `x i` of
`V` and linear maps `f i` from `V` to `A` with `∑ i, f i v • x i = v` for every `v`; the matrix has
the entries `f j (x i)`.

See more: jones-morrison-snyder-index-5 p.2
Convention: written as an infimum over all dual bases, which for a trace all give the same number; of the number the real part is taken, cut off at zero; for a finite von Neumann algebra it is real and nonnegative. -/
noncomputable def traceDimension {A : Type*} [Ring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ) (V : Type*)
    [AddCommGroup V] [Module A V] : ℝ≥0∞ :=
  ⨅ (n : ℕ) (x : Fin n → V) (f : Fin n → V →ₗ[A] A) (_ : ∀ v, ∑ i, f i v • x i = v),
    ENNReal.ofReal (∑ i, τ (f i (x i))).re

end Published2
