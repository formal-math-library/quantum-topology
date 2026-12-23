import Canon.RingTheory.Filtration.AssociatedGraded
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs

universe u v

section Filtration

variable (k : Type u) {R : Type v} [Field k] [Ring R] [Algebra k R]

/-- The filtration `F : ℕ → Submodule k R` of the `k`-algebra `R` exhibits polynomial growth in
the sense of Gelfand–Kirillov. That is, `F` is increasing, exhaustive and multiplicative
(`Fᵢ Fⱼ ⊆ Fᵢ₊ⱼ`), `k ⊂ F₀` (`1 ∈ F₀`), every `Fᵢ` is a finite-dimensional `k`-vector space, and
there is a polynomial `P` with `dim_k Fₙ ≤ P(n)` for all `n ≥ 0`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, §11, prose (p. 40).
Catalogue: qt-def-algebra-of-polynomial-growth-gelfand-kirillov-sense. -/
structure IsPolynomialGrowthFiltration (F : ℕ → Submodule k R) : Prop where
  /-- `F` is increasing, exhaustive and multiplicative. -/
  isAlgebraFiltration : IsAlgebraFiltration F
  /-- `k ⊂ F₀`: the unit of `R` lies in the zeroth piece. -/
  one_mem : (1 : R) ∈ F 0
  /-- Every piece `Fᵢ` is a finite-dimensional `k`-vector space. -/
  finite : ∀ i, Module.Finite k (F i)
  /-- `dim_k Fₙ ≤ P(n)` for all `n ≥ 0`, for some polynomial `P`. -/
  growth : ∃ P : Polynomial ℕ, ∀ n, Module.finrank k (F n) ≤ P.eval n

end Filtration

namespace Algebra

variable (k : Type u) (R : Type v) [Field k] [Ring R] [Algebra k R]

/-- The `k`-algebra `R` has polynomial growth (in the sense of Gelfand–Kirillov) if it admits an
increasing, exhaustive, multiplicative filtration `k ⊂ R₀ ⊂ R₁ ⊂ ⋯` by finite-dimensional
`k`-subspaces with `dim_k Rₙ ≤ P(n)` for all `n ≥ 0` and some polynomial `P`.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, §11, prose (p. 40).
Catalogue: qt-def-algebra-of-polynomial-growth-gelfand-kirillov-sense. -/
def HasPolynomialGrowth : Prop :=
  ∃ F : ℕ → Submodule k R, IsPolynomialGrowthFiltration k F

/-- Unfolding: `R` has polynomial growth iff it admits a filtration exhibiting polynomial growth.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, §11, prose (p. 40).
Catalogue: qt-def-algebra-of-polynomial-growth-gelfand-kirillov-sense. -/
@[simp]
theorem hasPolynomialGrowth_iff :
    HasPolynomialGrowth k R ↔ ∃ F : ℕ → Submodule k R, IsPolynomialGrowthFiltration k F :=
  Iff.rfl

end Algebra
