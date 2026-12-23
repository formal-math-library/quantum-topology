import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Bratteli diagrams of towers of multi-matrix algebras

For finite-dimensional semisimple complex algebras `A ⊆ A'` the inclusion matrix records, for a
simple summand of `A` and one of `A'`, how often the first one occurs in the second.  The Bratteli
diagram of a tower has the simple summands of all levels as vertices and these multiplicities as
numbers of edges between consecutive levels.

## Main definition

* `Subfactor.IsBratteliDiagram A V mult`: the sets `V n` and the numbers `mult x y` form the
  Bratteli diagram of the tower `A`.
-/

namespace Subfactor

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- An idempotent of the centre of `A` which is nonzero and which no central idempotent of `A`
cuts properly: the unit of a simple summand when `A` is semisimple. -/
def IsPrimitiveCentralIdempotent (A : Subalgebra ℂ B) (p : B) : Prop :=
  p ∈ A ∧ p ≠ 0 ∧ p * p = p ∧ (∀ a ∈ A, p * a = a * p) ∧
    ∀ q ∈ A, q * q = q → (∀ a ∈ A, q * a = a * q) → q * p = 0 ∨ q * p = p

/-- A nonzero idempotent `e` of `A` with `e A e = ℂ e`. -/
def IsMinimalIdempotent (A : Subalgebra ℂ B) (e : B) : Prop :=
  e ∈ A ∧ e ≠ 0 ∧ e * e = e ∧ ∀ a ∈ A, ∃ c : ℂ, e * a * e = c • e

/-- The Bratteli diagram of a tower `A 0 ⊆ A 1 ⊆ ⋯` of finite-dimensional semisimple subalgebras
of a complex algebra: there are labels `p n x` for `x` in `V n`, which run without repetition
through the units of the simple summands of `A n`, such that the simple summand of `x` in `A n`
occurs exactly `mult x y` times in that of `y` in `A (n + 1)`.  The last condition is written with
a minimal idempotent `e` under `p n x`: the algebra `f (A (n + 1)) f`, for `f = e (p (n + 1) y)`,
is a matrix algebra of size `mult x y`, so of dimension its square.

The source counts idempotents instead: `e` is a sum of minimal idempotents of `A (n + 1)`, and
`mult x y` of them lie under `p (n + 1) y`.  This gives the same diagrams
(`Subfactor.isBratteliDiagram_iff_exists_sum`).  Also, the simple module of `x` occurs `mult x y`
times in the restriction to `A n` of the simple module of `y`
(`Subfactor.IsBratteliDiagram.exists_isotypicComponent_linearEquiv`).

See more: banica-principles-operator-algebras p.334
Convention: the diagram is given by labels in one type `ι` and a multiplicity that depends on the two labels alone, so it fits towers whose diagrams are cut out of one graph; the tower is inside one algebra. -/
def IsBratteliDiagram {ι : Type*} (A : ℕ → Subalgebra ℂ B) (V : ℕ → Set ι)
    (mult : ι → ι → ℕ) : Prop :=
  (∀ n, A n ≤ A (n + 1)) ∧
  (∀ n, FiniteDimensional ℂ (A n) ∧ IsSemisimpleRing (A n)) ∧
  ∃ p : ℕ → ι → B,
    (∀ n, ∀ x ∈ V n, IsPrimitiveCentralIdempotent (A n) (p n x)) ∧
    (∀ n, Set.InjOn (p n) (V n)) ∧
    (∀ n c, IsPrimitiveCentralIdempotent (A n) c → ∃ x ∈ V n, p n x = c) ∧
    ∀ n, ∀ x ∈ V n, ∀ y ∈ V (n + 1), ∀ e, IsMinimalIdempotent (A n) e → e * p n x = e →
      Module.finrank ℂ (Submodule.span ℂ
        ((fun a => e * p (n + 1) y * a * (p (n + 1) y * e)) '' (A (n + 1) : Set B))) =
        mult x y ^ 2

end Subfactor
