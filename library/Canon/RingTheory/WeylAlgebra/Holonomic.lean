import Canon.RingTheory.WeylAlgebra.Basic
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.FiniteLength

noncomputable section

open CategoryTheory

universe u v w

namespace ModuleCat

variable (A : Type u) [Ring A]

/-- The modules of finite length, as a property of objects of `ModuleCat A`: `M` has a
composition series (equivalently, `M` is noetherian and artinian). A module of finite length is
finitely generated, so this is also a property of objects of `FGModuleCat A`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 32.
Catalogue: rt-not-category-m-fl-finite-length-d-modules. -/
def isFiniteLength : ObjectProperty (ModuleCat.{v} A) :=
  fun M => IsFiniteLength A M

end ModuleCat

/-- The category `M_fl(A)` of `A`-modules of finite length, the full subcategory of `ModuleCat A`
(and of `M_fg(A) = FGModuleCat A`) on `ModuleCat.isFiniteLength`; for `A = D(n)` it is
`M_fl(D(n))`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 32.
Catalogue: rt-not-category-m-fl-finite-length-d-modules. -/
abbrev FiniteLengthModuleCat (A : Type u) [Ring A] :=
  (ModuleCat.isFiniteLength A : ObjectProperty (ModuleCat.{v} A)).FullSubcategory

namespace WeylAlgebra

section Filtration

variable (R : Type u) [CommRing R] (ι : Type v)

/-- The Bernstein filtration `F_p D(n) = (F_1 D(n))^p`, where `F_1 D(n)` is the `R`-span of `1`,
the `X_i` and the `∂_i`: `F_p D(n)` is the span of the monomials `x^α ∂^β` with
`|α| + |β| ≤ p` (`F_0 D(n) = R·1`). Auxiliary to the definition of holonomic modules.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 32.
Catalogue: rt-not-category-holonomic-d-modules. -/
def bernsteinFiltration (p : ℕ) : Submodule R (WeylAlgebra R ι) :=
  Submodule.span R (insert 1 (Set.range X ∪ Set.range D)) ^ p

end Filtration

section Holonomic

variable (k : Type u) [Field k] (ι : Type v) [Fintype ι]

/-- A module `M` over `D(n) = WeylAlgebra k ι` (`n = |ι|`, `M` carrying a compatible
`k`-structure) is holonomic if it is finitely generated and `d(M) ≤ n`: for every finite set
`S ⊆ M` there is `c` with `dim_k (F_p D(n) · S) ≤ c (p + 1)^n` for all `p`, where `F` is the
Bernstein filtration. For finitely generated `M` and a generating set `S`, `F_p D(n) · S` is a
good filtration, whose dimension is a polynomial of degree `d(M)` for large `p`; so the condition
says `d(M) ≤ n`. In characteristic zero Bernstein's inequality `d(M) ≥ n` for `M ≠ 0` makes this
the source's `M = 0 or d(M) = n`. The zero module is holonomic.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 32.
Catalogue: rt-not-category-holonomic-d-modules. -/
def IsHolonomic (M : Type w) [AddCommGroup M] [Module k M] [Module (WeylAlgebra k ι) M]
    [IsScalarTower k (WeylAlgebra k ι) M] : Prop :=
  Module.Finite (WeylAlgebra k ι) M ∧
    ∀ S : Finset M, ∃ c : ℕ, ∀ p : ℕ,
      Module.rank k (Submodule.span k
          (Set.image2 (· • ·) (bernsteinFiltration k ι p : Set (WeylAlgebra k ι)) (S : Set M)))
        ≤ (c * (p + 1) ^ Fintype.card ι : ℕ)

/-- The holonomic modules, as a property of objects of `ModuleCat D(n)`: `M` is finitely
generated of Bernstein dimension at most `n`, for the `k`-structure restricted along `k → D(n)`
(`Module.restrictScalars`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 32.
See more: standard textbooks
Convention: on affine space holonomic is read through the Bernstein filtration (dimension at most n, zero allowed), in place of the dimension of the characteristic variety; in characteristic zero the two agree by Bernstein's theorem. -/
def holonomic : ObjectProperty (ModuleCat.{w} (WeylAlgebra k ι)) :=
  fun M =>
    letI := Module.restrictScalars k (WeylAlgebra k ι) M
    haveI := IsScalarTower.restrictScalars k (WeylAlgebra k ι) M
    IsHolonomic k ι M

/-- The category `Hol(D(n))` of holonomic `D(n)`-modules, the full subcategory of
`ModuleCat D(n)` (inside `M_fg(D(n))`) on `WeylAlgebra.holonomic`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 32.
Catalogue: rt-not-category-holonomic-d-modules. -/
abbrev HolonomicModuleCat :=
  (holonomic k ι : ObjectProperty (ModuleCat.{w} (WeylAlgebra k ι))).FullSubcategory

end Holonomic

end WeylAlgebra
