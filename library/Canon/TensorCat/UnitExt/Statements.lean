import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.UnitExt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteType

/-!
# The Etingof–Ostrik conjecture on the Ext algebra of a finite tensor category

* `TensorCat.finiteType_unitExtAlgebra`: `Ext^•(1, 1)` is a finitely generated algebra.
* `TensorCat.exists_generators_extAlgebra_over_unitExtAlgebra`: `Ext^•(X, X)` is finite over it.
-/

noncomputable section

universe t v u

open CategoryTheory MonoidalCategory Abelian

namespace TensorCat

/-- **Etingof–Ostrik conjecture, the unit object.** For a finite tensor category `C` over an
algebraically closed field `k`, with simple unit object, the Yoneda algebra
`E(C) = ⨁_n Ext^n(1, 1)` is a finitely generated `k`-algebra.

Catalogue: qt-thm-w-etingofostrik-conjecture-finite-generation-of-th
First proved or stated (we believe): Etingof, Ostrik (2003), Finite tensor categories.
See more: etingof-ostrik-finite-tensor-categories p.10 -/
theorem finiteType_unitExtAlgebra (k : Type t) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    (hC : IsFiniteTensorCategory k C) [Simple (𝟙_ C)] :
    letI : HasExt.{max u v} C := HasExt.standard C
    Algebra.FiniteType k (ExtAlgebra (𝟙_ C)) := sorry

/-- **Etingof–Ostrik conjecture, self-extensions.** For a finite tensor category `C` over an
algebraically closed field `k` and an object `X`, the module `Ext^•(X, X)` over `Ext^•(1, 1)`
through `f ↦ f ⊗ id_X` is finitely generated: there are `u_1, …, u_m` such that every element is
`∑ φ_X(a_i) u_i`.

Catalogue: qt-thm-w-etingofostrik-conjecture-ext-x-x-is-finite-over
First proved or stated (we believe): Etingof, Ostrik (2003), Finite tensor categories.
See more: etingof-ostrik-finite-tensor-categories p.10 -/
theorem exists_generators_extAlgebra_over_unitExtAlgebra (k : Type t) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    (hC : IsFiniteTensorCategory k C) (X : C) :
    letI : HasExt.{max u v} C := HasExt.standard C
    ∃ (m : ℕ) (g : Fin m → ExtAlgebra X), ∀ x : ExtAlgebra X,
      ∃ a : Fin m → ExtAlgebra (𝟙_ C), x = ∑ i, unitExtAction k X (a i) * g i := sorry

end TensorCat
