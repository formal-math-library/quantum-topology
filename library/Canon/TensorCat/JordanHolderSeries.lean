/-
Jordan–Hölder series of objects of abelian categories.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Jordan–Hölder series

A Jordan–Hölder series of an object `X` of an abelian category is a finite chain
`0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ = X` of subobjects of `X` whose successive quotients `Xᵢ / Xᵢ₋₁` are
simple objects. An object has finite length when it has such a series.

* `TensorCat.JordanHolderSeries X`: the Jordan–Hölder series of `X`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

/-- A Jordan–Hölder series of an object `X` of an abelian category: a number `n`, the length of
the series, and a chain `0 = X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ = X` of subobjects of `X` such that each quotient
`Xᵢ₊₁ / Xᵢ`, for `i < n`, is a simple object. A subobject of `X` is an isomorphism class of
monomorphisms into `X`; for `Xᵢ ≤ Xᵢ₊₁` the inclusion `Xᵢ ⟶ Xᵢ₊₁` is the morphism that commutes
with the monomorphisms into `X`, and the quotient `Xᵢ₊₁ / Xᵢ` is its cokernel. Each inclusion is
proper, since a simple object is not zero.

Convention: the subobjects are indexed by `0, …, n` and the step `i`, for `i < n`, goes from `Xᵢ` to `Xᵢ₊₁`; it is the step written `Xᵢ ⊂ Xᵢ₊₁` with index `i + 1` in a chain `X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ`. An object has finite length when the type of its Jordan–Hölder series is not empty.

See more: egno-tensor-categories p.22 -/
structure JordanHolderSeries {C : Type u} [Category.{v} C] [Abelian C] (X : C) where
  /-- The number `n` of steps of the series. -/
  length : ℕ
  /-- The subobjects `X₀, …, Xₙ` of `X`. -/
  sub : Fin (length + 1) → Subobject X
  /-- The series starts with the zero subobject. -/
  sub_zero : sub 0 = ⊥
  /-- The series ends with `X` itself. -/
  sub_last : sub (Fin.last length) = ⊤
  /-- Each subobject of the series is contained in the next one. -/
  le_succ (i : Fin length) : sub i.castSucc ≤ sub i.succ
  /-- Each quotient `Xᵢ₊₁ / Xᵢ` is a simple object. -/
  simple_cokernel (i : Fin length) :
    Simple (cokernel (Subobject.ofLE (sub i.castSucc) (sub i.succ) (le_succ i)))

end TensorCat
