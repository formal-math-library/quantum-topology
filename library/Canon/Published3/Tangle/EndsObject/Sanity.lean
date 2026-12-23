/-
Tests for the objects of the ends of coloured tangles.
-/
import Canon.Published3.Tangle.EndsObject
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.ModifiedTrace.PointedExample
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for the objects of ends

* An end that runs upwards gives the object of its colour, one that runs downwards the dual.  The
  object of a row is that of `RibbonDiagramB.obj` for the same row of signed colours.
* In the discrete category of a group the object of a row is the product, from left to right, of the
  colours with exponent `1` for the ends that run upwards and `-1` for the others.  For a group that
  is not commutative the order of the ends is seen there.
* In the pointed category of `ℤ/4` the two ends of colour `1` have the degrees `1` and `3`.
* In finite-dimensional vector spaces the dimension of the object of a row is the product of the
  dimensions of the colours.
-/

namespace Published3.EndsObjectSanity

universe u v w

open CategoryTheory MonoidalCategory ModifiedTrace.Example

section General

variable {I : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (F : I → C)

/-- The end of a strand that runs upwards gives the object of its colour. -/
theorem toObject_up (i : I) : TangleEnd.toObject F (i, true) = F i :=
  rfl

/-- The end of a strand that runs downwards gives the dual of the object of its colour. -/
theorem toObject_down (i : I) : TangleEnd.toObject F (i, false) = (F i)ᘁ :=
  rfl

/-- The empty row gives the unit object. -/
theorem endsObject_nil : endsObject F [] = 𝟙_ C :=
  rfl

/-- The row of signed colours of a row of ends, bracketed to the right. -/
def row : List (TangleEnd I) → FreeMonoidalCategory (C × Bool)
  | [] => .unit
  | a :: s => .tensor (.of (F a.1, a.2)) (row s)

/-- The object of a row of ends is the object that the Reshetikhin–Turaev functor on ribbon graphs
gives to the row of their signed colours. -/
theorem obj_row : ∀ s : List (TangleEnd I), RibbonDiagramB.obj (row F s) = endsObject F s
  | [] => rfl
  | a :: s => congrArg (a.toObject F ⊗ ·) (obj_row s)

end General

/-- In the discrete category of a group, the object of a row is the product of its colours from left
to right, inverted for the strands that run downwards. -/
theorem val_endsObject {G : Type} [Group G] {I : Type} (F : I → DiscreteGroupCat G) :
    ∀ s : List (TangleEnd I), (endsObject F s).val =
      (s.map fun a => if a.2 then (F a.1).val else (F a.1).val⁻¹).prod
  | [] => rfl
  | (i, true) :: s => by
    rw [List.map_cons, List.prod_cons, ← val_endsObject F s]
    rfl
  | (i, false) :: s => by
    rw [List.map_cons, List.prod_cons, ← val_endsObject F s]
    rfl

/-- For two permutations of three letters that do not commute, the two rows with these colours have
different objects. -/
theorem endsObject_swap_ne :
    endsObject (fun σ : Equiv.Perm (Fin 3) => (⟨σ⟩ : DiscreteGroupCat (Equiv.Perm (Fin 3))))
        [(Equiv.swap 0 1, true), (Equiv.swap 1 2, true)] ≠
      endsObject (fun σ : Equiv.Perm (Fin 3) => (⟨σ⟩ : DiscreteGroupCat (Equiv.Perm (Fin 3))))
        [(Equiv.swap 1 2, true), (Equiv.swap 0 1, true)] :=
  fun h => absurd (congrArg DiscreteGroupCat.val h) (by decide)

/-- In the pointed category of `ℤ/4`, the ends of colour `1` have the degrees `1` and `-1 = 3`. -/
theorem deg_toObject :
    (TangleEnd.toObject ob (1, true)).deg = 1 ∧ (TangleEnd.toObject ob (1, false)).deg = 3 := by
  decide

/-- In finite-dimensional vector spaces, the object of a row has the product of the dimensions of
its colours for dimension. -/
theorem finrank_endsObject (k : Type) [Field k] {I : Type} (F : I → FGModuleCat k)
    (s : List (TangleEnd I)) :
    Module.finrank k (endsObject F s : FGModuleCat k) =
      (s.map fun a => Module.finrank k (F a.1)).prod := by
  induction s with
  | nil => exact Module.finrank_self k
  | cons a s ih =>
    obtain ⟨i, b⟩ := a
    rw [List.map_cons, List.prod_cons, ← ih]
    cases b
    · change Module.finrank k
        (TensorProduct k (Module.Dual k (F i)) (endsObject F s : FGModuleCat k)) = _
      rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq]
    · change Module.finrank k (TensorProduct k (F i) (endsObject F s : FGModuleCat k)) = _
      rw [Module.finrank_tensorProduct]

end Published3.EndsObjectSanity
