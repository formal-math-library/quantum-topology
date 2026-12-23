/-
Tests for the row of colours and directions at a base of a coupon.
-/
import Canon.Lemmas.RibbonGraph.Examples
import Canon.Published2.CouponRow

/-!
# Tests for `Published2.CouponRow.row`

The examples are the coupon with `n` ribbons below it and `m` ribbons above it, and the coupon with
one ribbon that leaves its bottom base and comes back to it.
-/

namespace Published2.CouponRow.RowSanity

open CategoryTheory MonoidalCategory RibbonGraphB

universe v u

variable {κ : Type*}

/-- Value. The object carried by a base of a coupon is the product `V₁^ε₁ ⊗ ⋯ ⊗ Vₙ^εₙ` for the row
`(V₁, ε₁), …, (Vₙ, εₙ)` of the base. -/
theorem tensorList_row {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (top : Bool) :
    tensorList ((row Γ col c top).map fun a ↦ if a.2 then a.1 else a.1ᘁ) =
      Γ.baseColour col c top := by
  rw [row, List.map_map]
  rfl

/-- An example. A coupon with `n` ribbons below it, coloured `V i` and with the directions `ε i`,
and `m` ribbons above it, coloured `W j` and with the directions `η j`. -/
theorem row_corolla {n m : ℕ} (ε : Fin n → Bool) (η : Fin m → Bool) (V : Fin n → κ)
    (W : Fin m → κ) :
    row (corolla ε η) (Fin.append V W) (0 : Fin 1) false = List.ofFn (fun i ↦ (V i, ε i)) ∧
      row (corolla ε η) (Fin.append V W) (0 : Fin 1) true = List.ofFn fun j ↦ (W j, η j) := by
  constructor
  · simp only [row, corolla, List.ofFn_eq_map, Bool.false_eq_true, if_false, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    cases h : ε i <;> simp [upward, h]
  · simp only [row, corolla, List.ofFn_eq_map, if_true, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    cases h : η i <;> simp [upward, h]

/-- An example. A ribbon of colour `X` that leaves the bottom base of a coupon and comes back to it
on the right is directed downwards at its first end and upwards at its second. -/
theorem row_hookGraph (X : κ) :
    row hookGraph (fun _ ↦ X) (0 : Fin 1) false = [(X, false), (X, true)] ∧
      row hookGraph (fun _ ↦ X) (0 : Fin 1) true = [] :=
  ⟨rfl, rfl⟩

end Published2.CouponRow.RowSanity
