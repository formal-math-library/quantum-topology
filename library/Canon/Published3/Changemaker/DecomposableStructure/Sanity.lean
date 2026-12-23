import Canon.Published3.Changemaker.DecomposableStructure
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the structure of decomposable changemaker lattices

* The smallest members of the three families are found among all vectors with small entries, and
  some larger members are given.
* The vertex bases that the source gives for the three families have the products of a sum of two
  linear lattices.
* With four entries the structure is that of five changemakers. Two lattices that are sums, but not
  of linear lattices, do not have it.
-/

namespace Published3.Changemaker

open Matrix

/-! ### The three families -/

/-- Value. The changemaker `(1, 1, 2, 3, 6)` belongs to the family `A_{2,4}`, and no other vector
with five small entries belongs to a family `A_{s,m}`. -/
theorem isFamilyA_five_entries : ∀ (b c : Fin 4) (d : Fin 7) (s m : Fin 5),
    IsFamilyA ![1, 1, b.val, c.val, d.val] s m ↔ s = 2 ∧ m = 4 ∧ b = 2 ∧ c = 3 ∧ d = 6 := by
  decide +kernel

/-- Value. The changemaker `(1, 1, 2, 4)` belongs to the family `B_3`, and no other vector with four
small entries belongs to a family `B_m`. -/
theorem isFamilyB_four_entries : ∀ (a b c : Fin 5) (m : Fin 4),
    IsFamilyB ![1, a.val, b.val, c.val] m ↔ m = 3 ∧ a = 1 ∧ b = 2 ∧ c = 4 := by
  decide +kernel

/-- Value. The changemaker `(1, 1, 2, 2)` belongs to the family `C_{2,3}`, and no other vector with
four small entries belongs to a family `C_{s,m}`. -/
theorem isFamilyC_four_entries : ∀ (a b c : Fin 5) (s m : Fin 4),
    IsFamilyC ![1, a.val, b.val, c.val] s m ↔ s = 2 ∧ m = 3 ∧ a = 1 ∧ b = 2 ∧ c = 2 := by
  decide +kernel

/-- Value. Larger members of the families `A_{3,6}`, `B_5` and `C_{3,5}`. -/
theorem isFamily_larger : IsFamilyA ![1, 1, 1, 3, 4, 4, 12] 3 6 ∧ IsFamilyB ![1, 1, 2, 2, 2, 8] 5 ∧
    IsFamilyC ![1, 1, 1, 3, 3, 6] 3 5 := by
  decide +kernel

/-- Value. For the family `A_{2,4}` the vectors `v₃, v₁, -(v₄ + v₁)` have the products of the linear
lattice with the weights `3, 2, 4`, and `v₂` is orthogonal to them. -/
theorem vertexBasis_familyA :
    let v := standardVector ![1, 1, 2, 3, 6]
    (of fun i j => ![v 3, v 1, -(v 4 + v 1), v 2] i ⬝ᵥ ![v 3, v 1, -(v 4 + v 1), v 2] j) =
      !![3, -1, 0, 0; -1, 2, -1, 0; 0, -1, 4, 0; 0, 0, 0, 3] := by
  decide +kernel

/-- Value. For the family `B_3` the vectors `v₂, -v₃` have the products of the linear lattice with
the weights `3, 4`, and `v₁` is orthogonal to them. -/
theorem vertexBasis_familyB :
    let v := standardVector ![1, 1, 2, 4]
    (of fun i j => ![v 2, -v 3, v 1] i ⬝ᵥ ![v 2, -v 3, v 1] j) =
      !![3, -1, 0; -1, 4, 0; 0, 0, 2] := by
  decide +kernel

/-- Value. For the family `C_{2,4}` the vectors `v₃, v₂, v₄` have the products of the linear lattice
with the weights `2, 3, 3`, and `v₁` is orthogonal to them. -/
theorem vertexBasis_familyC : IsFamilyC ![1, 1, 2, 2, 4] 2 4 ∧
    let v := standardVector ![1, 1, 2, 2, 4]
    (of fun i j => ![v 3, v 2, v 4, v 1] i ⬝ᵥ ![v 3, v 2, v 4, v 1] j) =
      !![2, -1, 0, 0; -1, 3, -1, 0; 0, -1, 3, 0; 0, 0, 0, 2] := by
  decide +kernel

/-! ### The structure -/

/-- Value. Among the vectors with four small entries five have the structure: `(1, 1, 1, 1)`,
`(1, 1, 1, 3)` and `(1, 1, 2, 3)`, which are built from the empty basis, and `(1, 1, 2, 2)` and
`(1, 1, 2, 4)`. -/
theorem hasDecomposableStructure_four_entries : ∀ a b c : Fin 5,
    HasDecomposableStructure ![1, a.val, b.val, c.val] ↔ (a, b, c) ∈
      [(1, 1, 1), (1, 1, 3), (1, 2, 2), (1, 2, 3), ((1 : Fin 5), (2 : Fin 5), (4 : Fin 5))] := by
  decide +kernel

/-- Non-example. For the changemaker `(1, 1, 1, 3, 6)` the vectors `v₁, v₂` are orthogonal to
`v₃, v₄`, but `v₃, v₄` do not span a linear lattice, and the structure is not there. -/
theorem not_hasDecomposableStructure : ¬ HasDecomposableStructure ![1, 1, 1, 3, 6] ∧
    let v := standardVector ![1, 1, 1, 3, 6]
    (of fun i j => ![v 1, v 2, v 3, v 4] i ⬝ᵥ ![v 1, v 2, v 3, v 4] j) =
      !![2, -1, 0, 0; -1, 2, 0, 0; 0, 0, 4, 2; 0, 0, 2, 5] := by
  decide +kernel

end Published3.Changemaker
