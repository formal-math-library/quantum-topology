import Canon.Topology.Knot.Grid.Alexander
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

namespace GridAlexanderChecks

open GridDiagram

/-- The unknot of grid number two: `O` on the diagonal, `X` off it. -/
def unknot₂ : GridDiagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩

/-- A trefoil of grid number five: `O` on the diagonal, `X` two rows higher, cyclically. -/
def trefoil₅ : GridDiagram 5 := ⟨1, Equiv.addRight 2, by decide⟩

/-- The Hopf link of grid number four: `O` on the diagonal, `X` two rows higher, cyclically; its
components are the columns `{0, 2}` and `{1, 3}`. -/
def hopf₄ : GridDiagram 4 := ⟨1, Equiv.addRight 2, by decide⟩

/-- The unknot's grid has one component. -/
theorem unknot₂_subsingleton : Subsingleton unknot₂.Component := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_⟩
  change unknot₂.next.SameCycle a b
  revert a b
  decide

/-- Every column of the trefoil's grid lies on the component of column `0`. -/
theorem trefoil₅_componentOf (k : Fin 5) : trefoil₅.componentOf k = trefoil₅.componentOf 0 := by
  apply Quotient.sound
  change trefoil₅.next.SameCycle k 0
  revert k
  decide

/-- The exponent of a column of the trefoil's grid, on its one component. -/
theorem trefoil₅_strandExponent (k : Fin 5) :
    trefoil₅.strandExponent k =
      Pi.single (trefoil₅.componentOf 0) (if trefoil₅.X k < trefoil₅.O k then 1 else -1) := by
  rw [strandExponent, trefoil₅_componentOf]

/-- Column `3` of the trefoil's grid (its `X` in row `0`, its `O` in row `3`) is crossed by the
lines between rows `0, 1`, `1, 2` and `2, 3`, and not by the line above its `O`. -/
theorem trefoil₅_crosses_three (j : Fin 4) : trefoil₅.Crosses j 3 ↔ j ≠ 3 := by
  revert j
  decide

/-- The strand of column `3` of the trefoil's grid runs upwards (exponent `+1`), that of column `0`
downwards (exponent `−1`). -/
theorem trefoil₅_strandExponent_three_zero :
    trefoil₅.strandExponent 3 = Pi.single (trefoil₅.componentOf 0) 1 ∧
      trefoil₅.strandExponent 0 = Pi.single (trefoil₅.componentOf 0) (-1) := by
  simp (config := {decide := true}) [trefoil₅_strandExponent]

/-- An entry of the trefoil's Fox matrix with a prefix of three generators, two of them downward
and one upward: the relation of position `1` crosses the columns `0, 1, 3, 4`, and the entry in
column `4` is the image of the prefix `x₀ x₁ x₃`, namely `t⁻¹`. -/
theorem trefoil₅_foxMatrix_one_four :
    trefoil₅.foxMatrix 1 4 =
      AddMonoidAlgebra.single (Pi.single (trefoil₅.componentOf 0) (-1)) 1 := by
  simp (config := {decide := true}) [foxMatrix, Finset.sum_filter, Fin.sum_univ_five,
    trefoil₅_strandExponent, ← Pi.single_add]

/-- The trefoil's maximal minor deleting column `0` is `t⁻⁴ (1 − t + t²)`. -/
theorem trefoil₅_alexanderMinor_zero :
    trefoil₅.alexanderMinor 0 =
      AddMonoidAlgebra.single (Pi.single (trefoil₅.componentOf 0) (-4)) 1 *
        (1 - AddMonoidAlgebra.single (Pi.single (trefoil₅.componentOf 0) 1) 1 +
          AddMonoidAlgebra.single (Pi.single (trefoil₅.componentOf 0) 2) 1) := by
  rw [alexanderMinor, Matrix.det_succ_row_zero]
  simp (config := {decide := true}) [Fin.sum_univ_succ, Matrix.det_succ_row_zero, foxMatrix,
    Finset.sum_filter, trefoil₅_strandExponent, ← Pi.single_add,
    Matrix.submatrix, Fin.succAbove, AddMonoidAlgebra.single_mul_single, mul_add, mul_sub]
  abel

/-- The trefoil's grid has one component. -/
theorem trefoil₅_subsingleton : Subsingleton trefoil₅.Component :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun a b =>
    (trefoil₅_componentOf a).trans (trefoil₅_componentOf b).symm⟩

/-- The grid's Alexander polynomial of the trefoil is `1 − t + t²`, up to `±t^k`. -/
theorem trefoil₅_isKnotAlexanderPolynomial :
    trefoil₅.IsKnotAlexanderPolynomial
      (1 - AddMonoidAlgebra.single (Pi.single (trefoil₅.componentOf 0) 1) 1 +
        AddMonoidAlgebra.single (Pi.single (trefoil₅.componentOf 0) 2) 1) :=
  ⟨trefoil₅_subsingleton, 0, 1, Pi.single (trefoil₅.componentOf 0) (-4),
    trefoil₅_alexanderMinor_zero⟩

/-- The unknot's Fox matrix has entry `t⁻¹` at `(0, 1)`, in column `1`: the one relation crosses
both columns, and the strand of column `0` runs downwards. -/
theorem unknot₂_foxMatrix_zero_one :
    unknot₂.foxMatrix 0 1 =
      AddMonoidAlgebra.single (Pi.single (unknot₂.componentOf 0) (-1)) 1 := by
  simp (config := {decide := true}) [foxMatrix, Finset.sum_filter, Fin.sum_univ_two,
    strandExponent]

/-- The grid's Alexander polynomial of the unknot is `1`, up to `±t^k`. -/
theorem unknot₂_isKnotAlexanderPolynomial : unknot₂.IsKnotAlexanderPolynomial 1 := by
  refine ⟨unknot₂_subsingleton, 0, 1, Pi.single (unknot₂.componentOf 0) (-1), ?_⟩
  rw [alexanderMinor, Matrix.det_unique]
  simpa using unknot₂_foxMatrix_zero_one

/-- The component of column `0` of the Hopf grid holds column `2` as well. -/
theorem hopf₄_componentOf_two : hopf₄.componentOf 2 = hopf₄.componentOf 0 :=
  Quotient.sound (by change hopf₄.next.SameCycle 2 0; decide)

/-- The component of column `1` of the Hopf grid holds column `3` as well. -/
theorem hopf₄_componentOf_three : hopf₄.componentOf 3 = hopf₄.componentOf 1 :=
  Quotient.sound (by change hopf₄.next.SameCycle 3 1; decide)

/-- The Hopf grid has two components: columns `0` and `1` lie on different ones. -/
theorem hopf₄_componentOf_ne : hopf₄.componentOf 0 ≠ hopf₄.componentOf 1 := by
  intro h
  have : hopf₄.next.SameCycle 0 1 := Quotient.exact h
  revert this
  decide

/-- The Hopf grid's maximal minor deleting column `0` is `−t_A⁻² t_B⁻¹ (1 − t_A)`, where `A` is the
component of column `0` and `B` the other one. -/
theorem hopf₄_alexanderMinor_zero :
    hopf₄.alexanderMinor 0 =
      AddMonoidAlgebra.single
          (Pi.single (hopf₄.componentOf 0) (-2) + Pi.single (hopf₄.componentOf 1) (-1)) (-1) *
        (1 - AddMonoidAlgebra.single (Pi.single (hopf₄.componentOf 0) 1) 1) := by
  rw [alexanderMinor, Matrix.det_succ_row_zero]
  simp (config := {decide := true}) [Fin.sum_univ_succ, Matrix.det_succ_row_zero, foxMatrix,
    Finset.sum_filter, strandExponent, hopf₄_componentOf_two, hopf₄_componentOf_three,
    Matrix.submatrix, Fin.succAbove, AddMonoidAlgebra.single_mul_single, mul_add, mul_sub]
  set A := hopf₄.componentOf 0
  set B := hopf₄.componentOf 1
  have e₁ : Pi.single (M := fun _ => ℤ) A (-1) + (Pi.single A (-1) + Pi.single B (-1)) =
      Pi.single A (-2) + Pi.single B (-1) := by
    ext c; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
  have e₂ : Pi.single (M := fun _ => ℤ) A (-1) +
        (Pi.single A (-1) + (Pi.single B (-1) + Pi.single A 1)) =
      Pi.single A (-2) + Pi.single B (-1) + Pi.single A 1 := by
    ext c; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
  rw [e₁, e₂]

/-- The character of the exponents sending `t^k` to `(−1)^(k A)`, where `A` is the component of
column `0` of the Hopf grid: it evaluates `t_A` at `−1` and the other variable at `1`. -/
def hopfSign : Multiplicative (hopf₄.Component → ℤ) →* ℤ where
  toFun k := (((-1 : ℤˣ) ^ (Multiplicative.toAdd k (hopf₄.componentOf 0)) : ℤˣ) : ℤ)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

/-- The evaluation `t_A = −1`, `t_B = 1` of the Laurent polynomials of the Hopf grid. -/
noncomputable def hopfEval : AddMonoidAlgebra ℤ (hopf₄.Component → ℤ) →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ (hopf₄.Component → ℤ) hopfSign).toRingHom

/-- The link clause, as we read and formalise it, fails in Lean on the Hopf link: the maximal minor deleting column `0` is not
`±t^k Δ` times `1 − t_B`, the factor of the component that is NOT that of the deleted column (at
`t_A = −1`, `t_B = 1` the minor is `−2` and the product `0`). By `hopf₄_alexanderMinor_zero` it is
`±t^k` times `1 − t_A`, the factor of the deleted column's own component, with `Δ = 1`. -/
theorem hopf₄_printed_link_clause_fails (ε : ℤˣ) (k : hopf₄.Component → ℤ)
    (Δ : AddMonoidAlgebra ℤ (hopf₄.Component → ℤ)) :
    hopf₄.alexanderMinor 0 ≠ AddMonoidAlgebra.single k (ε : ℤ) * Δ *
      (1 - AddMonoidAlgebra.single (Pi.single (hopf₄.componentOf 1) 1) 1) := by
  intro h
  have h' := congrArg hopfEval h
  rw [hopf₄_alexanderMinor_zero] at h'
  simp [hopfEval, AddMonoidAlgebra.lift_single, hopfSign, hopf₄_componentOf_ne] at h'

/-- Non-example: the Hopf grid presents a link of two components, so nothing is its knot
Alexander polynomial. -/
theorem hopf₄_not_isKnotAlexanderPolynomial (Δ : AddMonoidAlgebra ℤ (hopf₄.Component → ℤ)) :
    ¬ hopf₄.IsKnotAlexanderPolynomial Δ :=
  fun h => hopf₄_componentOf_ne (h.1.elim _ _)

/-- The augmentation `t = 1` of the unknot's Laurent polynomials. -/
noncomputable def unknotAug : AddMonoidAlgebra ℤ (unknot₂.Component → ℤ) →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ (unknot₂.Component → ℤ) 1).toRingHom

/-- Either maximal minor of the unknot's grid has value `1` at `t = 1`. -/
theorem unknotAug_alexanderMinor (i₀ : Fin 2) : unknotAug (unknot₂.alexanderMinor i₀) = 1 := by
  rw [alexanderMinor, Matrix.det_unique]
  fin_cases i₀ <;>
    simp (config := {decide := true}) [unknotAug, foxMatrix, AddMonoidAlgebra.lift_single]

/-- Non-example: `1 − t` is not the unknot's Alexander polynomial (whichever column is deleted, the
minor is `1` at `t = 1`, where `±t^k (1 − t)` is `0`). -/
theorem unknot₂_not_isKnotAlexanderPolynomial_one_sub :
    ¬ unknot₂.IsKnotAlexanderPolynomial
      (1 - AddMonoidAlgebra.single (Pi.single (unknot₂.componentOf 0) 1) 1) := by
  rintro ⟨-, i₀, ε, k, h⟩
  have h' := congrArg unknotAug h
  rw [unknotAug_alexanderMinor] at h'
  simp [unknotAug, AddMonoidAlgebra.lift_single] at h'

end GridAlexanderChecks

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
