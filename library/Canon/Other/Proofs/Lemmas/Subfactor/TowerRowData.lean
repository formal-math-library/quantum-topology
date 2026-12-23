import Canon.Other.Proofs.Lemmas.Subfactor.CommutantRow
import Canon.Other.Proofs.Subfactor.StandardInvariant

/-!
# The two rows of a Jones tower as row data

The inclusions, Jones projections and traces by which the standard invariant of a tower is read
off make both rows of higher relative commutants row data, so both are finite dimensional.

## Main results

* `Canon.Subfactor.JonesTower.isRowData_evenRow`, `isRowData_oddRow`
* `Canon.Subfactor.JonesTower.finiteDimensional_evenRow`, `finiteDimensional_oddRow`
-/

open scoped ComplexOrder ENNReal

universe u

namespace Canon.Subfactor.JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- The row `N′ ∩ M_k` of a Jones tower is row data. -/
theorem isRowData_evenRow :
    IsRowData (A := T.evenRow) (fun k => T.commutantProj (Nat.zero_le k))
      (fun k => T.commutantIncl (Nat.zero_le k)) (fun k => T.commutantTr (Nat.zero_le k))
      N.index.toReal⁻¹ :=
  T.isRowData_zero _ _ _ (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- The row `M′ ∩ M_k` of a Jones tower is row data. -/
theorem isRowData_oddRow :
    IsRowData (A := T.oddRow) (fun k => T.commutantProj (Nat.le_add_left 1 k))
      (fun k => T.commutantIncl (Nat.le_add_left 1 k))
      (fun k => T.commutantTr (Nat.le_add_left 1 k)) N.index.toReal⁻¹ :=
  T.isRowData_one _ _ _ (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- The algebras `N′ ∩ M_k` are finite dimensional. -/
theorem finiteDimensional_evenRow (k : ℕ) : FiniteDimensional ℂ (T.evenRow k) :=
  T.finiteDimensional_zero (fun j => T.commutantIncl (Nat.zero_le j))
    (fun j => T.commutantProj (Nat.zero_le j)) (fun j => T.commutantTr (Nat.zero_le j))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) k

/-- The algebras `M′ ∩ M_k` are finite dimensional. -/
theorem finiteDimensional_oddRow (k : ℕ) : FiniteDimensional ℂ (T.oddRow k) :=
  T.finiteDimensional_one (fun j => T.commutantIncl (Nat.le_add_left 1 j))
    (fun j => T.commutantProj (Nat.le_add_left 1 j)) (fun j => T.commutantTr (Nat.le_add_left 1 j))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) k

end Canon.Subfactor.JonesTower
