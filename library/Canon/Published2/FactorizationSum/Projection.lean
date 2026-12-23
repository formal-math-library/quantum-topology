/-
The projections of a direct sum of graded factorizations.
-/
import Canon.MatrixFactorization.Operations

/-!
# The projections of a direct sum of graded factorizations

## Main definitions

* `Published2.FactorizationSum.projection F j`: the projection of a direct sum onto a summand.
-/

namespace Published2.FactorizationSum

open CategoryTheory MatrixFactorization GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {J : Type} (F : J → GradedFactorization ι n w)
  (j : J)

private theorem isGradedMap_lapply :
    IsGradedMap (DFinsupp.basis fun j => (F j).basis)
      (fun x : Σ j, (F j).Gen => (F x.1).parity x.2) (fun x : Σ j, (F j).Gen => (F x.1).deg x.2)
      (F j).basis (F j).parity (F j).deg
      (DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j) 0 0 := by
  classical
  rintro ⟨i, g⟩ h
  rw [directSum_basis_apply, DFinsupp.lapply_apply]
  by_cases hij : i = j
  · subst hij
    rw [DFinsupp.single_eq_same]
    exact IsGradedMap.id g h
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hij), map_zero, Finsupp.zero_apply]
    exact ⟨fun _ => rfl, HasDegree.zero _⟩

/-- The projection of the direct sum of a family of graded factorizations onto the summand `F j`.

See more: khovanov-rozansky-matrix-factorizations-i p.19 -/
noncomputable def projection : directSum F ⟶ F j :=
  ⟨DFinsupp.lapply j, isGradedMap_lapply F j, rfl⟩

end Published2.FactorizationSum
