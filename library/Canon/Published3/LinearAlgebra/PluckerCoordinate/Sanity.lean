/-
Tests for the Plücker coordinates.
-/
import Canon.Published3.LinearAlgebra.PluckerCoordinate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Tests for the Plücker coordinates

* The coordinates are the minors of the matrix whose rows are the vectors.
* Another basis multiplies them by a determinant, and a permutation of the columns by its sign.
* They vanish together exactly if the vectors are linearly dependent.
* The coordinates of a plane in a space of dimension four satisfy the Plücker relation.
* The powers of a diagonal matrix, applied to one vector, have Vandermonde determinants as
  coordinates.
-/

namespace Published3.PluckerCoordinateSanity

open Matrix Finset

variable {K : Type*} [Field K] {ι : Type*} {k : ℕ}

/-- The coordinates are minors of the matrix whose rows are the vectors. -/
theorem pluckerCoordinate_eq_det (w : Fin k → ι → K) (i : Fin k → ι) :
    pluckerCoordinate w i = ((Matrix.of w).submatrix id i).det :=
  det_transpose _

/-- A basis of the plane `ℚ²`, whose only coordinate is a determinant. -/
theorem pluckerCoordinate_two :
    pluckerCoordinate ![![1, 2], ![3, 4]] ![0, 1] = (-2 : ℚ) := by
  rw [pluckerCoordinate_eq_det, det_fin_two]
  norm_num

/-- The coordinates of a subspace in another basis. -/
theorem pluckerCoordinate_basis (w : Fin k → ι → K) (g : Matrix (Fin k) (Fin k) K)
    (i : Fin k → ι) :
    pluckerCoordinate (fun a => ∑ b, g a b • w b) i = g.det * pluckerCoordinate w i := by
  rw [pluckerCoordinate_eq_det, pluckerCoordinate_eq_det, ← det_mul]
  congr 1
  ext a b
  simp [mul_apply]

/-- A permutation of the columns multiplies the coordinate by its sign. -/
theorem pluckerCoordinate_perm (w : Fin k → ι → K) (i : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    pluckerCoordinate w (i ∘ σ) = σ.sign * pluckerCoordinate w i := by
  rw [pluckerCoordinate_eq_det, pluckerCoordinate_eq_det, ← det_permute']
  rfl

/-- Some coordinate is different from zero exactly if the vectors are linearly independent. -/
theorem exists_pluckerCoordinate_ne_zero_iff (w : Fin k → ι → K) :
    (∃ i, pluckerCoordinate w i ≠ 0) ↔ LinearIndependent K w := by
  constructor
  · rintro ⟨i, hi⟩
    rw [pluckerCoordinate_eq_det] at hi
    have := (linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hi.isUnit))
    exact this.of_comp (LinearMap.funLeft K K i)
  · intro h
    have hc : Submodule.span K (Set.range fun (j : ι) a => w a j) = ⊤ := by
      by_contra hlt
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hlt)
      refine hf (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
      refine Fintype.linearIndependent_iff.1 h (fun a => f (Pi.single a 1)) (funext fun j => ?_) a
      have hj : f (fun a => w a j) = 0 := hle (Submodule.subset_span ⟨j, rfl⟩)
      rw [pi_eq_sum_univ' fun a => w a j, map_sum] at hj
      simpa [mul_comm] using hj
    have hv := Submodule.exists_fun_fin_finrank_span_eq K (Set.range fun (j : ι) a => w a j)
    rw [hc, finrank_top, Module.finrank_fin_fun] at hv
    obtain ⟨v, hv, -, hi⟩ := hv
    choose i hvi using hv
    obtain rfl : (fun b a => w a (i b)) = v := funext hvi
    refine ⟨i, ?_⟩
    rw [pluckerCoordinate_eq_det, ← det_transpose, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
      ← linearIndependent_rows_iff_isUnit]
    exact hi

/-- The coordinates of a plane in a space of dimension four satisfy the Plücker relation. -/
theorem plucker_relation (w : Fin 2 → ι → K) (a b c d : ι) :
    pluckerCoordinate w ![a, b] * pluckerCoordinate w ![c, d] -
        pluckerCoordinate w ![a, c] * pluckerCoordinate w ![b, d] +
      pluckerCoordinate w ![a, d] * pluckerCoordinate w ![b, c] = 0 := by
  simp only [pluckerCoordinate_eq_det, det_fin_two, submatrix_apply, of_apply, id_eq, cons_val_zero,
    cons_val_one]
  ring

/-- The space spanned by `v, Λ v, …, Λᵏ⁻¹ v` for a diagonal matrix `Λ`. -/
theorem pluckerCoordinate_vandermonde (l v : ι → K) (i : Fin k → ι) :
    pluckerCoordinate (fun a j => l j ^ (a : ℕ) * v j) i =
      (∏ a, v (i a)) * ∏ a, ∏ b ∈ Ioi a, (l (i b) - l (i a)) := by
  rw [← det_vandermonde, ← det_mul_column]
  change (Matrix.of fun _ _ => _).det = _
  congr 1
  ext a b
  simp [mul_comm]

end Published3.PluckerCoordinateSanity
