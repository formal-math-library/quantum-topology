import Canon.Lemmas.NgDGA.HomologyGrading
import Canon.Published2.KnotDGA.GeneratorMatrix
import Canon.Published3.KnotContact.Augmentation
import Mathlib.Algebra.DirectSum.Internal

/-!
# Tests of the matrices of generators of the knot DGA

The algebra is graded, the differential of the knot DGA is given by Ng's equations between the
matrices, and on two strands the entries have the values that the sources print.
-/

namespace Published2.KnotDGA.GeneratorMatrixSanity

open KnotContact Matrix Published3.KnotContact

section Grading

variable (R : Type*) [CommRing R] (ι : Type*)

/-- The algebra of the knot DGA is the direct sum of its parts of one degree. -/
theorem isInternal_grading : DirectSum.IsInternal (grading R ι) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ NgDGA.iSup_homog
  refine iSupIndep_def.2 fun k => Submodule.disjoint_def.2 fun p hp hq => ?_
  have h : ⨆ j, ⨆ _ : j ≠ k, grading R ι j ≤ LinearMap.ker (NgDGA.degreePart Generator.degree k) :=
    iSup₂_le fun j hj x hx => (NgDGA.degreePart_of_mem_homog hx k).trans (if_neg hj)
  rw [← LinearMap.mem_ker.1 (h hq), NgDGA.degreePart_of_mem_homog hp, if_pos rfl]

/-- Degrees add up in products. -/
theorem gradedMonoid_grading : SetLike.GradedMonoid (grading R ι) where
  one_mem := NgDGA.one_mem_homog
  mul_mem _ _ _ _ := NgDGA.mul_mem_homog

/-- The generators have their degrees and no others. -/
theorem ι_mem_grading [Nontrivial R] (g : Generator ι) (k : ℕ) :
    FreeAlgebra.ι R g ∈ grading R ι k ↔ g.degree = k := by
  refine ⟨fun h => ?_, fun h => h ▸ NgDGA.ι_mem_homog _ g⟩
  have e := NgDGA.degreePart_of_mem_homog h g.degree
  rw [NgDGA.degreePart_of_mem_homog (NgDGA.ι_mem_homog _ g), if_pos rfl] at e
  by_contra hk
  rw [if_neg (Ne.symm hk)] at e
  exact FreeAlgebra.ι_ne_zero g e

end Grading

variable {R : Type*} [CommRing R] {n : ℕ} (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool))

/-- The diagonal matrix `Λ`. -/
noncomputable def longitude : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  diagonal fun i => algebraMap R _ (longitudeDiagonal n lam μ U V w i : R)

/-- The inverse of the matrix `Λ`. -/
noncomputable def longitudeInv : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) :=
  diagonal fun i => algebraMap R _ ((longitudeDiagonal n lam μ U V w i)⁻¹ : Rˣ)

/-- The entries of the matrices `B` and `B̂` on two strands. -/
theorem matrixB_two :
    let ε : FreeAlgebra ℤ (Generator (Fin 2)) →ₐ[ℤ] ℤ :=
      FreeAlgebra.lift ℤ fun | .b p => if p.1 = (0, 1) then 1 else 9 | _ => 5
    (matrixB 2 2 5).map ε = !![0, 1; -90, 0] ∧ (hatMatrixB 2 2 5).map ε = !![0, 5; -18, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [matrixB, hatMatrixB]

/-- The entries of the matrix `C` on two strands, on and above the diagonal and below it. -/
theorem generatorMatrix_two :
    let ε : FreeAlgebra ℤ (Generator (Fin 2)) →ₐ[ℤ] ℤ :=
      FreeAlgebra.lift ℤ fun | .c i j => if i ≤ j then 1 else 9 | _ => 5
    (generatorMatrix ℤ .c).map ε = !![1, 1; 9, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generatorMatrix]

/-- Both matrices of cords, as matrices over the whole algebra. -/
theorem map_ofCord_triangleMatrix (x y z : R) :
    (triangleMatrix x y z (FreeAlgebra.ι R) : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))).map
      ofCord = triangleMatrix x y z fun p => FreeAlgebra.ι R (Generator.a p) := by
  ext i j
  rcases eq_or_ne i j with h | h
  · simp [triangleMatrix, h]
  · simp only [triangleMatrix, h, ofCord, map_apply, dif_neg, not_false_eq_true, map_smul,
      FreeAlgebra.lift_ι_apply]

/-- The matrix `B` has the weights that it has in the differential of the knot DGA. -/
theorem matrixB_eq (μ V : R) : matrixB n μ V =
    triangleMatrix 1 (-(V * μ)) 0 fun p => FreeAlgebra.ι R (Generator.b p) := by
  ext i j
  rcases eq_or_ne i j with h | h <;> simp [matrixB, triangleMatrix, h]

/-- The matrix `B̂` has the weights that it has in the differential of the knot DGA. -/
theorem hatMatrixB_eq (μ U : R) : hatMatrixB n μ U =
    triangleMatrix U (-μ) 0 fun p => FreeAlgebra.ι R (Generator.b p) := by
  ext i j
  rcases eq_or_ne i j with h | h <;> simp [hatMatrixB, triangleMatrix, h]

/-- The differential of a matrix of generators `b` with any weights. -/
theorem differential_triangleMatrix (x y z : R) :
    (triangleMatrix x y 0 fun p => FreeAlgebra.ι R (Generator.b p)).map
        (differential n lam μ U V w) =
      (triangleMatrix x y z (FreeAlgebra.ι R)).map ofCord - longitude lam μ U V w *
        ((triangleMatrix x y z (FreeAlgebra.ι R)).map (braidAction R n w)).map ofCord *
          longitudeInv lam μ U V w := by
  ext i j
  simp only [longitude, longitudeInv, sub_apply, map_apply, mul_diagonal, diagonal_mul]
  rcases eq_or_ne i j with rfl | h
  · simp only [triangleMatrix, dite_true, map_zero, AlgHom.commutes]
    rw [← map_mul, ← map_mul, mul_right_comm, Units.mul_inv, one_mul, sub_self]
  · simp only [triangleMatrix, h, dif_neg, not_false_eq_true, map_smul]
    rw [show differential n lam μ U V w (FreeAlgebra.ι R (.b ⟨(i, j), h⟩)) = _ from
      NgDGA.signedDer_ι .., mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [← Algebra.commutes, ← mul_assoc, ← map_mul, mul_comm (_ : R), ← Algebra.smul_def,
      ← Units.val_mul, ofCord, FreeAlgebra.lift_ι_apply]
    rfl

/-- The differential of the generators `b`: `∂B = A - Λ φ(A) Λ⁻¹`. -/
theorem differential_matrixB : (matrixB n (μ : R) V).map (differential n lam μ U V w) =
    (cordMatrix n (μ : R) V).map ofCord - longitude lam μ U V w *
      ((cordMatrix n (μ : R) V).map (braidAction R n w)).map ofCord * longitudeInv lam μ U V w := by
  rw [matrixB_eq]
  exact differential_triangleMatrix ..

/-- The differential of the generators `b`: `∂B̂ = Â - Λ φ(Â) Λ⁻¹`. -/
theorem differential_hatMatrixB : (hatMatrixB n (μ : R) U).map (differential n lam μ U V w) =
    (hatCordMatrix n (μ : R) U).map ofCord - longitude lam μ U V w *
      ((hatCordMatrix n (μ : R) U).map (braidAction R n w)).map ofCord *
        longitudeInv lam μ U V w := by
  rw [hatMatrixB_eq]
  exact differential_triangleMatrix ..

/-- The differential of the generators `c`: `∂C = Â - Λ Φ^L A`. -/
theorem differential_matrixC :
    (generatorMatrix R (ι := Fin n) .c).map (differential n lam μ U V w) =
      (hatCordMatrix n (μ : R) U).map ofCord - longitude lam μ U V w *
        (leftMatrix R n w).map ofCord * (cordMatrix n (μ : R) V).map ofCord := by
  rw [hatCordMatrix, cordMatrix, map_ofCord_triangleMatrix, map_ofCord_triangleMatrix]
  exact Matrix.ext fun _ _ => NgDGA.signedDer_ι ..

/-- The differential of the generators `d`: `∂D = A - Â Φ^R Λ⁻¹`. -/
theorem differential_matrixD :
    (generatorMatrix R (ι := Fin n) .d).map (differential n lam μ U V w) =
      (cordMatrix n (μ : R) V).map ofCord - (hatCordMatrix n (μ : R) U).map ofCord *
        ((rightMatrix R n w).map ofCord * longitudeInv lam μ U V w) := by
  rw [hatCordMatrix, cordMatrix, map_ofCord_triangleMatrix, map_ofCord_triangleMatrix]
  exact Matrix.ext fun _ _ => NgDGA.signedDer_ι ..

/-- The differential of the generators `e`: `∂E = B̂ - C - Λ Φ^L D`. -/
theorem differential_matrixE :
    (generatorMatrix R (ι := Fin n) .e).map (differential n lam μ U V w) =
      hatMatrixB n (μ : R) U - generatorMatrix R .c - longitude lam μ U V w *
        (leftMatrix R n w).map ofCord * generatorMatrix R .d := by
  rw [hatMatrixB_eq]
  exact Matrix.ext fun _ _ => NgDGA.signedDer_ι ..

/-- The differential of the generators `f`: `∂F = B - D - C Φ^R Λ⁻¹`. -/
theorem differential_matrixF :
    (generatorMatrix R (ι := Fin n) .f).map (differential n lam μ U V w) =
      matrixB n (μ : R) V - generatorMatrix R .d - generatorMatrix R .c *
        ((rightMatrix R n w).map ofCord * longitudeInv lam μ U V w) := by
  rw [matrixB_eq]
  exact Matrix.ext fun _ _ => NgDGA.signedDer_ι ..

end Published2.KnotDGA.GeneratorMatrixSanity
