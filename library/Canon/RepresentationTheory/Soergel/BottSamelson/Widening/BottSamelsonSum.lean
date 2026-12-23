import Canon.RepresentationTheory.Soergel.BottSamelson


namespace BottSamelsonWidening.BottSamelsonSum

open Module

def infDihedral : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by simp

def realInfDihedral : infDihedral.Realization ℤ (Fin 2 → ℤ) where
  coroot s := Pi.single s 1
  root s := 2 • LinearMap.proj s - 2 • LinearMap.proj (s + 1)
  root_coroot s := by fin_cases s <;> simp
  isLiftable i i' := by
    by_cases hii : i = i'
    · subst hii
      rw [infDihedral.diagonal, pow_one]
      refine LinearMap.ext fun v ↦ involutive_preReflection ?_ v
      fin_cases i <;> simp
    · rw [show infDihedral i i' = 0 from if_neg hii, pow_zero]
  twoColorQuantum_eq_zero s t hst hM := (hM (if_neg hst)).elim

def sumInfDihedral : realInfDihedral.BottSamelsonSum infDihedral.toCoxeterSystem where
  ι := Bool
  word b := if b then [0, 1] else [1, 0, 1]
  shift b := if b then 1 else 0

theorem widening_witness :
    Fintype.card sumInfDihedral.ι = 2 ∧
      (1 : sumInfDihedral.Carrier) ∈ sumInfDihedral.grading (-3) ∧
      ∀ (n : ℕ) (e : Fin 2 ≃ Fin n), (CoxeterMatrix.A n).reindex e.symm ≠ infDihedral := by
  have h1 : (1 : SymmetricAlgebra ℤ (Dual ℤ (Fin 2 → ℤ))) ∈
      LinearMap.range (SymmetricAlgebra.ι ℤ (Dual ℤ (Fin 2 → ℤ))) ^ 0 := by
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  have hw (w : List (Fin 2)) (i : ℤ) (hi : i = -(w.length : ℤ)) :
      (1 : realInfDihedral.BottSamelson infDihedral.toCoxeterSystem w) ∈
        realInfDihedral.bottSamelsonGrading infDihedral.toCoxeterSystem w i :=
    AddSubgroup.subset_closure
      ⟨1, 0, fun _ ↦ h1, by simp [hi], (map_one (Ideal.Quotient.mk _)).symm⟩
  refine ⟨rfl, ?_, ?_⟩
  · rw [CoxeterMatrix.Realization.BottSamelsonSum.grading, AddSubgroup.mem_pi]
    intro a _
    cases a
    · exact hw [1, 0, 1] _ (by decide)
    · exact hw [0, 1] _ (by decide)
  · intro n e h
    have h01 := congrArg (fun N : CoxeterMatrix (Fin 2) ↦ N 0 1) h
    simp only [CoxeterMatrix.reindex_apply, Equiv.symm_symm] at h01
    have hA : CoxeterMatrix.A n (e 0) (e 1) ≠ 0 := by
      show (if e 0 = e 1 then 1 else
        (if ((e 1 : Fin n) : ℕ) + 1 = e 0 ∨ ((e 0 : Fin n) : ℕ) + 1 = e 1 then 3 else 2)) ≠ 0
      split_ifs <;> decide
    exact hA (h01.trans (by decide))

end BottSamelsonWidening.BottSamelsonSum
