import Canon.RepresentationTheory.Soergel.BottSamelson


namespace BottSamelsonWidening.BimoduleBs

open Module

def realA1Int : (CoxeterMatrix.A 1).Realization ℤ ℤ where
  coroot _ := 2
  root _ := LinearMap.id
  root_coroot _ := rfl
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ involutive_preReflection (x := (2 : ℤ)) (f := LinearMap.id) rfl v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

theorem widening_witness :
    (1 : realA1Int.BottSamelson (CoxeterMatrix.A 1).toCoxeterSystem [0]) ∈
        realA1Int.bottSamelsonGrading (CoxeterMatrix.A 1).toCoxeterSystem [0] (-1) ∧
      Ideal.Quotient.mk (realA1Int.bottSamelsonIdeal (CoxeterMatrix.A 1).toCoxeterSystem [0])
          (PiTensorProduct.tprod ℤ
            ![SymmetricAlgebra.ι ℤ (Dual ℤ ℤ) (realA1Int.root 0), 1]) ∈
        realA1Int.bottSamelsonGrading (CoxeterMatrix.A 1).toCoxeterSystem [0] 1 ∧
      ¬ IsField ℤ := by
  have h1 : (1 : SymmetricAlgebra ℤ (Dual ℤ ℤ)) ∈
      LinearMap.range (SymmetricAlgebra.ι ℤ (Dual ℤ ℤ)) ^ 0 := by
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  have hα : SymmetricAlgebra.ι ℤ (Dual ℤ ℤ) (realA1Int.root 0) ∈
      LinearMap.range (SymmetricAlgebra.ι ℤ (Dual ℤ ℤ)) ^ 1 := by
    rw [pow_one]; exact LinearMap.mem_range_self _ _
  refine ⟨?_, ?_, Int.not_isField⟩
  · refine AddSubgroup.subset_closure ⟨1, 0, fun _ ↦ h1, by simp, ?_⟩
    exact (map_one (Ideal.Quotient.mk _)).symm
  · refine AddSubgroup.subset_closure ⟨_, ![1, 0], ?_,
      (by simp [Fin.sum_univ_two] : (2 : ℤ) * ∑ j : Fin 2, ((![1, 0] : Fin 2 → ℕ) j : ℤ) -
        ((1 : ℕ) : ℤ) = 1), rfl⟩
    show ∀ j : Fin 2, _
    exact Fin.forall_fin_two.mpr ⟨hα, h1⟩

def realA1Mod2 : (CoxeterMatrix.A 1).Realization (ZMod 2) (ZMod 2) where
  coroot _ := 1
  root _ := 0
  root_coroot _ := by decide
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦
      involutive_preReflection (x := (1 : ZMod 2)) (f := 0) (by decide) v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

theorem widening_witness_faithful :
    (1 : realA1Mod2.BottSamelson (CoxeterMatrix.A 1).toCoxeterSystem [0]) ∈
        realA1Mod2.bottSamelsonGrading (CoxeterMatrix.A 1).toCoxeterSystem [0] (-1) ∧
      ¬ realA1Mod2.IsFaithful (CoxeterMatrix.A 1).toCoxeterSystem := by
  have h1 : (1 : SymmetricAlgebra (ZMod 2) (Dual (ZMod 2) (ZMod 2))) ∈
      LinearMap.range (SymmetricAlgebra.ι (ZMod 2) (Dual (ZMod 2) (ZMod 2))) ^ 0 := by
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  refine ⟨AddSubgroup.subset_closure ⟨1, 0, fun _ ↦ h1, by simp, ?_⟩, ?_⟩
  · exact (map_one (Ideal.Quotient.mk _)).symm
  · intro hf
    have hrep : realA1Mod2.representation (CoxeterMatrix.A 1).toCoxeterSystem
        ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) =
          realA1Mod2.representation (CoxeterMatrix.A 1).toCoxeterSystem 1 := by
      rw [CoxeterMatrix.Realization.representation_simple, map_one]
      exact LinearMap.ext fun v ↦ by simp [preReflection_apply, realA1Mod2]
    have hl := congrArg (CoxeterMatrix.A 1).toCoxeterSystem.length (hf hrep)
    rw [CoxeterSystem.length_simple, CoxeterSystem.length_one] at hl
    exact one_ne_zero hl

end BottSamelsonWidening.BimoduleBs
