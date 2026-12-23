import Canon.Other.Proofs.LinkHomology.Soergel.StructureMaps
import Mathlib.Algebra.Homology.Single

/-!
# Rouquier complexes

The Rouquier complex of a word in the braid generators `σ_m^{±1}` is the tensor product over `R`
of the two-term complexes of its letters,

* `F(σ_m) = (B_m → R{-1})`, in cohomological degrees `0, 1`, by multiplication;
* `F(σ_m⁻¹) = (R{1} → B_m)`, in cohomological degrees `-1, 0`, by
  `1 ↦ x_m ⊗ 1 - 1 ⊗ x_{m+1}`.

Tensoring a complex with a two-term complex is written out as the cone of the natural map that
the latter induces, with the Koszul sign on the factor of odd degree.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.LinkHomology

open GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The complex `F(σ_m) ⊗_R X`: in degree `l` it is `(B_m ⊗_R X^l) ⊕ X^{l-1}{-1}`, with
differential `(a, b) ↦ (da, mult(a) - db)`.


-/
def tensorPositiveCrossing (m : Fin (n - 1)) (X : CochainComplex (GradedBimodule k n) ℤ) :
    CochainComplex (GradedBimodule k n) ℤ :=
  CochainComplex.of (fun l ↦ ((X.X l).soergelTensor m).prod ((X.X (l - 1)).shift (-1)))
    (fun l ↦ prodLift (fst _ _ ≫ soergelTensorMap m (X.d l (l + 1)))
      (fst _ _ ≫ soergelMul (X.X l) m ≫
          shiftMap (X.XIsoOfEq (add_sub_cancel_right l 1).symm).hom (-1) -
        snd _ _ ≫ shiftMap (X.d (l - 1) (l + 1 - 1)) (-1)))
    (fun l ↦ by
      have hB := (soergelTensorFunctor k n m).map_comp (X.d l (l + 1)) (X.d (l + 1) (l + 1 + 1))
      simp only [HomologicalComplex.d_comp_d, Functor.map_zero] at hB
      have hS : ∀ {a b c : ℤ}, shiftMap (X.d a b) (-1) ≫ shiftMap (X.d b c) (-1) = 0 := by
        intro a b c
        rw [← shiftMap_comp, X.d_comp_d, shiftMap_zero]
      refine prod_hom_ext ?_ ?_
      · simp only [Category.assoc, prodLift_fst, prodLift_fst_assoc, Limits.zero_comp]
        rw [show soergelTensorMap m (X.d l (l + 1)) ≫
          soergelTensorMap m (X.d (l + 1) (l + 1 + 1)) = 0 from hB.symm, Limits.comp_zero]
      · simp only [Category.assoc, prodLift_snd, Preadditive.comp_sub, prodLift_fst_assoc,
          prodLift_snd_assoc, Preadditive.sub_comp, hS, Limits.comp_zero, sub_zero,
          Limits.zero_comp]
        rw [← Category.assoc (soergelTensorMap m (X.d l (l + 1))), soergelMul_naturality,
          Category.assoc, ← Preadditive.comp_sub, ← Preadditive.comp_sub]
        suffices h : shiftMap (X.d l (l + 1)) (-1) ≫
            shiftMap (X.XIsoOfEq (add_sub_cancel_right (l + 1) 1).symm).hom (-1) -
              shiftMap (X.XIsoOfEq (add_sub_cancel_right l 1).symm).hom (-1) ≫
                shiftMap (X.d (l + 1 - 1) (l + 1 + 1 - 1)) (-1) = 0 by
          rw [h, Limits.comp_zero, Limits.comp_zero]
        rw [sub_eq_zero]
        rw [← shiftMap_comp, ← shiftMap_comp, HomologicalComplex.d_comp_XIsoOfEq_hom,
          HomologicalComplex.XIsoOfEq_hom_comp_d])

/-- The complex `F(σ_m⁻¹) ⊗_R X`: in degree `l` it is `X^{l+1}{1} ⊕ (B_m ⊗_R X^l)`, with
differential `(a, b) ↦ (-da, (x_m ⊗ a - 1 ⊗ x_{m+1} a) + db)`.


-/
def tensorNegativeCrossing (m : Fin (n - 1)) (X : CochainComplex (GradedBimodule k n) ℤ) :
    CochainComplex (GradedBimodule k n) ℤ :=
  CochainComplex.of (fun l ↦ ((X.X (l + 1)).shift 1).prod ((X.X l).soergelTensor m))
    (fun l ↦ prodLift (-(fst _ _ ≫ shiftMap (X.d (l + 1) (l + 1 + 1)) 1))
      (fst _ _ ≫ soergelUnitMap (X.X (l + 1)) m +
        snd _ _ ≫ soergelTensorMap m (X.d l (l + 1))))
    (fun l ↦ by
      have hB := (soergelTensorFunctor k n m).map_comp (X.d l (l + 1)) (X.d (l + 1) (l + 1 + 1))
      simp only [HomologicalComplex.d_comp_d, Functor.map_zero] at hB
      have hB' : soergelTensorMap m (X.d l (l + 1)) ≫
          soergelTensorMap m (X.d (l + 1) (l + 1 + 1)) = 0 := hB.symm
      have hS : ∀ {a b c : ℤ}, shiftMap (X.d a b) 1 ≫ shiftMap (X.d b c) 1 = 0 := by
        intro a b c
        rw [← shiftMap_comp, X.d_comp_d, shiftMap_zero]
      refine prod_hom_ext ?_ ?_
      · simp only [Category.assoc, prodLift_fst, prodLift_fst_assoc, Preadditive.comp_neg,
          Preadditive.neg_comp, hS, Limits.comp_zero, Limits.zero_comp, neg_zero]
      · simp only [Category.assoc, prodLift_snd, Preadditive.comp_add, prodLift_fst_assoc,
          prodLift_snd_assoc, Preadditive.neg_comp, Preadditive.add_comp, hB', Limits.comp_zero,
          add_zero, Limits.zero_comp, soergelUnitMap_naturality, neg_add_cancel])

variable (k) in
/-- The Rouquier complex of a braid word, a letter `(m, true)` standing for `σ_m` and
`(m, false)` for `σ_m⁻¹`: the tensor product over `R` of the complexes of the letters, taken
from the right, starting from `R` in degree zero.


-/
def rouquierComplex (w : BraidWord n) :
    CochainComplex (GradedBimodule k n) ℤ :=
  w.foldr
    (fun a X ↦ if a.2 then tensorPositiveCrossing a.1 X else tensorNegativeCrossing a.1 X)
    ((HomologicalComplex.single _ _ 0).obj (GradedBimodule.unit k n))

end Canon.LinkHomology
