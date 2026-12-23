import Canon.Topology.Knot.Khovanov.BarNatan.Grading
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Preadditive.SingleObj

noncomputable section

open CategoryTheory

namespace QT.Witnesses.Topology.Knot.Khovanov.BarNatan.Grading

/-- The graded ring `ℤ[x]`, `deg x = 1`. -/
abbrev PolyRing : Type := AddMonoidAlgebra ℤ ℕ

/-- The polynomial degree, read in `ℤ`. -/
def natDeg : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ

/-- The degree-`d` part of `ℤ[x]` (`ℤ xᵈ` for `d ≥ 0`, zero for `d < 0`) as a subgroup. -/
def polyDeg (d : ℤ) : AddSubgroup PolyRing :=
  AddSubgroup.toIntSubmodule.symm (AddMonoidAlgebra.gradeBy ℤ natDeg d)

/-- The grading of `End(⋆) = ℤ[x]` by polynomial degree: the one-object graded category of the
graded ring `ℤ[x]`. -/
def polyHomGrading : HomGrading (SingleObj PolyRing) where
  homDeg _ _ d := polyDeg d
  iSupIndep_homDeg _ _ := (iSupIndep_map_orderIso_iff AddSubgroup.toIntSubmodule.symm).2
    (AddMonoidAlgebra.gradeBy.isInternal natDeg).submodule_iSupIndep
  iSup_homDeg _ _ := by
    simp only [polyDeg, ← OrderIso.map_iSup,
      (AddMonoidAlgebra.gradeBy.isInternal natDeg).submodule_iSup_eq_top, map_top]
  comp_mem {_ _ _ f g a b} hf hg := by
    rw [add_comm]
    exact (AddMonoidAlgebra.gradeBy.gradedMonoid (R := ℤ) natDeg).mul_mem hg hf
  id_mem _ := (AddMonoidAlgebra.gradeBy.gradedMonoid (R := ℤ) natDeg).one_mem

/-- Bar-Natan's upgrade of `ℤ[x]`'s graded Hom groups: the graded category with objects `⋆{m}`. -/
def polyGradedShiftCategory : GradedShiftCategory (FormalShift (SingleObj PolyRing)) :=
  polyHomGrading.upgrade

/-- The object `⋆{1}` of the upgrade: the one object of `ℤ[x]` shifted by `1`. -/
def polyFormalShift : FormalShift (SingleObj PolyRing) := ⟨SingleObj.star PolyRing, 1⟩

/-- `x = x¹` is of degree `1` in `End(⋆)`. -/
theorem x_mem_polyHomGrading :
    (AddMonoidAlgebra.single 1 1 : PolyRing) ∈
      polyHomGrading.homDeg (SingleObj.star _) (SingleObj.star _) 1 :=
  AddMonoidAlgebra.single_mem_gradeBy (R := ℤ) natDeg 1 1

/-- `x`, read in `Mor(⋆{0}, ⋆{2})` of the upgrade, has degree `3`. -/
theorem x_mem_polyGradedShiftCategory :
    (show (⟨SingleObj.star _, 0⟩ : FormalShift (SingleObj PolyRing)) ⟶ ⟨SingleObj.star _, 2⟩ from
      (AddMonoidAlgebra.single 1 1 : PolyRing)) ∈
      polyGradedShiftCategory.homDeg ⟨SingleObj.star _, 0⟩ ⟨SingleObj.star _, 2⟩ 3 :=
  AddMonoidAlgebra.single_mem_gradeBy (R := ℤ) natDeg 1 1

end QT.Witnesses.Topology.Knot.Khovanov.BarNatan.Grading
