import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity.Sanity


noncomputable section

open QuantumSl2 QuantumSl2.HalfLetter SlTwoRootOfUnity.Sanity

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity

theorem steinbergRep_rels ⦃x y⦄ (r : SmallRel (A7 ^ 2) 3 x y) :
    FreeAlgebra.lift F7 (genImage (weightE (A7 ^ 2) (2 : ℕ) 3) (weightF 3)
        (weightKHalf A7 (2 : ℕ) 3) (weightKHalf A7⁻¹ (2 : ℕ) 3)) x =
      FreeAlgebra.lift F7 (genImage (weightE (A7 ^ 2) (2 : ℕ) 3) (weightF 3)
        (weightKHalf A7 (2 : ℕ) 3) (weightKHalf A7⁻¹ (2 : ℕ) 3)) y := by
  cases r with
  | half r => cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
      FreeAlgebra.lift_ι_apply, genImage] <;> decide +kernel
  | _ =>
    simp only [map_pow, map_zero, map_one, FreeAlgebra.lift_ι_apply, genImage]
    decide +kernel

def steinbergRep :
    MatrixRep (A7 ^ 2) 3 (Fin (2 + 1)) (weightE (A7 ^ 2) (2 : ℕ) (2 + 1)) (weightF (2 + 1))
      (weightKHalf A7 (2 : ℕ) (2 + 1)) where
  toAlgHom := RingQuot.liftAlgHom F7 ⟨_, steinbergRep_rels⟩
  map_E := by simp [SmallUq.gen, genImage]
  map_F := by simp [SmallUq.gen, genImage]
  map_kHalf := by simp [SmallUq.gen, genImage]

end QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity
