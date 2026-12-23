import Canon.Other.Proofs.Category.Center.MainTheorem.Proofs
import Canon.Other.Proofs.Category.Modular.AnomalyRoot
import Canon.Other.Proofs.Lemmas.Category.SquaredNorm

/-!
# The categorical part of the theorem of Turaev and Virelizier

By Müger's theorem the centre of a spherical fusion category `A` of non-zero dimension is modular,
`dim A` is a square root of its dimension and the central charge for this root is `1`.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- The centre of a spherical fusion category of non-zero dimension, with the inherited
structures, is modular, of central charge `1` for the root `dim A` of its dimension. -/
theorem exists_modular_center_centralCharge_one (k : Type w) [Field k] [IsAlgClosed k]
    (A : Type u) [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] [PivotalCategory A]
    [IsSpherical A] [IsFusionCategory k A] (hdim : globalDim k A ≠ 0) :
    ∃ (_ : IsFusionCategory k (DrinfeldCenter A)) (_ : Finite (SimpleClass (DrinfeldCenter A)))
      (R : RibbonCategory (DrinfeldCenter A)),
      letI := R
      (∀ X : DrinfeldCenter A,
          (RibbonCategory.pivotalIso X).hom.f = (PivotalCategory.pivotalIso X.1).hom) ∧
      ∃ (_ : IsModularCategory k (DrinfeldCenter A))
        (hroot : globalDim k A ^ 2 =
          @sphericalDim k _ (DrinfeldCenter A) _ _ _ _ _ _ RibbonCategory.pivotalCategory _
            RibbonCategory.isSpherical),
        anomalyRootOfDimRoot k (DrinfeldCenter A) (globalDim k A) hroot = 1 := by
  obtain ⟨-, -, -, -, hF, hfin, R, hpiv, -, hM, hglobal, -, hg⟩ :=
      quantumDouble_modular_proved k A hdim
  let _ := R
  let P : PivotalCategory (DrinfeldCenter A) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter A) := RibbonCategory.isSpherical
  have hroot : globalDim k A ^ 2 = sphericalDim k (DrinfeldCenter A) := by
    rw [← hglobal, sphericalDim_eq_globalDim]
  exact ⟨hF, hfin, R, hpiv, hM, hroot, by rw [anomalyRootOfDimRoot, hg, div_self hdim]⟩

end Canon
