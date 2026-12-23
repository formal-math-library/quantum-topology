import Canon.Bridge.Proofs.StateSum.ManifoldInvariant
import Canon.Bridge.Proofs.TensorCat.Center
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.TuraevVirelizier.Proofs

/-!
# The state sum of a spherical fusion category and the value of its centre

For a spherical fusion category of this library of non-zero dimension over an algebraically closed
field the theorem of Turaev and Virelizier of the other part of the library gives a ribbon structure on the
centre over the pivotal structure of the category for which the multiplicative value of a closed
oriented manifold is the only state sum invariant of that manifold.

## Main results

* `StateSum.exists_otherCenterValue_isManifoldInvariant_iff`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace StateSum

/-- The data of the theorem of Turaev and Virelizier in the other part of the library, read for a spherical
fusion category of this library: the centre is modular for a ribbon structure over the pivotal
structure of the category, `dim A` squares to its dimension, and the multiplicative value of a
closed oriented manifold is its only state sum invariant for `A`. -/
theorem exists_otherCenterValue_isManifoldInvariant_iff (k : Type w) [Field k] [IsAlgClosed k]
    (A : Type u) [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] [PivotalCategoryB A]
    [IsAdditiveSpherical k A] [TensorCat.IsFusion k A]
    (hdim : IsAdditiveSpherical.categoryDim k A ≠ 0) :
    ∃ (_ : Canon.IsFusionCategory k (Canon.DrinfeldCenter A))
      (_ : Finite (Canon.SimpleClass (Canon.DrinfeldCenter A)))
      (R : Canon.RibbonCategory (Canon.DrinfeldCenter A)),
      letI := R
      (∀ X : Canon.DrinfeldCenter A,
          (Canon.RibbonCategory.pivotalIso X).hom.f = (pivotalIso X.1).hom) ∧
      ∃ _ : Canon.IsModularCategory k (Canon.DrinfeldCenter A),
        TensorCat.IsModular k (TensorCat.otherTwist (Canon.DrinfeldCenter A)) ∧
        (∀ X : Canon.DrinfeldCenter A, Simple X → IsSimpleObject k X) ∧
        IsAdditiveSpherical.categoryDim k A ^ 2 =
          TensorCat.premodularDim k (TensorCat.otherTwist (Canon.DrinfeldCenter A)) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M),
          ∃ x : k,
            Canon.IsMultiplicativeReshetikhinTuraevValue k (Canon.DrinfeldCenter A)
              (IsAdditiveSpherical.categoryDim k A)
              { carrier := Manifold.OverEuclidean 3 M
                orientation := (Manifold.OverEuclidean.orientation 3 o).toOther } x ∧
            ∀ z : k, IsManifoldInvariant k A M o z ↔ z = x := by
  classical
  let P := PivotalCategoryB.toOther A
  have hSA := CategoryTheory.IsSpherical.toOther (C := A)
  have hFA := TensorCat.IsFusion.toOtherFusionCategory k A
  have hK : IsAdditiveSpherical.categoryDim k A = Canon.globalDim k A :=
    TensorCat.categoryDim_eq_otherGlobalDim k
  obtain ⟨hF, hfin, R, hpiv, hM, hroot, -, -, hall⟩ :=
    Canon.reshetikhinTuraev_center_eq_stateSum_proved k A (hK ▸ hdim)
  let _ := R
  have hTF := TensorCat.IsFusion.of_otherFusionCategory k (Canon.DrinfeldCenter A)
  have hmod := TensorCat.isModular_of_otherModular k (C := Canon.DrinfeldCenter A)
  refine ⟨hF, hfin, R, hpiv, hM, hmod,
    fun X hX => (isSimpleObject_iff_simple_of_isSemisimple k X).2 hX, ?_, ?_⟩
  · rw [hK, hroot, ← TensorCat.otherSphericalDim_eq k hmod.1.2 hmod.1]
    congr 1
  intro M _ _ _ _ _ _ _ o
  obtain ⟨⟨x, hx⟩, -, heq⟩ := hall
    { carrier := Manifold.OverEuclidean 3 M
      orientation := (Manifold.OverEuclidean.orientation 3 o).toOther }
  refine ⟨x, hK ▸ hx, ?_⟩
  have : Finite (Canon.SimpleClass A) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := A)
  have hfs := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := A)
  exact isManifoldInvariant_iff_eq_of_forall_other_stateSum (fun _ => rfl)
    (Canon.isCompleteSimpleFamily_rep k (C := A))
    (TensorCat.isFiniteSemisimpleSpherical_of_isFusion k fun X hX =>
      (isSimpleObject_iff_simple_of_isSemisimple k X).2 hX) hdim o
    fun n T e hT => heq x hx n T e hT

end StateSum
