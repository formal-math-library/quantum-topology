/-
The point of the vector spaces is the identity with a generator.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopPoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.LeftFree

/-!
# The point of the vector spaces

Central structures of the vector spaces on one tensor category are isomorphic, so the regular
bimodule category of the vector spaces is an invertible class from the point of the vector spaces
to their identity, free of rank one on both sides.

* `BraidedDualizability.RigidField.exists_pointLabel_vect_iso`: the class.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.RigidField

open Reading LevelOne AdjointOne TensBridge

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison P.complete B)

/-- The point of the vector spaces is the identity by a class with a right generator. -/
theorem exists_pointLabel_vect_iso :
    ∃ φ : pointLabel P C₀ (vectObj P C₀) ≅ 𝟙 (vectObj P C₀), HasRightGenerator P φ.hom := by
  let D := ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1
  let C := algBack (Objects.point (BrTensCat.vect k))
  obtain ⟨i⟩ := nonempty_vectStructureIso (T := (alg D).toTensorCat) (alg D).central
    (alg C).central
  let M : (⊤ : SubBrTens k).Two (X := (vectObj P C₀).val) (Y := (vectObj P C₀).val)
      ((oneLabels P).label C₀ (pointLabel P C₀ (vectObj P C₀)))
      ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))) :=
    ⟨centeredBack (C := C) (D := D) (i.source (centered (CenteredBimod.regular D))), trivial⟩
  have := isIso_twoMor_of_generators (P := P) (C₀ := C₀) (f := pointLabel P C₀ (vectObj P C₀))
    (g := 𝟙 (vectObj P C₀)) M (𝟙_ D.carrier) ?hl ?hr
  · exact ⟨asIso (twoMor P C₀ (f := pointLabel P C₀ (vectObj P C₀)) (g := 𝟙 (vectObj P C₀)) M),
      M, rfl, 𝟙_ D.carrier, @Functor.isEquivalence_of_iso _ _ _ _ _ _
        (leftUnitorNatIso D.carrier).symm CategoryTheory.Equivalence.refl.isEquivalence_functor⟩
  case hl =>
    change ((curriedTensor D.carrier).flip.obj (𝟙_ D.carrier)).IsEquivalence
    exact Functor.isEquivalence_of_iso (rightUnitorNatIso D.carrier).symm
  case hr =>
    change ((curriedTensor D.carrier).obj (𝟙_ D.carrier)).IsEquivalence
    exact Functor.isEquivalence_of_iso (leftUnitorNatIso D.carrier).symm

end BraidedDualizability.RigidField

end
