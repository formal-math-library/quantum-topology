/-
The Crane–Yetter invariant of a premodular category is one number.
-/
import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Bridge.Proofs.CraneYetter.TriangulationIndependence
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Bridge.Proofs.StateSum.FourManifold.VertexLinks
import Canon.HandleCalculus.CraneYetterInvariant
import Canon.Lemmas.Triangulation.FundamentalOrientation
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality

/-!
# One value of the Crane–Yetter invariant

A closed oriented smooth four-manifold has triangulations of class `C¹`, each has a state sum of
a premodular category, and all of these state sums are one number. So the Crane–Yetter invariant
of the manifold exists and is unique, also for a category with transparent simple objects.

## Main results

* `HandleCalculus.Inclusion.exists_forall_isStateSum_iff`: the one state sum of all triangulations.
* `HandleCalculus.Inclusion.exists_forall_isCraneYetterInvariant_iff`: the one invariant.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe w v u

namespace HandleCalculus.Inclusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- All triangulations of class `C¹` of a closed oriented four-manifold have state sums for a
premodular category, and they are one number. -/
theorem exists_forall_isStateSum_iff (hC : TensorCat.IsPremodular k θ)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    (o : Manifold.Orientation (𝓡 4) W) :
    (∃ T : TriangulationB W, T.IsOfClass (𝓡 4) 1) ∧
      ∃ z : k, ∀ T : TriangulationB W, T.IsOfClass (𝓡 4) 1 →
        ∀ z' : k, CraneYetter.IsStateSum k θ W o T z' ↔ z' = z := by
  classical
  refine ⟨TriangulationB.exists_isOfClass_one, ?_⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have : TensorCat.IsFusion k C := hC.1
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨R, rfl⟩ := CraneYetter.Bridge.exists_rigidCategory
    (TensorCat.IsMultitensor.rigid (k := k) (C := C))
  have : Canon.IsFusionCategory k C := TensorCat.IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (TensorCat.IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := TensorCat.toOtherRibbonCategory θ hC.2
  have : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have : Nonempty (Canon.SimpleClass C) := ⟨Canon.unitClass k C⟩
  have hfund {T : TriangulationB W} {oT : T.Orientation 4} :
      oT.IsFundamental o ↔ Manifold.IsFundamentalCycle o oT.singularChain :=
    oT.isFundamentalCycle_singularChain_iff.symm
  obtain ⟨T₀, hT₀⟩ := (TriangulationB.exists_isOfClass_one :
    ∃ T : TriangulationB W, T.IsOfClass (𝓡 4) 1)
  have hM₀ := hT₀.isCombinatorialFourManifold hdim
  obtain ⟨o₀, ho₀⟩ := hT₀.exists_orientation_isFundamental o hdim
  refine ⟨Canon.craneYetterInvariant k C
    (CraneYetter.Bridge.combinatorialFourManifold T₀ hM₀ o₀), fun T hT z' => ?_⟩
  have hM := hT.isCombinatorialFourManifold hdim
  have key : ∀ oT : T.Orientation 4, oT.IsFundamental o →
      Canon.craneYetterInvariant k C (CraneYetter.Bridge.combinatorialFourManifold T hM oT) =
        Canon.craneYetterInvariant k C
          (CraneYetter.Bridge.combinatorialFourManifold T₀ hM₀ o₀) := fun oT hoT =>
    CraneYetter.Bridge.craneYetterSum_eq_of_isFundamental
      (Canon.isCompleteSimpleFamily_rep k) (NeZero.ne (Canon.sphericalDim k C)) hT hT₀ hM hM₀
      hoT ho₀ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨oT, hoT, rfl⟩ := CraneYetter.Bridge.exists_eq_craneYetterInvariant hC.2 hM h
    exact key oT (hfund.2 hoT)
  · obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o hdim
    rw [h, ← key oT hoT]
    exact CraneYetter.Bridge.isStateSum_craneYetterInvariant hM hC oT (hfund.1 hoT)

/-- The Crane–Yetter invariant of a closed oriented smooth four-manifold, for any premodular
category, is one number. -/
theorem exists_forall_isCraneYetterInvariant_iff (hC : TensorCat.IsPremodular k θ)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    (o : Manifold.Orientation (𝓡 4) W) :
    ∃ z : k, ∀ z' : k, IsCraneYetterInvariant k θ W o z' ↔ z' = z := by
  obtain ⟨⟨T₀, hT₀⟩, s, hs⟩ := exists_forall_isStateSum_iff θ hC W o
  refine ⟨s * TensorCat.premodularDim k θ ^ (1 - AlgebraicTopology.eulerCharacteristic W),
    fun z' => ⟨?_, fun h => ⟨T₀, s, hT₀, (hs T₀ hT₀ s).2 rfl, h⟩⟩⟩
  rintro ⟨T, t, hT, ht, rfl⟩
  rw [(hs T hT t).1 ht]

end HandleCalculus.Inclusion
