import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.DoubledArc
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereUnknot
import Canon.Other.Proofs.QuantumInvariant.CGP.Extension

/-!
# The sphere with a coloured round circle framed towards its centre

The circle of `Canon.DoubledArc` is isotopic to the circle drawn by a minimum and a maximum, so
the diagram of that circle presents the three-sphere with the round circle and any compatible
class. With a typical colour the invariant is the modified dimension of the colour.

## Main results

* `Canon.DoubledArc.isExtendedCGPInvariant`
-/

noncomputable section

open Set CategoryTheory
open scoped Manifold ContDiff

namespace Canon.DoubledArc

open RibbonGraphExamples UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] (U : UnrolledWeightModule r)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coloured round circle in space. -/
def graph : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) E3 :=
  (circle.toRibbonGraph fun _ ↦ U).1

/-- The coloured round circle in the sphere. -/
def sphereGraph : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree :=
  (graph U).map contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective

/-- The round circle in the sphere, as points. -/
theorem curve_sphereGraph (i : Fin (sphereGraph U).numLoops) (t : ℝ) :
    (sphereGraph U).curve (.inl i) t = toSphereThree (curve t) :=
  congrArg (fun q : TangentBundle (𝓡 3) E3 => toSphereThree q.proj) (band_circle i t)

/-- The diagram of the drawn circle depicts the round one. -/
theorem depicts_circleDiagram :
    (circleDiagram U).Depicts SurgeryExamples.emptyLink (Equiv.refl (Fin 0)) (graph U) := by
  obtain ⟨-, G, G', ⟨eL, eE, eC, cL, cE, cC, hl, he, hc⟩, hiso, hdraw⟩ :=
    RibbonGraphExamples.depicts_circleDiagram U
  let A : ℝ → ClosedEmbeddedRibbonGraph (Fin 0 ⊕ UnrolledWeightModule r)
      (GraphCoupon 0 (CouponColour (UnrolledWeightModule r))) (𝓡 3) E3 := fun s ↦
    (⟨1, fun _ t ↦ family (s, t), isFramedLinkBand_family s⟩ :
      FramedLink (𝓡 3) E3).toRibbonGraph fun _ ↦ Sum.inr U
  refine ⟨rfl, A 0, G', ⟨Equiv.emptySum (Fin 0) (Fin 1), Equiv.refl _, Equiv.refl _, ?_,
    fun i ↦ i.elim0, fun c ↦ c.elim0, ?_, fun i ↦ i.elim0, fun c ↦ c.elim0⟩,
    .trans _ _ _ (.rel _ _ ?_) hiso, hdraw⟩
  · rintro (i | i)
    exacts [i.elim0, rfl]
  · rintro (i | i) t
    exacts [i.elim0, rfl]
  refine ⟨fun _ p ↦ family p, fun i ↦ Fin.elim0 i, fun c ↦ Fin.elim0 c,
    fun _ ↦ contMDiff_family, fun i ↦ Fin.elim0 i, fun c ↦ Fin.elim0 c,
    fun s ↦ ⟨A s, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun i ↦ Fin.elim0 i,
      fun c ↦ Fin.elim0 c, fun _ _ ↦ rfl, fun i ↦ Fin.elim0 i, fun c ↦ Fin.elim0 c⟩,
    fun _ _ ↦ rfl, fun i ↦ Fin.elim0 i, fun c ↦ Fin.elim0 c,
    (Equiv.emptySum (Fin 0) (Fin 1)).symm.trans eL, eE, eC,
    fun i ↦ cL (Sum.inr i), fun i ↦ Fin.elim0 i, fun c ↦ Fin.elim0 c,
    fun i t ↦ (hl (Sum.inr i) t).trans (family_one t).symm,
    fun i ↦ Fin.elim0 i, fun c ↦ Fin.elim0 c⟩

/-- The three-sphere with the round circle of a typical colour and a compatible class has the
invariant `d(α)`. -/
theorem isExtendedCGPInvariant (hr : ¬ 4 ∣ r) {α : ℂ} (hα : α ∈ typicalParameters r)
    (w : singularHomology 1 ↥(sphereGraph (highestWeightModule r α)).imageᶜ →+
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hX : (⟨GreatCircle.sphereManifold, sphereGraph (highestWeightModule r α), rfl, w⟩ :
      ColouredTriple r).IsCompatible) :
    (⟨GreatCircle.sphereManifold, sphereGraph (highestWeightModule r α), rfl, w⟩ :
      ColouredTriple r).IsExtendedCGPInvariant (modifiedDim r α) := by
  have hs : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hM : ConnectedSpace SphereThree := inferInstance
  have hproj : Projective (highestWeightModule r α) :=
    projective_of_iso_typical hα (Iso.refl _)
  refine ⟨hM, ⟨hX, fun x ↦ Or.inl ⟨.inl (0 : Fin 1), hproj, ?_⟩⟩, Or.inl ⟨hX, hr,
    circleDiagram (highestWeightModule r α), Fin.elim0, SurgeryExamples.emptyLink, Fin.elim0,
    modifiedDim r α, ?_⟩⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have hpres : (circleDiagram (highestWeightModule r α)).Presents
      (⟨GreatCircle.sphereManifold, sphereGraph (highestWeightModule r α), rfl, w⟩ :
        ColouredTriple r) Fin.elim0 SurgeryExamples.emptyLink :=
    ⟨Equiv.refl (Fin 0), graph _, fun i ↦ i.elim0, _root_.id, fun i ↦ i.elim0,
      depicts_circleDiagram _,
      ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero rfl _, fun i ↦ i.elim0⟩,
      Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _,
      EmbeddedRibbonGraph.IsCarriedBy.of_tangentMap_eq (Equiv.refl _) (Equiv.refl _)
        (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun i ↦ i.elim0) (fun c ↦ c.elim0),
      fun i ↦ i.elim0⟩
  have hp : SurgeryExamples.emptyLink.sigmaPos = 0 ∧ SurgeryExamples.emptyLink.sigmaNeg = 0 :=
    ⟨Nat.le_zero.1 ((sigPos_le_finrank _).trans
        (Module.finrank_zero_of_subsingleton (M := Fin 0 → ℝ)).le),
      Nat.le_zero.1 ((sigPos_le_finrank _).trans
        (Module.finrank_zero_of_subsingleton (M := Fin 0 → ℝ)).le)⟩
  refine ⟨hpres, ⟨⟨_, hpres⟩, Or.inr ⟨rfl, .inl (0 : Fin 1), hproj⟩⟩, ⟨fun i ↦ i.elim0,
    fun _ ↦ modifiedDim r α, fun c _ ↦ isProjectiveRenormalizedValue_circle hα c, ?_⟩,
    by simp [SpatialFramedLink.normalizedValue, hp.1, hp.2]⟩
  have : IsEmpty (Fin (circleDiagram (highestWeightModule r α)).numSurgery) := Fin.isEmpty'
  simp [Fintype.piFinset_of_isEmpty]

end Canon.DoubledArc

end
