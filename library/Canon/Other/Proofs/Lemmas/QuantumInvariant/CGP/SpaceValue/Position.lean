import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sphere
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Graphs in space under diffeomorphisms of the sphere

Graphs that an orientation-preserving diffeomorphism of the sphere carries onto one another are
isotopic in space, and so are graphs seen as one picture through two such diffeomorphisms.

## Main results

* `Canon.SpaceRibbonGraph.isIsotopic_of_isCarriedBy_sphere`
* `Canon.SpaceRibbonGraph.isIsotopic_of_map_sphere_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- Graphs of space that an orientation-preserving diffeomorphism of the sphere carries onto one
another are isotopic. -/
theorem isIsotopic_of_isCarriedBy_sphere {G G' : SpaceRibbonGraph r}
    (h : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (ho : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) h)
    (hc : EmbeddedRibbonGraph.IsCarriedBy h G.inSphere G'.inSphere) : G.IsIsotopic G' := by
  have hs : EmbeddedRibbonGraph.IsCarriedBy toSphereThree G.1 G.inSphere :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨ψ, hψ, -⟩ := EmbeddedRibbonGraph.exists_ambientIsotopy_isCarriedBy h ho
    (hs.trans contMDiff_toSphereThree h.contMDiff
      (fun y => (h.mfderivToContinuousLinearEquiv (by simp) y).injective) hc)
  exact isIsotopic_of_isCarriedBy_motion ψ hψ

open Skein in
/-- Graphs of space that orientation-preserving diffeomorphisms of the sphere show as one picture
are isotopic. -/
theorem isIsotopic_of_map_sphere_eq {G G' : SpaceRibbonGraph r}
    {D D' : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D)
    (hD' : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D')
    (e : ((RibbonPicture.ofGraph G.1).map (D ∘ toSphereThree) :
        RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) (𝓡 3)
          SphereThree) = (RibbonPicture.ofGraph G'.1).map (D' ∘ toSphereThree)) :
    G.IsIsotopic G' := by
  have hd : ∀ E : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree, MDifferentiable (𝓡 3) (𝓡 3) E :=
    fun E => E.mdifferentiable (by simp)
  have ht : MDifferentiable (𝓡 3) (𝓡 3) toSphereThree :=
    contMDiff_toSphereThree.mdifferentiable (by simp)
  set h := D.trans D'.symm
  have himm : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) h y) := fun y =>
    (h.mfderivToContinuousLinearEquiv (by simp) y).injective
  have hc : EmbeddedRibbonGraph.IsCarriedBy h G.inSphere G'.inSphere := by
    have h₁ : EmbeddedRibbonGraph.IsCarriedBy h G.inSphere
        (G.inSphere.map h.contMDiff h.injective himm) :=
      .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl
    have hid : ∀ (y : SphereThree) (w : EuclideanSpace ℝ (Fin 3)),
        (differential (𝓡 3) (𝓡 3) id y w : EuclideanSpace ℝ (Fin 3)) = w := fun y w => by
      rw [differential, mfderiv_id]
      rfl
    refine h₁.trans (g := id) h.contMDiff contMDiff_id
      (fun y a b hab => (hid y a).symm.trans (hab.trans (hid y b)))
      (EmbeddedRibbonGraph.isCarriedBy_id_of_ofGraph_eq ?_)
    rw [inSphere, inSphere, EmbeddedRibbonGraph.ofGraph_map, EmbeddedRibbonGraph.ofGraph_map,
      EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.map_map _ ht (hd h)]
    have e' := congrArg (RibbonPicture.map (I := 𝓡 3) (J := 𝓡 3) D'.symm) e
    rw [RibbonPicture.map_map _ ((hd D).comp ht) (hd D'.symm),
      RibbonPicture.map_map _ ((hd D').comp ht) (hd D'.symm)] at e'
    refine e'.trans (congrArg (fun k => RibbonPicture.map k _) (funext fun z => ?_))
    exact D'.symm_apply_apply _
  exact isIsotopic_of_isCarriedBy_sphere h
    (hD'.symm_diffeomorph.comp hD (hd D'.symm) (hd D)) hc

end Canon.SpaceRibbonGraph

end
