import Canon.Other.Proofs.Lemmas.Knot.CirclePushOff
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Knot.SphereBand
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Canon.Other.Proofs.QuantumInvariant.WRT.LinkInManifold

/-!
# Diagrams of links in manifolds: examples

A projection presents its blackboard link in the three-sphere, and one flat circle marked for
surgery presents the product of the circle and the sphere with the empty link.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.LinkPresentationExamples

open LinkDiagram

/-- A projection without marked components presents its blackboard link in the three-sphere. -/
theorem threeSphere_isLinkPresentedBy {D : LinkDiagram} {F : Link} (hF : F.IsGeneric)
    {strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ}
    (hv : D.IsProjectionVia F strand) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1) :
    orientedSphereThree.IsLinkPresentedBy (F.blackboard hF.immersed).sphereBand D ∅ := by
  have h0 : (F.sublink ((∅ : Finset D.Component).map e.toEmbedding)).numComponents = 0 := by
    simp [Link.sublink]
  exact ⟨F, hF, strand, e, hv, he, fun _ _ => 0, id, fun _ _ => toSphereThree 0,
    ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero h0 _,
      fun i => absurd i.isLt (by omega)⟩,
    Link.isSurgeryGluing_id_of_numComponents_eq_zero h0 _ _, _, .refl _,
    (e.symm.trans (Equiv.subtypeUnivEquiv fun i => Finset.notMem_empty i).symm),
    fun j t => by
      show tangentMap (𝓡 3) (𝓡 3) toSphereThree ⟨F.curve j t,
          (F.blackboard hF.immersed).framing j t⟩ =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree
          ⟨F.curve (e (e.symm j)) t, (F.blackboard hF.immersed).framing (e (e.symm j)) t⟩
      exact congrArg
        (fun i : Fin F.numComponents => tangentMap (𝓡 3) (𝓡 3) toSphereThree
          ⟨F.curve i t, (F.blackboard hF.immersed).framing i t⟩) (e.apply_symm_apply j).symm⟩

theorem isEmpty_circles_slots (n : ℕ) :
    IsEmpty {S // S ∈ Finset.univ.image (circles n).componentSlots} :=
  ⟨fun S => by obtain ⟨x, -, -⟩ := Finset.mem_image.1 S.2; exact x.1.elim0⟩

/-- The components of the crossingless circles. -/
def circlesEquiv (n : ℕ) : (circles n).Component ≃ Fin (Link.unlink n).numComponents :=
  haveI := isEmpty_circles_slots n
  Equiv.emptySum _ _

/-- Surgery with a marked component: one flat circle presents the product of the circle and the
sphere with the empty link. -/
theorem circleTimesSphere_isLinkPresentedBy :
    CircleSurgery.circleTimesSphereManifold.IsLinkPresentedBy (.emptyLink (𝓡 3) _) (circles 1)
      Finset.univ := by
  have hP := KnotExample.circles_isProjectionOf_unlink 1
  obtain ⟨hF, strand, hv⟩ := hP
  let e := circlesEquiv 1
  set T := (Finset.univ : Finset (circles 1).Component).map e.toEmbedding with hT
  have hcard : T.card = 1 := by
    rw [hT, Finset.card_map, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]; rfl
  have hsub : Subsingleton (Fin T.card) := by rw [hcard]; infer_instance
  let z : Fin (Link.unlink 1).numComponents := ⟨0, Nat.zero_lt_one⟩
  have hcurve : ∀ i : Fin T.card, ((Link.unlink 1).sublink T).curve i = (Link.unlink 1).curve z :=
    fun i => congrArg (Link.unlink 1).curve (Subsingleton.elim (α := Fin 1) _ _)
  have himage : ((Link.unlink 1).sublink T).sphereImage = (Link.unlink 1).sphereImage := by
    have h : ((Link.unlink 1).sublink T).image = (Link.unlink 1).image := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) (Set.iUnion_subset fun i => ?_)
      · exact Set.subset_iUnion (fun i => Set.range ((Link.unlink 1).curve i)) _
      · have h0 : 0 < T.card := by omega
        rw [Subsingleton.elim (α := Fin 1) i z, ← hcurve ⟨0, h0⟩]
        exact Set.subset_iUnion (fun i => Set.range (((Link.unlink 1).sublink T).curve i)) ⟨0, h0⟩
    rw [Link.sphereImage, h, Link.sphereImage]
  have ht := CircleSurgery.isOpenTubeFamily_circleTube 0
  have hg := CircleSurgery.isSurgeryGluing_flat
  have tubes : ((Link.unlink 1).sublink T).IsOpenTubeFamily fun _ => CircleSurgery.circleTube 0 :=
    { smooth := fun _ => ht.smooth z
      periodic := fun _ => ht.periodic z
      deriv_bijective := fun _ => ht.deriv_bijective z
      eq_imp := fun i j p q h =>
        ⟨Subsingleton.elim (α := Fin T.card) i j, (ht.eq_imp z z p q h).2⟩
      core := fun i t => by rw [hcurve i]; exact ht.core z t }
  refine
    ⟨Link.unlink 1, hF, strand, e, hv, fun v => v.1.elim0, fun _ => CircleSurgery.circleTube 0,
      CircleSurgery.flatExterior, fun _ => CircleSurgery.stereoProd 1, ⟨tubes, fun i => ?_⟩,
      ?_, _, .refl _,
      (haveI : IsEmpty {i : (circles 1).Component // i ∉ Finset.univ} :=
          ⟨fun i => i.2 (Finset.mem_univ _)⟩;
        Equiv.equivOfIsEmpty (Fin 0) _), fun j => j.elim0⟩
  · show ∃ h : AreDisjointLoops (((Link.unlink 1).sublink T).curve i)
        (fun t => CircleSurgery.circleTube 0 (t, 1)), linkingNumber h =
          ((Link.unlink 1).blackboard hF.immersed).framingNumber (T.orderEmbOfFin rfl i)
    rw [LinkDiagram.IsProjectionOf.framingNumber_blackboard_eq_writhe (D := circles 1)
      ⟨hF, strand, hv⟩ rfl]
    have h := CircleSurgery.linkingNumber_circleTube (f := 0) (Or.inl rfl)
    rw [← CircleSurgery.curve_unlink_one, ← show ((Link.unlink 1).sublink T).curve i = _ from
      hcurve i] at h
    exact h
  · exact
      { tubes := tubes
        exterior_localDiffeomorph := fun q hq =>
          hg.exterior_localDiffeomorph q (himage ▸ hq)
        exterior_injective := himage ▸ hg.exterior_injective
        exterior_oriented := fun x hx => hg.exterior_oriented x fun h => hx (by
          have := congrArg (fun A => toSphereThree x ∈ A) himage
          simp only [Link.sphereImage, toSphereThree_injective.mem_set_image] at this
          exact this ▸ h)
        solid_localDiffeomorph := fun _ => hg.solid_localDiffeomorph z
        solid_periodic := fun _ => hg.solid_periodic z
        gluing := fun _ => hg.gluing z
        core_eq_imp := fun i j s t h =>
          ⟨Subsingleton.elim (α := Fin T.card) i j, (hg.core_eq_imp z z s t h).2⟩
        core_notMem := fun _ t => himage ▸ hg.core_notMem z t
        cover := fun x => by
          rcases hg.cover x with h | ⟨i, t, h⟩
          · exact .inl (himage ▸ h)
          · exact .inr ⟨⟨0, by show 0 < T.card; omega⟩, t, h⟩ }

end Canon.LinkPresentationExamples

end
