/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Teichmuller.Bonahon.Pleated
import Canon.Hyperbolic.TeichmullerSpace.Sanity
import Canon.Lemmas.Hyperbolic.CompactVolume
import Canon.Lemmas.Hyperbolic.CuspCylinder
import Canon.Lemmas.Hyperbolic.HoroballIncomplete
import Canon.Lemmas.Hyperbolic.ThricePuncturedSphereCovering

/-!
# Tests for `CompleteTeichmullerSpace`

* A point of `T(S)` is the class of a complete structure, and two structures give the same point
  exactly when an isometry between them is isotopic to the identity.
* The hyperbolic plane, the sphere with three punctures, the cylinder with a cusp and the closed
  surfaces give points; a space of one point, and every compact simply connected space, gives none.
  The region above a horosphere, which is not complete, is isometric to no complete surface.
* On the cylinder, scaling gives another structure and the same point, while the exchange of the
  two ends, an isometry homotopic to the identity, gives another point: the classes are those of
  isotopy, not of isometry or of homotopy.
* A closed connected surface: a point of `T(S)` gives a point of the space
  `Hyperbolic.TeichmullerSpace S` of marked surfaces, marked by the identity.
-/

noncomputable section

open Hyperbolic Hyperbolic.ManifoldStructure Topology Filter
open scoped unitInterval

universe u

namespace CompleteTeichmullerSpace

variable {S : Type u} [TopologicalSpace S]

/-- Every point is the class of a complete hyperbolic structure. -/
theorem exists_mk (x : CompleteTeichmullerSpace S) : ∃ s hs, x = mk s hs :=
  x.inductionOn fun s => ⟨s.1, s.2, rfl⟩

/-- A complete structure and its image under an isometry isotopic to the identity give one
point: two metrics that differ by isotopy are identified. -/
theorem mk_eq_mk_of_isIsometry {s t : ManifoldStructure 2 S} (hs : CompleteSpace s.Metrized)
    (ht : CompleteSpace t.Metrized) {h : S ≃ₜ S} (hi : h.IsotopicB (Homeomorph.refl S))
    (hh : s.IsIsometry t h) : mk s hs = mk t ht :=
  Quot.sound ⟨h, hi, hh⟩

/-- Two complete structures give the same point exactly when an isometry between them is
isotopic to the identity: this relation is an equivalence. -/
theorem mk_eq_mk_iff {s t : ManifoldStructure 2 S} (hs : CompleteSpace s.Metrized)
    (ht : CompleteSpace t.Metrized) :
    mk s hs = mk t ht ↔ ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧ s.IsIsometry t h := by
  refine ⟨fun h => ?_, fun ⟨h, hi, hh⟩ => mk_eq_mk_of_isIsometry hs ht hi hh⟩
  let R := fun s t : {s : ManifoldStructure 2 S // CompleteSpace s.Metrized} =>
    ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧ s.1.IsIsometry t.1 h
  have hR : Equivalence R := by
    refine ⟨fun a => ⟨Homeomorph.refl S, ContinuousMap.HomotopicWith.refl _
      (Homeomorph.refl S).isHomeomorph, isIsometry_refl a.1⟩, ?_, ?_⟩
    · rintro a b ⟨h, ⟨F⟩, hh⟩
      refine ⟨h.symm, ⟨⟨⟨⟨fun p => F (σ p.1, h.symm p.2), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
        fun t => ?_⟩⟩, hh.symm⟩
      · change F (σ 0, h.symm x) = h.symm x
        rw [unitInterval.symm_zero]
        exact F.apply_one _
      · change F (σ 1, h.symm x) = x
        rw [unitInterval.symm_one]
        exact (F.apply_zero _).trans (h.apply_symm_apply x)
      · exact (F.prop' (σ t)).comp h.symm.isHomeomorph
    · rintro a b c ⟨h, ⟨F⟩, hh⟩ ⟨k, hk, hk'⟩
      have h1 : (h.trans k).IsotopicB k := by
        refine ⟨⟨⟨⟨fun p => k (F p), by fun_prop⟩, fun x => ?_, fun x => ?_⟩, fun t => ?_⟩⟩
        · exact congrArg k (F.apply_zero x)
        · exact congrArg k (F.apply_one x)
        · exact k.isHomeomorph.comp (F.prop' t)
      exact ⟨h.trans k, h1.trans hk, hh.trans hk'⟩
  exact hR.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- **Non-example.** The region above a horosphere, with the distance of its paths, is not
complete, and no complete structure on it is isometric to its own one. -/
theorem not_isIsometry_horoball
    {s : ManifoldStructure 2 {p : HalfSpaceModel 1 | 1 < p.height}} (hs : CompleteSpace s.Metrized)
    (h : {p : HalfSpaceModel 1 | 1 < p.height} ≃ₜ {p : HalfSpaceModel 1 | 1 < p.height}) :
    ¬ s.IsIsometry (Space.openStructure (d := 2)
      (isOpen_lt continuous_const HalfSpaceModel.continuous_height)) h :=
  fun hh => Space.not_completeSpace_openStructure_horoball 1
    ((IsIsometry.completeSpace_iff (n := 1) hh).1 hs)

/-- The points over the region above a horosphere come from complete structures. -/
theorem exists_mk_horoball
    (x : CompleteTeichmullerSpace {p : HalfSpaceModel 1 | 1 < p.height}) :
    ∃ s hs, x = mk s hs :=
  exists_mk x

/-- **Example.** The sphere with three punctures, the plane without `0` and `1`, is the quotient
of the hyperbolic plane by the level two group: a point of its Teichmüller space. -/
theorem nonempty_thricePuncturedSphere :
    Nonempty (CompleteTeichmullerSpace Surface.PointPush.twicePuncturedPlane) :=
  ⟨mk _ (completeSpace_ofCovering ThricePuncturedSphere.isIsometricCovering_proj)⟩

/-- **Example.** The hyperbolic plane is complete. -/
theorem nonempty_plane : Nonempty (CompleteTeichmullerSpace (Space 2)) :=
  ⟨mk _ (completeSpace_ofCovering (n := 1) (q := id)
    ⟨(Homeomorph.refl _).isCoveringMap, Function.surjective_id,
      fun _ _ h => ⟨IsometryEquiv.refl _, h, fun _ => rfl⟩⟩)⟩

/-- **Example.** A closed hyperbolic surface is complete. -/
theorem nonempty_closedSurface :
    Nonempty (CompleteTeichmullerSpace (QuotientManifold ClosedSurface.group)) :=
  ⟨mk _ ClosedSurface.manifoldStructure.completeSpace_of_compactSpace⟩

/-- A compact simply connected space, such as the sphere without punctures, has no point. -/
theorem isEmpty_of_simplyConnectedSpace [SimplyConnectedSpace S] [CompactSpace S] :
    IsEmpty (CompleteTeichmullerSpace S) :=
  ⟨fun x => by
    obtain ⟨s, -, -⟩ := exists_mk x
    exact s.not_compactSpace_of_simplyConnectedSpace ‹_›⟩

/-- A space of one point is not a surface: its Teichmüller space is empty. -/
theorem isEmpty_punit : IsEmpty (CompleteTeichmullerSpace PUnit.{1}) :=
  isEmpty_of_simplyConnectedSpace

/-- On the cylinder with a cusp, the scaled structure is another structure with the same class:
a scaling is isotopic to the identity. -/
theorem mk_eq_mk_scale :
    mk (ofCovering CuspCylinder.isIsometricCovering_proj) (completeSpace_ofCovering _) =
      mk (ofCovering (CuspCylinder.isIsometricCovering_proj.homeomorph_comp
        (CuspCylinder.scale 2 two_pos))) (completeSpace_ofCovering _) :=
  Quot.sound ⟨CuspCylinder.scale 2 two_pos, CuspCylinder.isotopicB_scale_refl two_pos,
    isIsometry_ofCovering CuspCylinder.isIsometricCovering_proj
      (CuspCylinder.isIsometricCovering_proj.homeomorph_comp _) fun _ => rfl⟩

/-- The two structures above differ: the relation is not equality of metrics. -/
theorem ofCovering_ne_ofCovering_scale :
    ofCovering CuspCylinder.isIsometricCovering_proj ≠
      ofCovering (CuspCylinder.isIsometricCovering_proj.homeomorph_comp
        (CuspCylinder.scale 2 two_pos)) :=
  fun h => CuspCylinder.not_isIsometry_refl_scale (by rw [← h]; exact isIsometry_refl _)

/-- The exchange of the two ends of the cylinder with a cusp gives another point, although the
exchange is an isometry homotopic to the identity: it is not isotopic to the identity. -/
theorem mk_ne_mk_invert :
    mk (ofCovering CuspCylinder.isIsometricCovering_proj) (completeSpace_ofCovering _) ≠
      mk (ofCovering (CuspCylinder.isIsometricCovering_proj.homeomorph_comp
        CuspCylinder.invert)) (completeSpace_ofCovering _) := fun h => by
  obtain ⟨k, hk, hk'⟩ := (mk_eq_mk_iff _ _).1 h
  exact CuspCylinder.not_isotopicB_of_isIsometry_invert hk' hk

/-- On a closed connected surface a point of `T(S)` gives a point of the Teichmüller space of
marked surfaces, with the identity for marking. -/
theorem exists_toTeichmullerSpace [CompactSpace S] (hS : IsClosedConnectedSurface S) :
    ∃ F : CompleteTeichmullerSpace S → Hyperbolic.TeichmullerSpace S, ∀ s hs, F (mk s hs) =
      Hyperbolic.TeichmullerSpace.mk hS
        { carrier := S
          hyperbolic := s
          marking := ContinuousMap.id S
          exists_homotopyInverse := ⟨ContinuousMap.id S, .refl _, .refl _⟩ } := by
  refine ⟨Quot.lift (fun s => Hyperbolic.TeichmullerSpace.mk hS
    { carrier := S
      hyperbolic := s.1
      marking := ContinuousMap.id S
      exists_homotopyInverse := ⟨ContinuousMap.id S, .refl _, .refl _⟩ }) ?_, fun s hs => rfl⟩
  rintro a b ⟨h, ⟨F⟩, hh⟩
  exact Quot.sound ⟨h, hh, ⟨F.toHomotopy⟩⟩

end CompleteTeichmullerSpace

end
