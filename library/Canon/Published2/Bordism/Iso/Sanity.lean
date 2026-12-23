/-
Tests of the isomorphisms of bordisms.
-/
import Canon.Bordism.PositivePoint
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Published2.Bordism.BoundaryInclusion
import Canon.Published2.Bordism.Iso

/-!
# Tests of the isomorphisms of bordisms

The isomorphisms are the isomorphisms of the bordisms without orientation that preserve the
orientations. Isomorphic bordisms are the equivalent ones, isomorphisms form a groupoid and commute
with the inclusions of the ends. The twist of two points is not isomorphic to the identity cylinder,
and the identity of a sphere is no isomorphism to the sphere with the opposite orientation.
-/

namespace Published2.Bordism.IsoSanity

open scoped Manifold ContDiff
open Set Function BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- **Link.** The isomorphisms from `S` to `T` are the isomorphisms of the underlying bordisms
without orientation that preserve the orientations. -/
theorem range_forget (S T : BordismB M N) :
    range (fun p : Iso S T => CollarDiffeo.forget p) =
      {p | S.orientation.Preserves T.orientation p.toDiffeomorph} := by
  refine Subset.antisymm (range_subset_iff.2 CollarDiffeo.preserves) fun p hp => ?_
  exact ⟨⟨p.toDiffeomorph, hp, p.inCollar, p.outCollar⟩, rfl⟩

/-- **Property.** Two bordisms are isomorphic exactly when they are equivalent, that is, when they
represent the same morphism of the bordism category. -/
theorem nonempty_iso_iff (S T : BordismB M N) : Nonempty (Iso S T) ↔ S.Equiv T :=
  CollarDiffeo.nonempty_iff_equiv

/-- **Property.** An isomorphism is the identity on the two ends. -/
theorem iso_boundaryInclusion (p : Iso S T) (x : M.carrier ⊕ N.carrier) :
    CollarDiffeo.toDiffeomorph p (boundaryInclusion S x) = boundaryInclusion T x := by
  obtain ⟨ε, hε, hin⟩ := CollarDiffeo.inCollar p
  obtain ⟨δ, hδ, hout⟩ := CollarDiffeo.outCollar p
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rcases x with x | y
  · exact hin (Manifold.halfLineMk 0, x) (h0.trans_lt hε)
  · exact hout (Manifold.halfLineMk 0, y) (h0.trans_lt hδ)

/-- **Property.** Isomorphisms compose and have inverses. -/
theorem exists_iso_inverse (p : Iso S T) : ∃ q : Iso T S,
    CollarDiffeo.trans p q = CollarDiffeo.refl S ∧ CollarDiffeo.trans q p = CollarDiffeo.refl T :=
  ⟨CollarDiffeo.symm p, CollarDiffeo.trans_symm p, CollarDiffeo.symm_trans p⟩

/-- **Example.** Two cylinders over `M` glued along an end are isomorphic to one. -/
theorem nonempty_iso_glue_cylinder (M : ClosedOrientedManifold m) :
    Nonempty (Iso (glue (cylinder M) (cylinder M)) (cylinder M)) :=
  (nonempty_iso_iff _ _).2 (Hom.mk_comp_mk_eq_mk_iff_equiv.1 (Hom.comp_id (Hom.id M)))

/-- **Non-example.** The identity of a sphere is no isomorphism from the sphere to the sphere with
the opposite orientation, both taken as bordisms between empty manifolds. -/
theorem exists_sphere_ne (m : ℕ) (p : Iso (sphere m) (ofClosed _ (-Manifold.OverHalfSpace.orientation
    (m + 1) (Manifold.sphereOrientation (m + 1))))) : ∃ x, p.1 x ≠ x := by
  by_contra! h
  obtain ⟨x⟩ := nonempty_sphere_carrier m
  have h1 := CollarDiffeo.preserves p x
  rw [show ⇑(CollarDiffeo.toDiffeomorph p) = id from funext h] at h1
  exact ((sphere m).orientation.preservesAt_id x).not_neg h1

/-- **Non-example.** The cylinder of the exchange of two points is not isomorphic to the identity
cylinder over the two points, though both have the same manifold: the ends do not correspond. -/
theorem isEmpty_iso_twist :
    IsEmpty (Iso (cylinder (point.sum point))
      (ofDiffeo (ClosedOrientedManifold.sumComm point point)
        (ClosedOrientedManifold.preserves_sumComm point point))) := by
  refine ⟨fun p => ?_⟩
  let x : EuclideanSpace ℝ (Fin 0) := 0
  let f := ClosedOrientedManifold.sumComm point point
  have hf := ClosedOrientedManifold.preserves_sumComm point point
  let q := CollarDiffeo.toDiffeomorph p
  have hend : ConnectedComponents.mk ((cylinder (point.sum point)).inEnd (Sum.inl x)) =
      ConnectedComponents.mk ((cylinder (point.sum point)).outEnd (Sum.inl x)) :=
    ConnectedComponents.mk_eq_of_homeomorph_prod
      (cylinderDiffeomorph (point.sum point)).toHomeomorph rfl
  have hq := congrArg q.continuous.connectedComponentsMap hend
  have hin : q ((cylinder (point.sum point)).inEnd (Sum.inl x)) =
      (ofDiffeo f hf).inEnd (Sum.inl x) := iso_boundaryInclusion p (Sum.inl (Sum.inl x))
  have hout : q ((cylinder (point.sum point)).outEnd (Sum.inl x)) =
      (ofDiffeo f hf).outEnd (Sum.inl x) := iso_boundaryInclusion p (Sum.inr (Sum.inl x))
  have h1 : (ofDiffeo f hf).compIn (ConnectedComponents.mk (Sum.inl x)) =
      (ofDiffeo f hf).compOut (ConnectedComponents.mk (f (Sum.inr x))) := by
    have := hq
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, hin, hout]
      at this
    exact this
  have h2 := (bijective_compIn_ofDiffeo f hf).1 (h1.trans (compOut_ofDiffeo f hf (Sum.inr x)))
  exact Sum.inl_ne_inr (congrArg (ConnectedComponents.equivSum point.carrier point.carrier) h2)

end Published2.Bordism.IsoSanity
