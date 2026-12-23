/-
Tests for closed oriented manifolds as endomorphisms of the empty manifold.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Manifold.ClosedSignature.Sanity
import Canon.Published2.ClosedBordism

/-!
# Tests for closed manifolds as bordisms

The identity map of a closed manifold is a diffeomorphism onto its bordism that preserves
orientation. Every bordism from the empty manifold to itself is the bordism of a closed manifold,
and two closed manifolds give the same morphism exactly when an orientation-preserving
diffeomorphism carries one to the other. The empty manifold gives the identity, the disjoint union
the composite, and the sphere a morphism that is not the identity. The complex projective plane
and its reverse give different morphisms.
-/

namespace Published2.ClosedBordism.Sanity

open BordismB CategoryTheory Function
open ClosedOrientedManifold (empty sphere)
open scoped Manifold ContDiff

variable {m : ℕ}

/-- Property. The identity map of a closed manifold is a diffeomorphism onto its bordism that
preserves orientation. -/
theorem preserves_identity (X : ClosedOrientedManifold (m + 1)) :
    X.orientation.Preserves (toBordism X).orientation
      (Manifold.OverHalfSpace.diffeomorph (m + 1) X.carrier ∞) :=
  Manifold.ModelChange.preserves_equiv _ _ _

/-- Property. The bordism of a closed manifold has no boundary. -/
theorem boundary_toBordism (X : ClosedOrientedManifold (m + 1)) :
    (𝓡∂ (m + 1)).boundary (toBordism X).carrier = ∅ := by
  rw [(toBordism X).boundary_eq]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- Link. The lemmas of the library read a closed manifold as a bordism in the same way. -/
theorem toBordism_eq (X : ClosedOrientedManifold (m + 1)) : toBordism X = X.toBordism :=
  rfl

/-- Property. Two closed manifolds give the same endomorphism of the empty manifold exactly when
there is an orientation-preserving diffeomorphism between them. -/
theorem toHom_eq_iff (X Y : ClosedOrientedManifold (m + 1)) :
    toHom X = toHom Y ↔ ∃ φ : X.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ Y.carrier,
      X.orientation.Preserves Y.orientation φ := by
  refine ⟨fun h => ?_, fun ⟨φ, hφ⟩ => Quotient.sound ?_⟩
  · obtain ⟨ψ, hψ, -⟩ := Quotient.exact h
    exact ⟨((Manifold.OverHalfSpace.diffeomorph (m + 1) X.carrier ∞).trans ψ).trans
      (Manifold.OverHalfSpace.diffeomorph (m + 1) Y.carrier ∞).symm,
      ((preserves_identity X).diffeomorph_trans hψ).diffeomorph_trans
        (preserves_identity Y).diffeomorph_symm⟩
  · exact ⟨((Manifold.OverHalfSpace.diffeomorph (m + 1) X.carrier ∞).symm.trans φ).trans
      (Manifold.OverHalfSpace.diffeomorph (m + 1) Y.carrier ∞),
      ((preserves_identity X).diffeomorph_symm.diffeomorph_trans hφ).diffeomorph_trans
        (preserves_identity Y),
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- Property. Every endomorphism of the empty manifold is the class of a closed manifold. -/
theorem toHom_surjective :
    Surjective (toHom : ClosedOrientedManifold (m + 1) → (empty m ⟶ empty m)) := by
  intro f
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  have hW : BoundarylessManifold (𝓡∂ (m + 1)) W.carrier := by
    refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
    rw [W.boundary_eq]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2
  let X : ClosedOrientedManifold (m + 1) :=
    { carrier := Manifold.OverEuclidean (m + 1) W.carrier
      orientation := Manifold.OverEuclidean.orientation (m + 1) W.orientation }
  have hX : W.orientation.Preserves X.orientation
      (Manifold.OverEuclidean.diffeomorph (m + 1) W.carrier ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  exact ⟨X, Quotient.sound ⟨(Manifold.OverHalfSpace.diffeomorph (m + 1) X.carrier ∞).symm.trans
    (Manifold.OverEuclidean.diffeomorph (m + 1) W.carrier ∞).symm,
    (preserves_identity X).diffeomorph_symm.diffeomorph_trans hX.diffeomorph_symm,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩⟩

/-- Value. The empty manifold of dimension `m + 1` gives the identity of the empty manifold of
dimension `m`. -/
theorem toHom_empty : toHom (empty (m + 1)) = 𝟙 (empty m) := by
  have h : IsEmpty (cylinder (empty m)).carrier := isEmpty_cylinder_carrier _
  have h' : IsEmpty (toBordism (empty (m + 1))).carrier := inferInstanceAs (IsEmpty Empty)
  exact Quotient.sound ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
                          contMDiff_toFun := fun x => isEmptyElim x
                          contMDiff_invFun := fun x => isEmptyElim x }, fun x => isEmptyElim x,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- Non-example. A closed manifold with a point, such as the sphere, does not give the identity. -/
theorem toHom_ne_id (X : ClosedOrientedManifold (m + 1)) [Nonempty X.carrier] :
    toHom X ≠ 𝟙 (empty m) := by
  rw [← toHom_empty, Ne, toHom_eq_iff]
  rintro ⟨φ, -⟩
  exact isEmptyElim (φ (Classical.arbitrary X.carrier))

/-- Example. The sphere is a closed manifold that is not the identity of the empty manifold. -/
theorem toHom_sphere_ne_id : toHom (sphere (m + 1)) ≠ 𝟙 (empty m) :=
  toHom_ne_id _

/-- Property. The disjoint union of two closed manifolds gives the composite. -/
theorem toHom_sum (X Y : ClosedOrientedManifold (m + 1)) :
    toHom (X.sum Y) = toHom X ≫ toHom Y := by
  let e (Z : ClosedOrientedManifold (m + 1)) :=
    Manifold.OverHalfSpace.diffeomorph (m + 1) Z.carrier ∞
  let j₁ (x : (toBordism X).carrier) : (toBordism (X.sum Y)).carrier :=
    e (X.sum Y) (Sum.inl ((e X).symm x))
  let j₂ (y : (toBordism Y).carrier) : (toBordism (X.sum Y)).carrier :=
    e (X.sum Y) (Sum.inr ((e Y).symm y))
  have h₁ (x : (toBordism X).carrier) : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ x ∧
      (toBordism X).orientation.PreservesAt (toBordism (X.sum Y)).orientation j₁ x :=
    have h := isLocalDiffeomorphAt_inl (I := 𝓡 (m + 1)) (n := ∞) (M' := Y.carrier) ((e X).symm x)
    ⟨ClosedOrientedManifold.isLocalDiffeomorphAt_toBordism (N := X.sum Y) h,
      ClosedOrientedManifold.preservesAt_toBordism (N := X.sum Y)
        (Manifold.Orientation.preserves_inl X.orientation Y.orientation _)
        (h.mdifferentiableAt (by simp))⟩
  have h₂ (y : (toBordism Y).carrier) : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ y ∧
      (toBordism Y).orientation.PreservesAt (toBordism (X.sum Y)).orientation j₂ y :=
    have h := isLocalDiffeomorphAt_inr (I := 𝓡 (m + 1)) (n := ∞) (M := X.carrier) ((e Y).symm y)
    ⟨ClosedOrientedManifold.isLocalDiffeomorphAt_toBordism (N := X.sum Y) h,
      ClosedOrientedManifold.preservesAt_toBordism (N := X.sum Y)
        (Manifold.Orientation.preserves_inr X.orientation Y.orientation _)
        (h.mdifferentiableAt (by simp))⟩
  have H : IsGluing (toBordism X) (toBordism Y) (toBordism (X.sum Y)) j₁ j₂ := by
    refine IsGluing.mk (continuous_iff_continuousAt.2 fun x => (h₁ x).1.contMDiffAt.continuousAt)
      (continuous_iff_continuousAt.2 fun y => (h₂ y).1.contMDiffAt.continuousAt)
      ((e (X.sum Y)).injective.comp (Sum.inl_injective.comp (e X).symm.injective))
      ((e (X.sum Y)).injective.comp (Sum.inr_injective.comp (e Y).symm.injective)) ?_
      (fun x y => ⟨fun h => (Sum.inl_ne_inr ((e (X.sum Y)).injective h)).elim,
        fun ⟨p, _⟩ => isEmptyElim p⟩)
      (fun x _ => (h₁ x).1) (fun x _ => (h₁ x).2) (fun y _ => (h₂ y).1) (fun y _ => (h₂ y).2)
      (fun p => isEmptyElim p)
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨x | y, rfl⟩ := (e (X.sum Y)).surjective z
    · exact Or.inl ⟨e X x, congrArg (e (X.sum Y) ∘ Sum.inl) ((e X).symm_apply_apply x)⟩
    · exact Or.inr ⟨e Y y, congrArg (e (X.sum Y) ∘ Sum.inr) ((e Y).symm_apply_apply y)⟩
  exact (Hom.mk_comp_mk_eq_of_isGluing H).symm

/-- Property. The closed manifold with the opposite orientation gives the bordism with the opposite
orientation. -/
theorem toHom_reverse (X : ClosedOrientedManifold (m + 1)) :
    toHom X.reverse = Hom.mk (toBordism X).reverse :=
  Quotient.sound ⟨(Manifold.OverHalfSpace.diffeomorph (m + 1) X.reverse.carrier ∞).symm.trans
    (Manifold.OverHalfSpace.diffeomorph (m + 1) X.carrier ∞),
    (preserves_identity X.reverse).diffeomorph_symm.diffeomorph_trans
      (Manifold.Orientation.preserves_neg_neg_iff.2 (preserves_identity X)),
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- The complex projective plane with its complex orientation. -/
noncomputable def projectivePlane : ClosedOrientedManifold 4 :=
  ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩

/-- Example. The complex projective plane with the complex orientation and with the opposite one
are two different endomorphisms of the empty manifold of dimension three. -/
theorem toHom_projectivePlane_ne :
    toHom (m := 3) projectivePlane ≠ Hom.mk (toBordism (m := 3) projectivePlane).reverse := by
  rw [← toHom_reverse, Ne, toHom_eq_iff]
  rintro ⟨φ, hφ⟩
  have h := Manifold.ClosedSignatureTest.signature_eq_of_isSignature
    (Kirby.ProjectivePlane.isSignature_orientation.map_diffeomorph
      (o' := -Kirby.ProjectivePlane.orientation) φ hφ rfl)
  rw [Manifold.ClosedSignatureTest.signature_projectivePlane_reverse] at h
  norm_num at h

end Published2.ClosedBordism.Sanity
