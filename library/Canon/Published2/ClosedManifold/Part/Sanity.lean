/-
Tests for open and closed parts of a closed oriented manifold.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Published2.ClosedManifold.Part

/-!
# Tests for open and closed parts of a closed oriented manifold

A part has the orientation that it inherits, so that the manifold is the disjoint union of a part
and the rest.  The parts are computed for the whole manifold, for the empty subset and for a disjoint
union.
-/

namespace Published2.ClosedManifold.PartSanity

open scoped Manifold ContDiff
open BordismB Module Set TopologicalSpace

variable {m : ℕ}

/-- Link. A part is the closed oriented manifold that the lemmas of the library use for an open
and closed subset. -/
theorem part_eq (M : ClosedOrientedManifold m) (U : Clopens M.carrier) :
    part M U = M.restrictOpens U.toOpens U.isClopen.isClosed :=
  rfl

/-- Property. The points of a part are those of the given subset, and its inclusion is a smooth map
that preserves orientation. -/
theorem part_inclusion (M : ClosedOrientedManifold m) (U : Clopens M.carrier) :
    ContMDiff (𝓡 m) (𝓡 m) ∞ (Subtype.val : U.toOpens → M.carrier) ∧
      (part M U).orientation.Preserves M.orientation (Subtype.val : U.toOpens → M.carrier) :=
  ⟨contMDiff_subtype_val, M.orientation.restrictOpens_preserves U.toOpens⟩

/-- Property. A closed oriented manifold is the disjoint union of a part and of the rest. -/
theorem part_sum_compl (M : ClosedOrientedManifold m) (U : Clopens M.carrier) :
    ∃ φ : ((part M U).sum (part M Uᶜ)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier,
      ((part M U).sum (part M Uᶜ)).orientation.Preserves M.orientation φ :=
  M.exists_diffeomorph_sum_restrictOpens U.toOpens Uᶜ.toOpens U.isClopen.isClosed
    Uᶜ.isClopen.isClosed rfl

/-- Value. The part given by the empty subset is empty. -/
theorem part_bot (M : ClosedOrientedManifold m) : IsEmpty (part M ⊥).carrier :=
  ⟨fun x => x.2⟩

/-- An injective local diffeomorphism of closed oriented manifolds that preserves orientation
identifies the first manifold with a part of the second. -/
theorem exists_diffeomorph_part {M N : ClosedOrientedManifold m} (U : Clopens N.carrier)
    {j : M.carrier → N.carrier} (hj : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ j)
    (hinj : Function.Injective j) (hU : range j = U)
    (ho : M.orientation.Preserves N.orientation j) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (part N U).carrier,
      M.orientation.Preserves (part N U).orientation φ := by
  have hmem (x : M.carrier) : j x ∈ U.toOpens := by
    have h : j x ∈ (U : Set N.carrier) := hU ▸ mem_range_self x
    exact h
  let r : M.carrier → U.toOpens := fun x => ⟨j x, hmem x⟩
  have hr : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ r := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U.toOpens (r x))
      (hj x) (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hj x).contMDiffAt.continuousAt)
  have hbij : Function.Bijective r := by
    refine ⟨fun x y h => hinj (congrArg Subtype.val h), fun y => ?_⟩
    have hy : (y : N.carrier) ∈ range j := hU ▸ y.2
    exact hy.imp fun x hx => Subtype.ext hx
  refine ⟨hr.diffeomorphOfBijective hbij, fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (N.orientation.restrictOpens_preserves U.toOpens (r x)) (ho x)
    ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) U.toOpens (r x)).mdifferentiableAt
      one_ne_zero)
    ((hr x).mdifferentiableAt (by simp))

/-- Value. The part given by the whole manifold is the manifold. -/
theorem part_top (M : ClosedOrientedManifold m) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (part M ⊤).carrier,
      M.orientation.Preserves (part M ⊤).orientation φ :=
  exists_diffeomorph_part ⊤ (Diffeomorph.refl (𝓡 m) M.carrier ∞).isLocalDiffeomorph
    Function.injective_id range_id fun x => M.orientation.preservesAt_id x

/-- Value. In a disjoint union `M ⊔ N` the part given by the points of `M` is `M`. -/
theorem part_inl (M N : ClosedOrientedManifold m) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
        (part (M.sum N) ⟨range Sum.inl, isClopen_range_inl⟩).carrier,
      M.orientation.Preserves
        (part (M.sum N) ⟨range Sum.inl, isClopen_range_inl⟩).orientation φ :=
  exists_diffeomorph_part (N := M.sum N) _ (fun x => isLocalDiffeomorphAt_inl x)
    Sum.inl_injective rfl (Manifold.Orientation.preserves_inl _ _)

end Published2.ClosedManifold.PartSanity
