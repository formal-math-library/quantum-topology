/-
Tests for `Canon.Published2.PositiveBoundary`: bordisms whose components meet the outgoing, or the
incoming, boundary.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.ComponentCount
import Canon.Published2.PositiveBoundary

/-!
# Tests for bordisms with positive boundary

* Both conditions say that a map of sets of components is surjective, and that every non-empty
  open and closed part of the bordism meets the outgoing, or the incoming, boundary.
* Reversing a bordism exchanges the two conditions, and each of them passes to composites and
  holds for cylinders.
* The disc from the empty manifold to the circle has outgoing boundary only, the disc from the
  circle to the empty manifold incoming boundary only, and a sphere has neither; a disjoint union
  of a disc and a sphere has outgoing boundary, but not in every component.
-/

namespace Published2.PositiveBoundary.Sanity

open BordismB CategoryTheory Set

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- A bordism has positive boundary if and only if the map from the components of the outgoing end
to the components of the bordism is surjective. -/
theorem hasPositiveBoundary_iff_surjective (W : BordismB M N) :
    HasPositiveBoundary W ↔ Function.Surjective W.outEnd.continuous.connectedComponentsMap := by
  constructor
  · intro h c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, ConnectedComponents.coe_eq_coe'.2 hy⟩
  · intro h x
    obtain ⟨c, hc⟩ := h x
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨y, ConnectedComponents.coe_eq_coe'.1 hc⟩

/-- A bordism has incoming boundary in every component if and only if the map from the components
of the incoming end to the components of the bordism is surjective. -/
theorem hasIncomingBoundary_iff_surjective (W : BordismB M N) :
    HasIncomingBoundary W ↔ Function.Surjective W.inEnd.continuous.connectedComponentsMap := by
  constructor
  · intro h c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, ConnectedComponents.coe_eq_coe'.2 hy⟩
  · intro h x
    obtain ⟨c, hc⟩ := h x
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨y, ConnectedComponents.coe_eq_coe'.1 hc⟩

/-- A bordism has incoming boundary in every component if and only if each of its non-empty open
and closed parts contains a point of the incoming boundary. -/
theorem hasIncomingBoundary_iff_isClopen (W : BordismB M N) :
    HasIncomingBoundary W ↔ ∀ U : Set W.carrier, IsClopen U → U.Nonempty →
      (U ∩ range W.inEnd).Nonempty := by
  constructor
  · rintro h U hU ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h x
    exact ⟨_, hU.connectedComponent_subset hx hy, y, rfl⟩
  · intro h x
    obtain ⟨_, hz, y, rfl⟩ := h _ (isClopen_connectedComponent (x := x)) ⟨x, mem_connectedComponent⟩
    exact ⟨y, hz⟩

/-- A bordism has positive boundary if and only if each of its non-empty open and closed parts
contains a point of the outgoing boundary. -/
theorem hasPositiveBoundary_iff_isClopen (W : BordismB M N) :
    HasPositiveBoundary W ↔ ∀ U : Set W.carrier, IsClopen U → U.Nonempty →
      (U ∩ range W.outEnd).Nonempty := by
  constructor
  · rintro h U hU ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h x
    exact ⟨_, hU.connectedComponent_subset hx hy, y, rfl⟩
  · intro h x
    obtain ⟨_, hz, y, rfl⟩ := h _ (isClopen_connectedComponent (x := x)) ⟨x, mem_connectedComponent⟩
    exact ⟨y, hz⟩

/-- Reversing a bordism exchanges the two conditions. -/
theorem hasPositiveBoundary_reverse_iff (W : BordismB M N) :
    HasPositiveBoundary W.reverse ↔ HasIncomingBoundary W :=
  Iff.rfl

/-- A composite of two bordisms with incoming boundary in every component has this property. -/
theorem hasIncomingBoundary_glue {W₁ : BordismB M N} {W₂ : BordismB N P}
    (h₁ : HasIncomingBoundary W₁) (h₂ : HasIncomingBoundary W₂) :
    HasIncomingBoundary (BordismB.glue W₁ W₂) := by
  rw [hasIncomingBoundary_iff_surjective] at *
  have h := isGluing_glue W₁ W₂
  intro c
  obtain ⟨v, rfl⟩ := h.compMap_surjective c
  rcases v with v | v
  · obtain ⟨a, rfl⟩ := h₁ v
    exact ⟨a, (h.compMap_compIn a).symm⟩
  · obtain ⟨e, rfl⟩ := h₂ v
    obtain ⟨a, ha⟩ := h₁ (W₁.compOut e)
    exact ⟨a, (h.compMap_compIn a).symm.trans ((congrArg _ (congrArg Sum.inl ha)).trans
      (h.compMap_edge e))⟩

/-- A composite of two bordisms with positive boundary has positive boundary. -/
theorem hasPositiveBoundary_glue {W₁ : BordismB M N} {W₂ : BordismB N P}
    (h₁ : HasPositiveBoundary W₁) (h₂ : HasPositiveBoundary W₂) :
    HasPositiveBoundary (BordismB.glue W₁ W₂) := by
  rw [hasPositiveBoundary_iff_surjective] at *
  have h := isGluing_glue W₁ W₂
  intro c
  obtain ⟨v, rfl⟩ := h.compMap_surjective c
  rcases v with v | v
  · obtain ⟨e, rfl⟩ := h₁ v
    obtain ⟨a, ha⟩ := h₂ (W₂.compIn e)
    exact ⟨a, (h.compMap_compOut a).symm.trans ((congrArg _ (congrArg Sum.inr ha)).trans
      (h.compMap_edge e).symm)⟩
  · obtain ⟨a, rfl⟩ := h₂ v
    exact ⟨a, (h.compMap_compOut a).symm⟩

/-- Every component of a cylinder has incoming boundary. -/
theorem hasIncomingBoundary_cylinder (M : ClosedOrientedManifold m) :
    HasIncomingBoundary (cylinder M) :=
  (hasIncomingBoundary_iff_surjective _).2 (ConnectedComponents.bijective_map_of_homeomorph_prod
    (cylinderDiffeomorph M).toHomeomorph (cylinder M).inEnd.continuous fun _ => rfl).2

/-- Every component of a cylinder has outgoing boundary. -/
theorem hasPositiveBoundary_cylinder (M : ClosedOrientedManifold m) :
    HasPositiveBoundary (cylinder M) :=
  (hasPositiveBoundary_iff_surjective _).2 (ConnectedComponents.bijective_map_of_homeomorph_prod
    (cylinderDiffeomorph M).toHomeomorph (cylinder M).outEnd.continuous fun _ => rfl).2

/-- The disc, as a bordism from the empty manifold to the circle, has positive boundary. -/
theorem hasPositiveBoundary_disc : HasPositiveBoundary disc := fun x => by
  have := connectedSpace_disc
  exact ⟨(1 : Circle), by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩

/-- The disc, as a bordism from the empty manifold to the circle, has no incoming boundary. -/
theorem not_hasIncomingBoundary_disc : ¬HasIncomingBoundary disc := fun h => by
  have := connectedSpace_disc
  obtain ⟨x⟩ : Nonempty disc.carrier := inferInstance
  exact (h x).elim fun y _ => isEmptyElim y

/-- The disc, as a bordism from the circle to the empty manifold, has incoming boundary. -/
theorem hasIncomingBoundary_cap : HasIncomingBoundary cap :=
  hasPositiveBoundary_disc

/-- The disc, as a bordism from the circle to the empty manifold, has no positive boundary. -/
theorem not_hasPositiveBoundary_cap : ¬HasPositiveBoundary cap :=
  not_hasIncomingBoundary_disc

/-- The sphere, as a bordism between empty manifolds, satisfies neither condition. -/
theorem not_sphere (m : ℕ) :
    ¬HasPositiveBoundary (sphere m) ∧ ¬HasIncomingBoundary (sphere m) := by
  obtain ⟨x⟩ : Nonempty (sphere m).carrier := inferInstance
  exact ⟨fun h => (h x).elim fun y _ => isEmptyElim y, fun h => (h x).elim fun y _ => isEmptyElim y⟩

/-- The disjoint union of the disc and of the sphere has outgoing boundary, but not in every
component, so it has no positive boundary. -/
theorem not_hasPositiveBoundary_disc_sum_sphere :
    ¬HasPositiveBoundary (disc.sum (sphere 1)) := fun h => by
  obtain ⟨x⟩ : Nonempty (sphere 1).carrier := inferInstance
  obtain ⟨y | y, hy⟩ := h (Sum.inr x)
  · obtain ⟨z, hz⟩ := (isClopen_range_inr (X := disc.carrier)).connectedComponent_subset
      ⟨x, rfl⟩ hy
    exact Sum.inr_ne_inl hz
  · exact isEmptyElim y

/-- For bordisms of dimension two, incoming boundary in every component is the condition
`BordismB.Hom.IsInSurjective` on the class of the bordism. -/
theorem hasIncomingBoundary_iff_isInSurjective {M N : ClosedOrientedManifold 1}
    (W : BordismB M N) :
    HasIncomingBoundary W ↔ Hom.IsInSurjective (Hom.mk W : M ⟶ N) :=
  (hasIncomingBoundary_iff_surjective W).trans Hom.isInSurjective_mk_iff.symm

end Published2.PositiveBoundary.Sanity
