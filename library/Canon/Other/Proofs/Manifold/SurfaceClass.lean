import Canon.Other.Proofs.Manifold.FundamentalClass
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Classes represented by embedded closed oriented surfaces

A closed oriented surface in a 3-manifold represents the sum of the images of the fundamental
classes of its components. Surfaces in 4-manifolds, of codimension two, are not treated here.
-/

noncomputable section

namespace Canon

/-- A closed orientable surface embedded tamely in `M`: in the induced topology it is a closed
orientable 2-manifold, and it is two-sided.


-/
def IsClosedOrientableSurfaceIn {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  IsClosedTopologicalManifold 2 S ∧ IsOrientableManifold 2 S ∧ IsTwoSided S

/-- A finite list, without repetition, of all the connected components of a subset. -/
def IsComponentFamily {M : Type*} [TopologicalSpace M] (S : Set M) {k : ℕ} (C : Fin k → Set M) :
    Prop :=
  Function.Injective C ∧ Set.range C = connectedComponentIn S '' S

variable {M : Type} [TopologicalSpace M]

/-- The space `M` is a 3-manifold and the surface `S` in it represents the class `α ∈ H₂(M; ℤ)`:
`S` is a closed orientable surface in `M` and, for some fundamental class of each of its
components, `α` is the sum of their images.


-/
def IsRepresentedBySurface (S : Set M) (α : singularHomology 2 M) : Prop :=
  IsTopologicalManifoldWithBoundary 3 M ∧ IsClosedOrientableSurfaceIn S ∧
    ∃ (k : ℕ) (C : Fin k → Set M) (g : ∀ i, singularHomology 2 (C i)),
      IsComponentFamily S C ∧ (∀ i, IsFundamentalClass 2 (C i) (g i)) ∧
        α = ∑ i, singularHomologyMap 2 ⟨Subtype.val, continuous_subtype_val⟩ (g i)

end Canon

end
