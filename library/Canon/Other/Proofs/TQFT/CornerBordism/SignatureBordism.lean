import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorCohomology

/-!
# Bordisms of one-manifolds with componentwise signature structure

In the componentwise signature bordism bicategory a surface carries, on each of its components
separately, a three-manifold bounded by the component with its circles capped. All that enters the
signatures of glued four-manifolds is the Lagrangian that this three-manifold cuts out of the
interior classes, so the structure is recorded as a Lagrangian that splits over the components.

## Main definitions

* `Canon.SignatureBordism X Y`;
* `Canon.Bordism.supportedClasses W s`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

namespace Bordism

variable {X Y : ClosedOrientedManifold 1} (W : Bordism X Y)

/-- The interior classes of a surface that vanish outside a set. For a union of components they
are the interior classes of these components. -/
def supportedClasses (s : Set W.carrier) : Submodule ℝ W.interiorCohomology :=
  (LinearMap.ker (RealFirstCohomology.map (subtypeInclusion (X := W.carrier) sᶜ))).comap
    W.interiorCohomology.subtype

theorem mem_supportedClasses {s : Set W.carrier} {u : W.interiorCohomology} :
    u ∈ W.supportedClasses s ↔
      RealFirstCohomology.map (subtypeInclusion (X := W.carrier) sᶜ)
          (u : RealFirstCohomology W.carrier) = 0 :=
  Iff.rfl

end Bordism

/-- A bordism of closed oriented one-manifolds with componentwise signature structure: a
Lagrangian subspace of its interior classes that is the sum of one for each component.


-/
structure SignatureBordism (X Y : ClosedOrientedManifold 1) : Type 1 where
  /-- The underlying bordism. -/
  bordism : Bordism X Y
  /-- The Lagrangian. -/
  lagrangian : Submodule ℝ bordism.interiorCohomology
  isLagrangian : IsLagrangian (V := bordism.interiorCohomology) bordism.interiorCupForm lagrangian
  le_split : ∀ s, IsClopen s → lagrangian ≤
    (lagrangian ⊓ bordism.supportedClasses s) ⊔ (lagrangian ⊓ bordism.supportedClasses sᶜ)

end Canon

end
