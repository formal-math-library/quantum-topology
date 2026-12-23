/-
Disjoint unions of piecewise linear extended surfaces.
-/
import Canon.Topology.PiecewiseLinear.ExtendedSurface

/-!
# Disjoint unions of extended surfaces

`(Y₁, L₁) ⊔ (Y₂, L₂) = (Y₁ ⊔ Y₂, L₁ ⊕ L₂)`, stated for an extended surface with a given
identification of its points with those of `Y₁ ⊔ Y₂`.

## Main definitions

* `PLExtendedSurface.IsDisjointUnion`
-/

open Geometry Geometry.SimplicialComplex Set Topology

noncomputable section

namespace PLExtendedSurface

/-- The extended surface `Y` is `(Y₁, L₁) ⊔ (Y₂, L₂)` by the identification `e`: both inclusions
are piecewise linear and orientation preserving, the parameterised circles are those of the two
summands, and the Lagrangian is the sum of the images of `L₁` and `L₂`, which is `L₁ ⊕ L₂` under
`H₁(Y₁ ⊔ Y₂) = H₁(Y₁) ⊕ H₁(Y₂)`.

See more: standard textbooks -/
def IsDisjointUnion (Y₁ Y₂ Y : PLExtendedSurface)
    (e : Y₁.carrier ⊕ Y₂.carrier ≃ₜ Y.carrier) : Prop :=
  let i₁ : C(Y₁.carrier, Y.carrier) := ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩
  let i₂ : C(Y₂.carrier, Y.carrier) := ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩
  IsPL Y₁ Y i₁ ∧ IsPL Y₂ Y i₂ ∧
    IsOrientationPreserving Y₁ Y i₁ ∧ IsOrientationPreserving Y₂ Y i₂ ∧
    (∃ σ : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex ≃ Y.boundaryIndex,
      (∀ i s, Y.param (σ (Sum.inl i)) s = i₁ (Y₁.param i s)) ∧
      ∀ i s, Y.param (σ (Sum.inr i)) s = i₂ (Y₂.param i s)) ∧
    Y.lagrangian = Y₁.lagrangian.map (realH1Map i₁) ⊔ Y₂.lagrangian.map (realH1Map i₂)

end PLExtendedSurface
