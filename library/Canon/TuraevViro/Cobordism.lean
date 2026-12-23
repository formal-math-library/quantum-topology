import Canon.Lemmas.StringNet.Mirror
import Canon.TuraevViro.CombinatorialManifold

/-!
# Combinatorial cobordisms

A combinatorial cobordism is a combinatorial 3-manifold whose free 2-cells form two surfaces,
the first seen with the opposite orientation.

## Main definitions

* `TuraevViro.CombinatorialCobordism`: combinatorial 3-cobordisms.
-/

namespace TuraevViro

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]

/-- A combinatorial 3-cobordism from the combinatorial surface `N₁` to the combinatorial surface
`N₂`: a combinatorial 3-manifold `M` with an identification of the darts of `N₁`, with the
orientation reversed, and of `N₂` with the sides of the free 2-cells of `M`, under which a step
along a 2-cell of either surface is a step along the free 2-cell and the two darts of an edge run
along one edge of `M` in opposite directions. So the boundary of `M`, with the cells and the
orientation that it has from `M`, is the disjoint union of the reversed `N₁` and of `N₂`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: `N₁` enters through its mirror image, which has the same darts; vertices of the boundary are determined by the steps and the edges. -/
structure CombinatorialCobordism (N₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
    (N₂ : CombinatorialMapB D₂ V₂ E₂ F₂) where
  /-- The manifold. -/
  manifold : CombinatorialThreeManifold
  /-- The free side on which a dart of one of the surfaces lies. -/
  side : D₁ ⊕ D₂ ≃ {d : Σ p, manifold.Dart p // ¬ manifold.toCellGluing.IsInterior d}
  step_inl : ∀ d, (side (.inl ((N₁.mirror.rot⁻¹ * N₁.mirror.flip) d))).1 =
    manifold.toCellGluing.step (side (.inl d)).1
  step_inr : ∀ d, (side (.inr ((N₂.rot⁻¹ * N₂.flip) d))).1 =
    manifold.toCellGluing.step (side (.inr d)).1
  flip_class : ∀ x, Relation.EqvGen manifold.toCellGluing.SameDirection
    (side (Sum.map N₁.flip N₂.flip x)).1 (manifold.toCellGluing.flip (side x).1)

end TuraevViro
