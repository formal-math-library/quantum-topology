import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Faces

/-!
# Equivalences that record what they do to components

Components that miss the boundary are not located by the collars, so it is recorded along with an
equivalence which component each component goes to.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon.CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- Equivalence by a diffeomorphism that induces the given map of components. -/
def IsEquivalentVia (M M' : CornerBordism W W')
    (f : ConnectedComponents M.carrier → ConnectedComponents M'.carrier) : Prop :=
  ∃ φ : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ M'.carrier,
    IsOrientationPreserving M.orientation M'.orientation φ ∧
    (∀ w, φ ∘ M.botCollar =ᶠ[𝓝 (w, 0)] M'.botCollar) ∧
    (∀ w, φ ∘ M.topCollar =ᶠ[𝓝 (w, 0)] M'.topCollar) ∧
    (∀ x, φ ∘ M.inSide =ᶠ[𝓝 (x, 0)] M'.inSide) ∧
    (∀ y, φ ∘ M.outSide =ᶠ[𝓝 (y, 0)] M'.outSide) ∧
    ∀ p, ConnectedComponents.mk (φ p) = f (ConnectedComponents.mk p)

theorem IsEquivalentVia.isEquivalent {M M' : CornerBordism W W'} {f}
    (h : IsEquivalentVia M M' f) : IsEquivalent M M' :=
  h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Canon.CornerBordism

end
