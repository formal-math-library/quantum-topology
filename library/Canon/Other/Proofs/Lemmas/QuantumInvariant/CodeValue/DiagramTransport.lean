import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingTransport
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Computes

/-!
# Diagrams follow homeomorphisms

An orientation-preserving homeomorphism carries a diagram of one manifold to a diagram of the
other, so oriented homeomorphic manifolds have the same numbers.

## Main results

* `CodeDiagram.ofHomeomorph`: diagrams follow homeomorphisms;
* `CodeValue.Computes.congr`: so do the numbers.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Floer.Heegaard

variable {M M' : ClosedOrientedManifold 3}

namespace CodeDiagram

variable {g₁ g' n g : ℕ} {c : CrossingCode g₁ g' n}

/-- The image of a diagram under an orientation-preserving homeomorphism. -/
def ofHomeomorph (D : CodeDiagram M c g) (e : M.carrier ≃ₜ M'.carrier)
    (he : IsTopologicallyOrientationPreserving M.orientation M'.orientation e) :
    CodeDiagram M' c g :=
  { D with
    incl := e ∘ D.incl
    low := e '' D.low
    high := e '' D.high
    isEmbedding_incl := e.isEmbedding.comp D.isEmbedding_incl
    isClosed_low := e.isClosedMap _ D.isClosed_low
    isClosed_high := e.isClosedMap _ D.isClosed_high
    union_eq_univ := by rw [← image_union, D.union_eq_univ, image_univ, e.surjective.range_eq]
    range_incl := by rw [range_comp, D.range_incl, image_inter e.injective]
    cuttingMap_low := by
      simp only [image_comp, ← image_inter e.injective]
      exact D.cuttingMap_low.map fun P => P.transport e.continuous.continuousOn e.injective.injOn
    cuttingMap_high := by
      simp only [image_comp, ← image_inter e.injective]
      exact D.cuttingMap_high.map fun P => P.transport e.continuous.continuousOn e.injective.injOn
    boundsDiscSystem_low := by
      simp only [image_comp, ← image_inter e.injective]
      exact D.boundsDiscSystem_low.imageHomeomorph e
    boundsDiscSystem_high := by
      simp only [image_comp, ← image_inter e.injective]
      exact D.boundsDiscSystem_high.imageHomeomorph e
    areOrientedHomeomorphic := fun M'' N φ Ψ hφ hΨ hlow hhigh => by
      refine (D.areOrientedHomeomorphic M'' N φ (Ψ.trans e.symm) hφ (fun p => ?_) ?_ ?_).trans
        ⟨e, he⟩
      · show e.symm (Ψ _) = _
        rw [hΨ p]
        exact e.symm_apply_apply _
      · show (e.symm ∘ Ψ) '' _ = _
        rw [image_comp, hlow]
        exact e.toEquiv.symm_image_image _
      · show (e.symm ∘ Ψ) '' _ = _
        rw [image_comp, hhigh]
        exact e.toEquiv.symm_image_image _ }

end CodeDiagram

namespace CodeValue

variable {k : Type*} [Field k] {E : CodeValue k}

/-- Oriented homeomorphic manifolds have the same numbers. -/
theorem Computes.congr {x : k} (h : E.Computes M x)
    (he : AreOrientedHomeomorphic M.orientation M'.orientation) : E.Computes M' x := by
  obtain ⟨g₁, g', n, c, g, ⟨D⟩, rfl⟩ := h
  obtain ⟨e, he⟩ := he
  exact computes_normalised (D.ofHomeomorph e he)

end CodeValue

end Canon

end
