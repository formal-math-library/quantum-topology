import Canon.Manifold3.Heegaard
import Canon.Manifold3.OrientedRegluing
import Canon.Surface.MappingClassGroup

/-!
# Regluing a 3-manifold by a mapping class

A surface sits in the Heegaard surface of a splitting of an oriented 3-manifold.  A mapping
class of the surface is extended by the identity to the splitting surface, and the manifold is cut
there and glued again by the extension.

## Main definitions

* `Surface.IsMappingClassRegluing o oM H₁ H₂ e φ oN`: `(N, oN)` is the manifold `M_φ` so
  obtained.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The oriented manifold `(N, oN)` is **the manifold `M_φ` of the mapping class `φ`**, for the
splitting of `(M, oM)` into two handlebodies `H₁`, `H₂` and the compact surface `S` embedded by `e` in
their common boundary `H₁ ∩ H₂`: a representative `f` of `φ`, carried over by `e` and extended by
the identity, gives a homeomorphism of the Heegaard surface; cutting `(M, oM)` there and regluing
by it gives `N`, oriented as the first piece.  When the splitting is that of the 3-sphere into
`H_g` and `-H_g` glued by `ι_g`, this is the source's `H_g ∪_{ι_g φ} -H_g`.

See more: mss-torelli-group-johnson p.14
See more: mss-torelli-group-johnson p.15
Convention: H₁, H₂ is a Heegaard splitting of any oriented M (source: of S³, by ι_g); splitting and e are topological; S is compact (on open surfaces isotopic maps can extend to non-isotopic ones), embedded by e in its surface (Σ_g, or Σ_g less a disc); x in piece 1 is glued to its image by the extension. -/
def IsMappingClassRegluing [T2Space M] (H₁ H₂ : Set M) (e : S → M) (φ : Mod o (∅ : Set S))
    (oN : Manifold.Orientation (𝓡 3) N) : Prop :=
  CompactSpace S ∧ (∃ g, Manifold3.IsHeegaardSplitting g H₁ H₂) ∧ IsEmbedding e ∧
    range e ⊆ H₁ ∩ H₂ ∧
  ∃ (f : diffeoGroup o (∅ : Set S)) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)),
    QuotientGroup.mk f = φ ∧
      (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x)) ∧
      (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y) ∧
      Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN

end Surface
