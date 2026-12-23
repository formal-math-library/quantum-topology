import Canon.Skein.CharacterVariety.GIT
import Canon.Skein.CharacterVariety.FigureEightFilling
import Canon.Topology.ThreeManifold.HeegaardSplitting
import Canon.Topology.ThreeManifold.HomologySphere.OhtsukiSeries
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.SetTheory.Cardinal.ENat

noncomputable section

open Set Topology
open scoped Manifold

/-- The Heegaard genus `g(M)`: the least genus of a Heegaard splitting of `M` (`⊤` if none).
See more: przytycki-sikora, p.38, prose.
Catalogue: qt-not-heegaard-genus. -/
def heegaardGenus (M : Type*) [TopologicalSpace M] : ℕ∞ :=
  ⨅ (g : ℕ) (_ : Nonempty (HeegaardSplitting M g)), (g : ℕ∞)

/-- The gluing relation of `X ⊕ Y` along `f : S → X`, `g : S → Y`: `inl (f s) ∼ inr (g s)`.
See more: gukov-a-polynomial, Fig. 8 and Eq. (3.42), p. 31-32.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
def GlueRel {S X Y : Type*} (f : S → X) (g : S → Y) (a b : X ⊕ Y) : Prop :=
  ∃ s, a = .inl (f s) ∧ b = .inr (g s)

/-- Two 3-manifolds `M₁`, `M₂` with boundary `Σ`: closed embeddings of `Σ` onto `∂M₁` and `∂M₂`.
See more: gukov-a-polynomial, Fig. 8 and Eq. (3.42), p. 31-32.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
structure BoundaryGluing (S M₁ M₂ : Type*) [TopologicalSpace S] [TopologicalSpace M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₁]
    [ChartedSpace (EuclideanHalfSpace 3) M₂] where
  /-- `Σ ↪ ∂M₁`. -/
  plus : C(S, M₁)
  /-- `Σ ↪ ∂M₂`. -/
  minus : C(S, M₂)
  isClosedEmbedding_plus : IsClosedEmbedding plus
  isClosedEmbedding_minus : IsClosedEmbedding minus
  range_plus : range plus = (𝓡∂ 3).boundary M₁
  range_minus : range minus = (𝓡∂ 3).boundary M₂

namespace BoundaryGluing

variable {S M₁ M₂ : Type*} [TopologicalSpace S] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanHalfSpace 3) M₁] [ChartedSpace (EuclideanHalfSpace 3) M₂]

/-- The glued 3-manifold `M = M₁ ∪_Σ M₂`: `M₁ ⊕ M₂` with `i₁ s ∼ i₂ s`, quotient topology.
See more: gukov-a-polynomial, Fig. 8 and Eq. (3.42), p. 31-32.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
def Glued (e : BoundaryGluing S M₁ M₂) : Type _ := Quot (GlueRel e.plus e.minus)

/-- The topology of `M₁ ∪_Σ M₂`: the quotient topology of `M₁ ⊕ M₂` under `i₁ s ∼ i₂ s`.
See more: gukov-a-polynomial, Fig. 8 and Eq. (3.42), p. 31-32.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
instance (e : BoundaryGluing S M₁ M₂) : TopologicalSpace e.Glued :=
  inferInstanceAs (TopologicalSpace (Quot _))

end BoundaryGluing

namespace Skein

/-- The ideal `I(V) ⊆ ℂ[l^{±1}, m^{±1}]` of Laurent polynomials vanishing on `V ⊆ ℂ* × ℂ*`.
See more: gukov-a-polynomial, Eq. (3.45), p. 32.
Catalogue: qt-def-sl-2-c-casson-invariant. -/
def torusVanishingIdeal (V : Set (ℂˣ × ℂˣ)) : Ideal TorusCoverRing :=
  ⨅ q ∈ V, RingHom.ker (TorusCoverRing.eval q)

/-- The intersection number `#(V ∩ W)` in `ℂ* × ℂ*` with multiplicity:
`dim_ℂ ℂ[l^{±1}, m^{±1}] / (I(V) + I(W))`, `⊤` if infinite.
See more: gukov-a-polynomial, Eq. (3.45), p. 32.
Catalogue: qt-def-sl-2-c-casson-invariant. -/
def torusIntersectionNumber (V W : Set (ℂˣ × ℂˣ)) : ℕ∞ :=
  Cardinal.toENat
    (Module.rank ℂ (TorusCoverRing ⧸ (torusVanishingIdeal V ⊔ torusVanishingIdeal W)))

/-- The `SL(2, ℂ)` Casson invariant `λ_{SL(2,ℂ)}(M) = #(L₊ ∩ L₋)` of `M = M₁ ∪_{T²} M₂`, where `L±`
is the eigenvalue locus of `(π₁(M±), m±, ℓ±)`, `m±, ℓ±` the images of the meridian and longitude
of the common torus `T²`.

This is Gukov's number, for which all intersection points in `ℂ* × ℂ*` count: also those that come
from reducible representations, and a pair of eigenvalues and its inverse as two.  It is `1` for the
3-sphere, as in Gukov's example.  The invariant of Curtis is another one: it counts the characters
of irreducible representations alone, each once, and is `0` for the 3-sphere.
See more: gukov-a-polynomial, Eq. (3.45), p. 32; example, p. 33.
Catalogue: qt-def-sl-2-c-casson-invariant. -/
def sl2CassonInvariant {π₁ π₂ : Type*} [Group π₁] [Group π₂] (m₁ ℓ₁ : π₁) (m₂ ℓ₂ : π₂) : ℕ∞ :=
  torusIntersectionNumber (eigenvalueLocus m₁ ℓ₁) (eigenvalueLocus m₂ ℓ₂)

end Skein
