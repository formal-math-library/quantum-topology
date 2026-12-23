/-
Refinements and open maps of conically smooth stratified spaces.
-/
import Canon.Topology.Stratified.Conical.Map
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Refinements and open maps of conically smooth stratified spaces

Besides embeddings, two weaker kinds of conically smooth maps are singled out. A refinement is a
homeomorphism that cuts strata into smaller ones: it need not reflect the stratifications, but
each stratum of the source goes isomorphically onto its image. An open map is an open embedding
of spaces that is a refinement onto the open subspace it covers.

The strata are smooth manifolds, whose charts are the cone loci `ℝⁿ × {apex}` of the charts of
the space. So, for a map that is a topological embedding, to send a stratum isomorphically onto
its image is to be an immersion in these charts.

## Main definitions

* `Topology.IsRefinement f`: `f` is a refinement.
* `Topology.IsOpenStratifiedMorphism f`: `f` is an open map of stratified spaces.
-/

open Filter Set

open scoped Topology

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- The map `f` immerses the strata of `X` into those of `Y`: about every point of the cone
locus of a chart of `X` it agrees, in the coordinates of the cone locus of some chart of `Y`,
with a map of Euclidean spaces whose derivative there is injective. -/
def ImmersesStrata (f : X.carrier → Y.carrier) : Prop :=
  ∀ φ ∈ X.charts, ∀ p₀ : EuclideanSpace ℝ (Fin φ.dim),
    ∃ ψ ∈ Y.charts, ∃ (h : EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin ψ.dim))
      (D : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim)),
      (∀ᶠ p in 𝓝 p₀, f (φ.map (p, OpenCone.apex)) = ψ.map (h p, OpenCone.apex)) ∧
        HasFDerivAt h D p₀ ∧ Function.Injective D

/-- A *refinement* of conically smooth stratified spaces: a conically smooth map `f : X → Y`
that is a homeomorphism of the underlying spaces and carries every stratum of `X` isomorphically
onto its image in `Y`.

See more: ayala-francis-cobordism-hypothesis p.7
See more: ayala-francis-cobordism-hypothesis p.7
Convention: strata are smooth manifolds charted by the cone loci of the charts of the space. As `f` is a homeomorphism, a stratum goes isomorphically onto its image exactly when `f` is an immersion on it, which is asked in those charts: near each point of a cone locus of `X`, `f` is a map between the cone-locus coordinates with injective derivative at the point. -/
def IsRefinement (f : X.carrier → Y.carrier) : Prop :=
  IsConicallySmoothMap f ∧ IsHomeomorph f ∧ ImmersesStrata f

/-- An *open map* of conically smooth stratified spaces: a conically smooth map `f : X → Y` that
is an open embedding of the underlying spaces and is a refinement onto the open subspace
`f(X)` of `Y`.

See more: ayala-francis-cobordism-hypothesis p.7
See more: ayala-francis-cobordism-hypothesis p.7
Convention: the image is open and has the structure induced from `Y`, so that a map into it is conically smooth, and immerses strata, exactly when the map into `Y` does; being a refinement onto the image is therefore asked of `f` itself: an open embedding whose restriction to each stratum is an immersion, in the sense of `Topology.IsRefinement`. -/
def IsOpenStratifiedMorphism (f : X.carrier → Y.carrier) : Prop :=
  IsConicallySmoothMap f ∧ IsOpenEmbedding f ∧ ImmersesStrata f

end Topology
