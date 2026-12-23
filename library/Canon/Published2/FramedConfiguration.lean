import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Configurations of framed points

A framed point of a manifold is a point with a non-zero tangent vector.  The endpoints of the
strands of a framed tangle, or of the ribbons of a ribbon graph, are such points, and strands that
run monotonically upwards trace a path of configurations of them.

## Main definitions

* `Published2.FramedConfiguration.space I M ι`: the ordered configurations of framed points of the
  manifold `M`, indexed by `ι`.
-/

namespace Published2.FramedConfiguration

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The **ordered configuration space of framed points** of the manifold `M`.  A framed point is a
point with a non-zero tangent vector, and a configuration is a family of framed points, indexed by
`ι`, that sit at pairwise distinct points of `M`.

See more: bcgp-non-semisimple-tqft p.10 ; ayala-francis-primer p.35
Convention: a framing is one non-zero tangent vector, as BCGP have it, and not a basis of the tangent space, as in Ayala–Francis; the points are ordered by the index set, which need not be finite, and carry neither signs nor colours; `M` may be any manifold, where BCGP have a surface. -/
def space [IsManifold I 1 M] (ι : Type*) : Set (ι → TangentBundle I M) :=
  {x | (Function.Injective fun i => (x i).proj) ∧ ∀ i, (x i).snd ≠ 0}

end Published2.FramedConfiguration
