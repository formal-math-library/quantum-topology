import Canon.Sutured.Basic

/-!
# The sutures and the two closed parts of the boundary of a sutured manifold

The sutures of a sutured manifold are the cores of its annuli. They cut the boundary into two
compact surfaces, the positive and the negative part, which meet in the sutures: each consists of
`R₊` or `R₋` and of the adjacent halves of the annuli.

## Main definitions

* `Published2.SuturedManifold.sutures γ`: the union of the sutures.
* `Published2.SuturedManifold.positivePart γ`, `Published2.SuturedManifold.negativePart γ`: the two
  compact parts of the boundary, which meet in the sutures.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o)

/-- The union `s(γ)` of the **sutures** of a sutured manifold, the core circles of its annuli.

See more: juhasz-holomorphic-discs-sutured p.2 ; ni-knot-floer-fibred p.4 -/
def sutures : Set M :=
  ⋃ i, range (γ.suture i)

/-- The **positive part** of the boundary of a sutured manifold, taken closed up to the sutures: the
compact surface `R₊(M)` that the sutures bound, where the transverse orientation points out of `M`.
It consists of `R₊` and of the halves of the annuli between `R₊` and the sutures.

See more: lackenby-certification-knottedness p.7
Convention: the sutured manifold is one with annuli, as for Gabai; the source's sutures are their cores, and each half of an annulus goes to its side. Gabai's tori, which the source does not have, lie in neither part. -/
def positivePart : Set M :=
  γ.rPlus ∪ ⋃ i, γ.collar i '' {p | p.2 ∈ Icc (0 : ℝ) 1}

/-- The **negative part** of the boundary of a sutured manifold, taken closed up to the sutures: the
compact surface `R₋(M)` that the sutures bound, where the transverse orientation points into `M`.
It consists of `R₋` and of the halves of the annuli between `R₋` and the sutures.

See more: lackenby-certification-knottedness p.7
Convention: the sutured manifold is one with annuli, as for Gabai; the source's sutures are their cores, and each half of an annulus goes to its side. Gabai's tori, which the source does not have, lie in neither part. -/
def negativePart : Set M :=
  γ.rMinus ∪ ⋃ i, γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 0}

end Published2.SuturedManifold
