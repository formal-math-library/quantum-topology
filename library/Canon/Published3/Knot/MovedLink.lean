/-
The image of a link under an ambient isotopy.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Images of links under ambient isotopies

An ambient isotopy of `ℝ³`, or of another manifold, carries each link along.  The link at which a
given link arrives is again a link, and two links are ambient isotopic when one of them arrives at
the other.

## Main definition

* `Published2.AmbientIsotopy.movedLink`: the image of a link under an ambient isotopy.
-/

open scoped Manifold ContDiff

namespace Published2

namespace AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- The *image of the link* `L` under the ambient isotopy `ψ`: the link to which `ψ` has carried `L`
at the time `1`.  Its components are the curves of `L` followed by the diffeomorphism at the time
`1`.

See more: cdm-vassiliev-book p.20
Convention: the source states this for knots in `ℝ³`; here `L` is a link with any number of components in any Hausdorff smooth manifold. -/
noncomputable def movedLink (ψ : AmbientIsotopy I M) (L : Knot.Link I M n) : Knot.Link I M n :=
  L.mapDiffeo (ψ.stage 1)

end AmbientIsotopy

end Published2
