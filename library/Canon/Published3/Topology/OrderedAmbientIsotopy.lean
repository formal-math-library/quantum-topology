import Canon.Published2.AmbientIsotopy.Basic

/-!
# Ambient isotopy of links with numbered components

An ambient isotopy from one link to another that respects the numbers of the components carries the
first component to the first, the second to the second, and so on.

## Main definitions

* `Published3.OrderedAmbientIsotopic I A B`: an ambient isotopy carries every member of the family
  `A` of subsets onto the member of the family `B` with the same index.
-/

namespace Published3

open Published2 (AmbientIsotopy)
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

/-- Two families `A` and `B` of subsets of the manifold `M`, for instance the components of two
links in `ℝ³`, are **ambient isotopic as ordered links** if one ambient isotopy of `M` carries
`A i` onto `B i` for every index `i`.

See more: standard textbooks
Convention: the members of a family are any subsets; the directions of the components of a link are not compared. -/
def OrderedAmbientIsotopic (A B : ι → Set M) : Prop :=
  ∃ φ : AmbientIsotopy I M, ∀ i, φ.stage 1 '' A i = B i

end Published3
