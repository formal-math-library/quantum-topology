/-
Locally bicollared subsets of a space.
-/
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Locally bicollared subsets

A subset of a space is bicollared when it is the middle level of a product neighbourhood, and
locally bicollared when it is covered by relatively open pieces that are.  A sphere in Euclidean
space is bicollared; a Möbius band in a solid torus is locally bicollared and not bicollared.

## Main definitions

* `Published2.LocallyFlat.IsLocallyBicollared S`: the subset `S` is locally bicollared.
-/

namespace Published2.LocallyFlat

variable {X : Type*} [TopologicalSpace X]

/-- The subset `S` of a space `X` is *locally bicollared*: every point of `S` lies in a relatively
open piece `S ∩ U` of `S` that is bicollared in `X`, that is, there is an open embedding of
`(S ∩ U) × ℝ` into `X` that is the identity of `S ∩ U` on the level zero
(`ContinuousMap.Bicollar`, for the inclusion of `S ∩ U`).

See more: standard notion (Licht, Constructing collars in paracompact Hausdorff spaces and Lipschitz estimates,
arXiv:2308.12365; Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray and Ruppik,
Topological manifolds, Section 6 (after Brown, 1962))
Convention: the bicollar of a piece is parametrised by the line, which is homeomorphic to Brown's interval `(-1, 1)`; `S` need not be closed, and the empty subset is locally bicollared. -/
def IsLocallyBicollared (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    Nonempty (ContinuousMap.Bicollar
      (⟨Subtype.val, continuous_subtype_val⟩ : C((S ∩ U : Set X), X)))

end Published2.LocallyFlat
