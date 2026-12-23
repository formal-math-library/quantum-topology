/-
Embeddings of a neighbourhood of a set of an oriented manifold.
-/
import Canon.Manifold.Orientation

/-!
# Embeddings near a set

## Main definitions

* `Published2.GraphsIn.EmbedsNear o o' f K`: near the set `K` the map `f` is an embedding of
  oriented manifolds of the same dimension.
-/

namespace Published2.GraphsIn

open Set
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-- The map `f : M → M'` between the oriented manifolds `(M, o)` and `(M', o')` embeds a
neighbourhood of the set `K ⊆ M`: there is an open set that contains `K`, on which `f` is smooth
and injective, and at each of its points the differential of `f` is a linear isomorphism that
carries the orientation `o` to `o'`.

See more: standard textbooks
Convention: an embedding between manifolds of the same dimension that preserves orientation; what `f` does away from `K` is of no importance; `K` is meant to be compact, and then `f` is a homeomorphism of a smaller neighbourhood onto its image. -/
def EmbedsNear (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M') (f : M → M')
    (K : Set M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ ContMDiffOn I I' ∞ f U ∧ InjOn f U ∧
    ∀ p ∈ U, o.PreservesAt o' f p

end Published2.GraphsIn
