/-
Surgery on an oriented manifold along several disjoint framed spheres at once.
-/
import Canon.Manifold.Surgery

/-!
# Surgery along a family of disjoint framed spheres

Surgery along a framed sphere `S : Sᵏ × Dᵐ ↪ M` takes the interior of its image out of the
oriented manifold `M` and glues in the handle `Dᵏ⁺¹ × Sᵐ⁻¹`.  When finitely many framed spheres
have pairwise disjoint images, these surgeries do not interfere and can be made simultaneously.
On a closed oriented surface and for framed circles `S¹ × D¹`, which are disjoint bands, this
cuts the surface along the core of each band and closes each of the two new boundary circles
with a disc.

The result is determined up to orientation-preserving diffeomorphism, so the file defines the
relation between a family of framed spheres and the oriented manifolds that result from it.  For
one framed sphere it is `Manifold.FramedSphere.Embedding.IsSurgery`.

## Main definition

* `Published2.Surgery.IsFamilySurgery S o'`: the manifold oriented by `o'` is the result of
  simultaneous surgery along the framed spheres `S a`.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.Surgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : Manifold.Orientation I M}

/-- The manifold `N` oriented by `o'` is the result of **simultaneous surgery** on the oriented
manifold `M` along a finite family of framed spheres `S a : Sᵏ × Dᵐ ↪ M`, whose dimensions
`k` and `m` may depend on `a`.  The images of the framed spheres are pairwise disjoint; the
interior of each image is removed, and a handle `Dᵏ⁺¹ × Sᵐ⁻¹` is glued in instead along
`Sᵏ × Sᵐ⁻¹` by `S a`, with corners smoothed.

Precisely, there are subsets `B a` of `N` and a map `i : N → M` such that

* `B a` is the belt sphere `{0} × Sᵐ⁻¹` of a handle glued along `S a` in the sense of
  `Manifold.FramedSphere.Embedding.IsBeltSphere`, and `i` carries it into the core
  `S a (Sᵏ × {0})`;
* `i` restricts to an orientation-preserving diffeomorphism of the complement of all the belt
  spheres onto the complement of all the cores.

See more: zemke-link-cobordisms-functoriality p.41
See more: juhasz-tqft-via-surgery p.3
See more: juhasz-tqft-via-surgery p.2
Convention: a relation with an oriented Hausdorff manifold `N` modelled as `M`, surgery being defined up to oriented diffeomorphism; handles and smoothed corners as in `Manifold.FramedSphere.IsSurgery`; `i` sends belt spheres into cores, to keep handles apart; the second source's symbols `0`, `∅` are left out. -/
def IsFamilySurgery [T2Space N] {ι : Type*} [Finite ι] {k m : ι → ℕ}
    (S : ∀ a, Manifold.FramedSphere.Embedding o (k a) (m a)) (o' : Manifold.Orientation I N) :
    Prop :=
  (Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun)) ∧
    ∃ (i : N → M) (B : ι → Set N),
      (∀ a, (S a).IsBeltSphere i (B a) ∧ MapsTo i (B a) (S a).core) ∧
        IsLocalDiffeomorphOn I I ∞ i (⋃ a, B a)ᶜ ∧ InjOn i (⋃ a, B a)ᶜ ∧
          (∀ y ∈ (⋃ a, B a)ᶜ, o'.PreservesAt o i y) ∧
            i '' (⋃ a, B a)ᶜ = (⋃ a, (S a).core)ᶜ

end Published2.Surgery
