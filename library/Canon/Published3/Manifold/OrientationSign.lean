import Canon.Lemmas.SingularHomology.LocalMap
import Canon.TopManifold.ROrientation

/-!
# The effect of a map on orientations

An orientation of a manifold chooses a generator of the local homology at each point. A map between
connected oriented manifolds of the same dimension that is an open embedding carries the generators
of the source to those of the target, or all of them to their negatives.

## Main definition

* `Published3.HasOrientationSign μ ν f hf hi u`: the map `f` carries the orientation `μ` to `u ν`,
  for `u = ±1`.
-/

open AlgebraicTopology

universe u

namespace Published3

/-- The map `f` from the `n`-manifold `M` with the orientation `μ` to the `n`-manifold `N` with the
orientation `ν` **has the orientation sign `u`**, for `u = ±1`: at every point `x` of `M` it carries
the generator `μ_x` of the local homology to `u ν_(f x)`. So `f` preserves the orientations if
`u = 1` and reverses them if `u = -1`.

See more: standard notion (Friedl, Algebraic Topology I–VI, §86.4, Definition (4); Cohen, Bundles, Homotopy,
and Manifolds, Definition 1.2)
Convention: `f` is continuous and injective, hence an open embedding; at each point `u` is its local degree. On the empty manifold both signs are possible. -/
def HasOrientationSign {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (μ : TopManifold.ROrientation ℤ n M) (ν : TopManifold.ROrientation ℤ n N) (f : M → N)
    (hf : Continuous f) (hi : Function.Injective f) (u : ℤˣ) : Prop :=
  ∀ x, (homologyAlong.map ℤ f hf hi x n).hom (μ.toFun x).val = (u : ℤ) • (ν.toFun (f x)).val

end Published3
