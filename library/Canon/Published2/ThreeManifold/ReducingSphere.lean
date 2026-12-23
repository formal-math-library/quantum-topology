/-
Reducing spheres in 3-manifolds.
-/
import Canon.Manifold3.Irreducible

/-!
# Reducing spheres

A 3-manifold is irreducible if every 2-sphere embedded in it bounds a ball.  A sphere that bounds no
ball shows that the manifold is reducible; it is called a reducing sphere, or an essential sphere.

## Main definition

* `Published2.ThreeManifold.IsReducingSphere S`: the subset `S` of a 3-manifold is a reducing
  sphere.
-/

open Topology

namespace Published2.ThreeManifold

/-- The subset `S` of the 3-manifold `M` is a **reducing sphere**, or essential sphere: a 2-sphere
embedded in `M` that does not bound a ball in `M`.

See more: purcell-hyperbolic-knot-theory p.165
Convention: the embedded 2-spheres are those with a bicollar, as in `Manifold3.IsIrreducible`: the images of `S² × {0}` under open embeddings of `S² × ℝ`. -/
def IsReducingSphere {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  (∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
    IsOpenEmbedding c ∧ (Set.range fun x => c (x, 0)) = S) ∧ ¬ Manifold3.BoundsBall S

end Published2.ThreeManifold
