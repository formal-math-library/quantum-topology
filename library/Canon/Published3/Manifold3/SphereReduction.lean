/-
The maps that cut a 3-manifold along 2-spheres and cap off, and adequate collections of 2-spheres.
-/
import Canon.Manifold3.Irreducible

/-!
# Surgery along 2-spheres and adequate collections

A 3-manifold is cut along disjoint 2-spheres, and the new boundary spheres are capped off by balls.
The collection of the spheres is adequate when this leaves irreducible pieces.  These are the
irreducible summands of the manifold, and 3-spheres.

Here the surgery is given with the map `f : M → N` from the manifold to the result, which is an
embedding off the spheres.  So conditions on the two manifolds, for instance that the surgery
preserves orientations or is smooth or leaves the boundary fixed, can be stated as conditions on
`f`.  For the result alone see `Published3.IsSphereSurgery`.

## Main definitions

* `Published3.IsSphereSurgeryMap c f`: surgery along the 2-spheres with the collars `c`.
* `Published3.IsAdequateCollection c f`: surgery that leaves irreducible pieces.
-/

open Metric Set Topology

namespace Published3

variable {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The union of the 2-spheres along which the space `M` is cut: the spheres at height zero in the
collars `c i : S² × ℝ → M`. -/
def cutSpheres (c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) : Set M :=
  ⋃ i, range fun x => c i (x, 0)

/-- The map `f : M → N` is that of **surgery along disjoint 2-spheres** in the 3-manifold `M`: the
manifold `N` is `M` cut along the spheres, with every new boundary sphere capped off by a ball.

There are finitely many spheres, at height zero in the disjoint collars `c i : S² × ℝ → M`.  Off the
spheres `f` is an open embedding.  It sends each of the two sides `S² × (0, ∞)` and `S² × (-∞, 0)`
of each sphere onto an open ball of `N` without its centre, the distance from the sphere becoming
the distance from the centre.  The centres are the only points of `N` that do not come from points
of `M` off the spheres.

See more: cfw-positivity-universal-pairing p.13; bcgp-non-semisimple-tqft p.4
Convention: the spheres have collars on both sides, as smooth spheres do; the manifold cut along them is `M` without the spheres, so that a ball is glued in as a centre with an open collar around it; the values of `f` on the spheres play no part. Stated for all spaces `M` and `N`. -/
structure IsSphereSurgeryMap (c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M)
    (f : M → N) : Prop where
  /-- There are finitely many spheres. -/
  finite : Finite ι
  /-- The collars are open subsets of `M`. -/
  isOpenEmbedding_collar : ∀ i, IsOpenEmbedding (c i)
  /-- The collars are disjoint. -/
  disjoint_collar : Pairwise fun i j => Disjoint (range (c i)) (range (c j))
  /-- Off the spheres the map is an open embedding. -/
  isOpenEmbedding_compl : IsOpenEmbedding ((cutSpheres c)ᶜ.domRestrict f)
  /-- The sides of the spheres become punctured balls, and nothing is added to them but the
  centres. -/
  exists_ball : ∃ b : ι × Bool → EuclideanSpace ℝ (Fin 3) → N, (∀ k, IsOpenEmbedding (b k)) ∧
    (∀ i (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
      b (i, true) (t • x) = f (c i (x, t)) ∧ b (i, false) (t • x) = f (c i (x, -t))) ∧
    (f '' (cutSpheres c)ᶜ)ᶜ = range fun k => b k 0

/-- The 2-spheres with the collars `c` are an **adequate collection** in the 3-manifold `M`: the
manifold `N` that results from surgery along them, by the map `f : M → N`, is irreducible.  The
components of `N` are the labels of the vertices of the sum graph of the spheres, and so all of them
are irreducible.  They may be 3-spheres.

See more: cfw-positivity-universal-pairing p.13 -/
structure IsAdequateCollection (c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M)
    (f : M → N) : Prop extends IsSphereSurgeryMap c f where
  /-- The result of the surgery is irreducible. -/
  isIrreducible : Manifold3.IsIrreducible N

end Published3
