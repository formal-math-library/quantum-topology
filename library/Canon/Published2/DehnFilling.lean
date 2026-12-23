/-
The maps that exhibit a space as a Dehn filling.
-/
import Canon.Manifold3.DehnFilling

/-!
# The maps of a Dehn filling

A Dehn filling of a 3-manifold `N` consists of `N` and of solid tori attached to boundary tori of
`N`. `Manifold3.IsDehnFilling` says that a space is of this kind; here the inclusions of `N` and of
the solid tori are part of the data.

* `Published2.DehnFilling.IsFillingBy T c j g`: the map `j` of `N` and the maps `g i` of solid tori
  exhibit their common target as the Dehn filling of `N` along the tori `T i` with the slopes `c i`.
-/

namespace Published2.DehnFilling

/-- The maps `j : N → M` and `g i : D² × S¹ → M` exhibit the space `M` as the Dehn filling of the
3-manifold `N` along the components `T i` of its boundary with the slopes given by the simple closed
curves `c i` on them: `j` and the `g i` embed `N` and disjoint solid tori as closed subsets that
cover `M`, the `i`-th solid torus meets `N` exactly in `T i`, which is its boundary torus, and its
meridian `∂D² × {1}` is the curve `c i`, so that `c i` bounds a disc in `M`.

See more: purcell-hyperbolic-knot-theory p.119
Convention: several tori may be filled at once; a slope is given by a parametrised simple closed curve of its isotopy class. -/
structure IsFillingBy {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] (T : ι → Set N) (c : ι → Circle → N) (j : N → M)
    (g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M) : Prop where
  /-- The space that is filled is a 3-manifold, possibly with boundary. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 N
  /-- Each `T i` is a component of the boundary. -/
  exists_eq_component (i : ι) : ∃ x ∈ TopManifold.boundary 3 N,
    T i = connectedComponentIn (TopManifold.boundary 3 N) x
  /-- The maps attach solid tori along the `T i` with meridians `c i`. -/
  isGluing : Manifold3.IsDehnFillingGluing j g T c

end Published2.DehnFilling
