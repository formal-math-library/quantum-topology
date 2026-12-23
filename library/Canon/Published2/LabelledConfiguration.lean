/-
Configurations of points with labels, as a simplicial set.
-/
import Canon.Published2.SmoothSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Labelled configurations

A configuration with labels in a space `X` is a finite set of distinct points of `ℝ^d`, each of
which carries a point of `X`.  For a simplicial set `X` such configurations form a simplicial set:
its `q`-simplices are the configurations that move smoothly over the standard `q`-simplex, each of
the points with a `q`-simplex of `X`.

The points may be sorted into the boxes of a grid, with `k i` intervals in the direction `i`.  The
grid itself is not fixed: the boxes only say which points come before which others in the
directions of the axes.  Such configurations are the families of composable elements of the
configurations, which can be put side by side in `d` directions.

## Main definitions

* `Published2.LabelledConfiguration.Simplex X k q`: the `q`-simplices.
* `Published2.LabelledConfiguration.Simplex.pull`: the structure maps.
* `Published2.LabelledConfiguration.space X k`: the simplicial set of labelled configurations.
-/

open CategoryTheory Simplicial
open scoped Manifold

universe u

namespace Published2.LabelledConfiguration

variable {d : ℕ} (X : SSet.{u}) (k : Fin d → ℕ)

/-- A **labelled point** of a configuration: a point of `ℝ^d` that moves smoothly over the
`q`-simplex, with its label and its box.

Original citation: Segal, Configuration-spaces and iterated loop-spaces.
See more: standard notion (Kranhold, Configuration spaces of clusters as E_d-algebras, arXiv:2104.02729,
Section 1 (after Segal, 1973): finite sets of points of `ℝ^d` with labels in a space)
See more: standard textbooks
Convention: a smooth singular `q`-simplex of `ℝ^d` with a `q`-simplex of the simplicial set of labels; with one box a point and its label, the sources' case; the boxes are an addition. -/
@[ext]
structure MovingPoint (q : ℕ) where
  /-- The place of the point at each point of the simplex. -/
  place : SmoothSimplex.Simplex 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) q
  /-- The label. -/
  label : X _⦋q⦌
  /-- The box of the point: in each direction one of the `k i` intervals. -/
  box (i : Fin d) : Fin (k i)

/-- A **family of labelled configurations** over the standard `q`-simplex: finitely many moving
points of `ℝ^d` with labels in `X`, at distinct places at every point of the simplex, and sorted
into the boxes of a grid.  A point whose box comes before that of another in the direction `i` has
the smaller `i`-th coordinate.

Original citation: Segal, Configuration-spaces and iterated loop-spaces.
See more: standard notion (Kranhold, Configuration spaces of clusters as E_d-algebras, arXiv:2104.02729,
Section 1 (after Segal, 1973): finite sets of points of `ℝ^d` with labels in a space)
See more: standard textbooks
Convention: configurations of points of `ℝ^d` with labels in a simplicial set, as the smooth singular simplices of the space of configurations; with `k i = 1` for all `i` there is one box and no condition on the coordinates, the sources' case; the boxes are an addition. -/
@[ext]
structure Simplex (q : ℕ) where
  /-- The moving points. -/
  points : Set (MovingPoint X k q)
  /-- There are finitely many points. -/
  finite_points : points.Finite
  /-- Distinct points never meet. -/
  place_ne : ∀ p ∈ points, ∀ p' ∈ points, p ≠ p' → ∀ s, p.place.1 s ≠ p'.place.1 s
  /-- The boxes order the coordinates. -/
  place_lt : ∀ p ∈ points, ∀ p' ∈ points, ∀ i, p.box i < p'.box i →
    ∀ s, p.place.1 s i < p'.place.1 s i

variable {X k} {q r : ℕ}

/-- The restriction of a moving point along a monotone map of the vertices of simplices. -/
noncomputable def MovingPoint.pull (f : ⦋r⦌ ⟶ ⦋q⦌) (p : MovingPoint X k q) :
    MovingPoint X k r where
  place := Manifold.SmoothSimplex.comap f.toOrderHom p.place
  label := X.map f.op p.label
  box := p.box

private theorem MovingPoint.pull_id (p : MovingPoint X k q) : p.pull (𝟙 ⦋q⦌) = p := by
  ext1
  · exact Manifold.SmoothSimplex.comap_id p.place
  · exact X.map_id_apply _ p.label
  · rfl

private theorem MovingPoint.pull_comp {q r t : ℕ} (f : ⦋r⦌ ⟶ ⦋q⦌) (g : ⦋t⦌ ⟶ ⦋r⦌)
    (p : MovingPoint X k q) : p.pull (g ≫ f) = (p.pull f).pull g := by
  ext1
  · exact (Manifold.SmoothSimplex.comap_comap f.toOrderHom g.toOrderHom p.place).symm
  · exact X.map_comp_apply f.op g.op p.label
  · rfl

/-- The **structure maps** of the labelled configurations: a monotone map of the vertices of the
`r`-simplex to those of the `q`-simplex has an affine extension, along which the places of the
points are restricted; the labels are carried along by the structure map of `X`.

See more: standard textbooks -/
noncomputable def Simplex.pull (f : ⦋r⦌ ⟶ ⦋q⦌) (c : Simplex X k q) : Simplex X k r where
  points := MovingPoint.pull f '' c.points
  finite_points := c.finite_points.image _
  place_ne := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h s
    exact c.place_ne p hp p' hp' (fun e => h (congrArg _ e)) _
  place_lt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ i h s
    exact c.place_lt p hp p' hp' i h _

variable (X k) in
/-- The **space of labelled configurations**, a simplicial set: finitely many distinct points of
`ℝ^d` with labels in `X`, sorted into the boxes of a grid.

Original citation: Segal, Configuration-spaces and iterated loop-spaces.
See more: standard notion (Kranhold, Configuration spaces of clusters as E_d-algebras, arXiv:2104.02729,
Section 1 (after Segal, 1973): finite sets of points of `ℝ^d` with labels in a space)
See more: standard textbooks
Convention: the disjoint union over the numbers of points, in the cartesian category of simplicial sets; with `k i = 1` for all `i` there is one box, the sources' case; the boxes are an addition, with which these are the families of configurations that can be put side by side. -/
noncomputable def space : SSet.{u} where
  obj n := Simplex X k n.unop.len
  map f := TypeCat.ofHom (Simplex.pull f.unop)
  map_id n := by
    ext c : 3
    exact Simplex.ext ((Set.image_congr fun p _ => MovingPoint.pull_id p).trans (Set.image_id' _))
  map_comp f g := by
    ext c : 3
    exact Simplex.ext ((Set.image_congr fun p _ => MovingPoint.pull_comp f.unop g.unop p).trans
      (Set.image_comp (MovingPoint.pull g.unop) (MovingPoint.pull f.unop) c.points))

end Published2.LabelledConfiguration
