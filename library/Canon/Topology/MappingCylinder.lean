/-
The mapping cylinder of a map, in particular of a homeomorphism of a surface.
-/
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.UnitInterval

/-!
# Mapping cylinders

The *mapping cylinder* of a map `f : X → Y` between topological spaces is the space obtained
from the disjoint union of the cylinder `[0, 1] × X` and a separate copy of `Y` by gluing the end
`{1} × X` of the cylinder to `Y` along `f`: the point `(1, x)` is identified with `f x`.

For a surface `Σ` and a homeomorphism `ϕ : Σ → Σ` that represents a mapping class, this is the
mapping cylinder `M_ϕ` of the mapping class: a cylinder over `Σ` whose end at `1` is marked by
`ϕ`, a three-manifold with boundary.

## Main definition

* `MappingCylinder f`: the mapping cylinder of `f`, a topological space.
-/

universe u v

variable {X : Type u} {Y : Type v}

/-- The gluing relation of the mapping cylinder of `f : X → Y` on the disjoint union of the
cylinder `[0, 1] × X` and `Y`: the point `(1, x)` of the cylinder is related to the point `f x`
of `Y`, for every point `x` of `X`, and nothing else is related. -/
def MappingCylinder.Rel (f : X → Y) (a b : unitInterval × X ⊕ Y) : Prop :=
  ∃ x, a = Sum.inl (1, x) ∧ b = Sum.inr (f x)

/-- The **mapping cylinder** `M_f` of a map `f : X → Y` between topological spaces: the quotient
of the disjoint union of the cylinder `[0, 1] × X` and a separate copy of `Y` by the relation
that identifies, for every point `x` of `X`, the point `(1, x)` of the cylinder with the point
`f x` of the copy of `Y`, with the quotient topology.  The space is bundled, so that the
definition carries its topology; it is used as a type through the coercion of `TopCat` to types.

For a homeomorphism `ϕ` of a surface `Σ` that represents a mapping class this is the mapping
cylinder `M_ϕ = ([0, 1] × Σ) ∪ Σ` of the mapping class.

See more: detcherry-kalfagianni-gromov-norm p.10
Convention: the map may be any function between topological spaces; the source's case is a homeomorphism of a surface representing a mapping class, and isotopic homeomorphisms give homeomorphic cylinders. The cylinder is the product of the unit interval and the source, glued at parameter one. -/
def MappingCylinder [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : TopCat.{max u v} :=
  TopCat.of (Quot (MappingCylinder.Rel f))
