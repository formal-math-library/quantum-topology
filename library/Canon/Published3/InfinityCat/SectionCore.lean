/-
The space of the sections of a map of simplicial sets that have a given property.
-/
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.FullSubcomplex

/-!
# Spaces of sections

The sections of a fibration of infinity-categories form an infinity-category.  The sections with a
given property, such as the coCartesian ones, span a full subcategory of it, and its largest Kan
complex is the space of these sections.  A family of sections with the property, parametrised by a
simplicial set `B`, is a map from `B` to this space.

## Main definition

* `Published3.sectionCore q P`: the space of the sections of `q` with the property `P`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace Published3

variable {K X : SSet.{u}}

/-- The **space of the sections of `q : X ⟶ K` with the property `P`**: the largest Kan complex in
the full subcategory of the infinity-category of sections of `q` that the sections with the property
span.  It consists of the simplices all of whose vertices have the property and all of whose edges
are equivalences.

See more: standard notion (the largest Kan complex of a full subcategory of an infinity-category)
See more: lurie-htt p.172
Convention: defined for every map `q` and every property of sections; Lurie has a Cartesian fibration, and the maps that preserve the marked edges. -/
noncomputable def sectionCore (q : X ⟶ K) (P : Set (K ⟶ X)) :
    (InfinityCat.sectionSpace q : SSet.{u}).Subcomplex :=
  InfinityCat.core (InfinityCat.sectionSpace q) ⊓
    InfinityCat.fullSubcomplex (InfinityCat.sectionSpace q)
      {v | (InfinityCat.homVertexEquiv K X).symm v.1 ∈ P}

end Published3
