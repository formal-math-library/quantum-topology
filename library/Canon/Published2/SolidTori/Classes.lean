/-
Homology classes of the meridians and the longitudes of a family of disjoint solid tori.
-/
import Canon.Lemmas.Links2.Homology.CurveClass
import Canon.Published2.SolidTori.Longitude

/-!
# Classes of meridians and longitudes

Let `ν i : S¹ × D² → X` be a family of disjoint solid tori in a space `X`, for instance a tubular
neighbourhood of a link.  The boundary of each solid torus carries two closed curves, the meridian,
which bounds a disc of the solid torus, and the longitude, which runs along the core.  Both lie in
the complement of all the cores, where they have classes in the first homology.

## Main definitions

* `Published2.SolidTori.meridianClass h i`, `Published2.SolidTori.longitudeClass h i`: the classes
  of the meridian and the longitude in the first homology of the complement of the cores.
-/

universe u

open AlgebraicTopology Metric

namespace Published2.SolidTori

variable {X : Type u} [TopologicalSpace X] {ι : Type*} {ν : ι → Circle × closedBall (0 : ℂ) 1 → X}

/-- The class of the meridian of the `i`-th solid torus in the first homology of the complement of
the cores.

See more: motegi-takata-slope-graph-knots p.7
Convention: any family of disjoint solid tori in any space; the complement of the cores stands for the exterior of the tori, which has the same homology.  The meridian over the point `1` of the circle is taken; the others are homotopic to it. -/
noncomputable def meridianClass (h : IsDisjointFamily ν) (i : ι) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of (coresComplement ν)) :=
  Homology.curveClass (meridian h i 1)

/-- The class of the longitude of the `i`-th solid torus in the first homology of the complement of
the cores.

See more: motegi-takata-slope-graph-knots p.7
Convention: any family of disjoint solid tori in any space; the longitude is the one that the parametrisation determines, not the preferred one of the source; the longitudes through the other points of the boundary of the disc are homotopic to it. -/
noncomputable def longitudeClass (h : IsDisjointFamily ν) (i : ι) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of (coresComplement ν)) :=
  Homology.curveClass (longitude h i 1)

end Published2.SolidTori
