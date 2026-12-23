/-
The triangulated exterior of a link in the 1-skeleton of a triangulated three-sphere.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Published2.InducedSubcomplex

/-!
# The triangulated exterior of a link

A link that is a subcomplex of a triangulated three-sphere has a regular neighbourhood made of
simplices of the second barycentric subdivision.  What is left of the sphere when its interior is
removed is the exterior of the link.

## Main definitions

* `Published2.LinkExterior.complex T L`: the exterior of `L` in `T`, as a simplicial complex.
-/

namespace Published2.LinkExterior

open DefectTQFT

/-- The **exterior** of a link `L` that lies in the 1-skeleton of a triangulation `T` of the
three-sphere, with its triangulation.  It is what remains of the second barycentric subdivision of
`T` when all open simplices are deleted whose closure meets `L`; they form an open regular
neighbourhood of `L`.  So the exterior consists of the simplices that have no vertex on `L`.

See more: hass-lagarias-pippenger-complexity p.9
Convention: the definition is written for any complex `T` and any subcomplex `L`. A vertex of the second subdivision is a chain of simplices of `T`, and it lies on `L` when they are simplices of `L`. -/
def complex {V : Type*} (T L : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (Finset (Finset V)) :=
  inducedSubcomplex (barycentricSubdivision (barycentricSubdivision T))
    {v | v ∉ barycentricSubdivision L}

end Published2.LinkExterior
