/-
The barycentric subdivision of a complex of polytopes.
-/
import Canon.Lemmas.Links3.Convex.PolytopalComplex

/-!
# Barycentric subdivision

The order complex of the cells of a polytopal complex subdivides the complex: a vertex stands for
the centre of a cell, and a simplex is the convex hull of the centres of a chain of cells.

## Main definitions

* `Published3.barycentricSubdivision hP`: the homeomorphism from the order complex of the cells onto
  the complex.
-/

namespace Published3

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
  {P : ι → Set E}

/-- The **barycentric subdivision** of a finite polytopal complex: the homeomorphism from the order
complex of its cells onto the union of its polytopes.  The vertices of the order complex go to the
centres of the cells, and the map is affine on the simplices.

See more: brady-mccammond-braids-posets-orthoschemes p.5
Convention: points of the order complex are weights on chains of cells; the centre of a cell is the mean of its vertices. -/
noncomputable def barycentricSubdivision (hP : IsPolytopalComplex P) :
    chainWeights (polytopeCells P) ≃ₜ (⋃ i, P i : Set E) :=
  haveI := hP.finite_cells.to_subtype
  haveI := isCompact_iff_compactSpace.1 (isCompact_chainWeights (Q := polytopeCells P))
  Continuous.homeoOfEquivCompactToT2 (f := hP.bijOn_chainPoint.equiv chainPoint)
    ((continuous_chainPoint.comp continuous_subtype_val).subtype_mk _)

end Published3
