/-
Subdivisions of a simplicial complex that leave a subcomplex as it is.
-/
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Relative subdivisions

A subdivision of a geometric simplicial complex relative to a subcomplex leaves the simplices of the
subcomplex undivided.

## Main definition

* `Published2.RelativeSubdivision.IsSubdivisionRel K' K L`: `K'` subdivides `K` relative to `L`.
-/

namespace Published2.RelativeSubdivision

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `L` be a subcomplex of `K`. The complex `K'` is a **subdivision of `K` relative to `L`**, or
modulo `L`: it subdivides `K`, and every simplex of `L` is a simplex of `K'` as well.

See more: standard textbooks -/
def IsSubdivisionRel (K' K L : SimplicialComplex ℝ E) : Prop :=
  K'.IsSubdivisionOf K ∧ L ≤ K ∧ L ≤ K'

end Published2.RelativeSubdivision
