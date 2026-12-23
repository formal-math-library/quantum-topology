import Canon.Lemmas.Links2.GraphHomology.Faces
import Canon.Published2.GraphHomology.Map
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The first homology of the closed surface of a fat graph

A fat graph lies on a closed oriented surface that it cuts into discs, its faces, so vertices, edges
and faces are the cells of the surface.

## Main definitions

* `Published2.GraphHomology.faceBoundary R Γ`: the boundary map from the chains of degree two, the
  sums of faces, to the cycles of the graph.
* `Published2.GraphHomology.ClosedHomology R Γ`: the first homology of the closed surface.
* `Published2.GraphHomology.closedMap R f h`: the map on it that a map of fat graphs induces.
-/

noncomputable section

namespace Published2.GraphHomology

variable {V L W K : Type*} (R : Type*) [CommRing R]

/-- The boundary map of the closed surface of a fat graph `Γ`, from the chains of degree two, the
sums `∑ a(F) F` of faces, to the cycles of the graph: the boundary of a face is the sum of the links
on its boundary walk.  So the boundary of `∑ a(F) F` has at a link the coefficient of the face whose
boundary walk runs along the link minus that of the face whose boundary walk runs along the reversed
link.

See more: Friedl, Algebraic topology I-VI, Chapter 48; Wikipedia, Cellular homology
Convention: the faces are those of `Published2.FatGraph.Face`, oriented by their boundary walks; the face of a vertex without links has boundary zero. -/
def faceBoundary (Γ : FatGraph V L) : (FatGraph.Face Γ → R) →ₗ[R] cycles R Γ.toLinkGraph where
  toFun a := ⟨fun i => a (FatGraph.faceOf Γ i) - a (FatGraph.faceOf Γ (Γ.reverse i)),
    sub_faceOf_mem_cycles Γ a⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_sub_add_comm ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => (mul_sub ..).symm)

/-- The first homology of the closed surface of a fat graph `Γ`, which is obtained from the graph by
gluing a disc into each boundary walk: the cycles of the graph modulo the boundaries of the faces.

See more: Friedl, Algebraic topology I-VI, Chapter 48; Wikipedia, Cellular homology -/
abbrev ClosedHomology (Γ : FatGraph V L) : Type _ :=
  cycles R Γ.toLinkGraph ⧸ LinearMap.range (faceBoundary R Γ)

/-- The map on the first homology of the closed surfaces of two fat graphs that a map `f` of the
graphs induces when it carries the boundary of every face to a combination of boundaries of faces,
as it does when it extends to a map of the surfaces.

See more: Friedl, Algebraic topology I-VI, Chapter 48; Wikipedia, Cellular homology -/
def closedMap {Γ : FatGraph V L} {Δ : FatGraph W K} (f : GraphMap Γ.toLinkGraph Δ.toLinkGraph)
    (h : LinearMap.range (faceBoundary R Γ) ≤
      (LinearMap.range (faceBoundary R Δ)).comap (cycleMap R f)) :
    ClosedHomology R Γ →ₗ[R] ClosedHomology R Δ :=
  Submodule.mapQ _ _ (cycleMap R f) h

end Published2.GraphHomology
