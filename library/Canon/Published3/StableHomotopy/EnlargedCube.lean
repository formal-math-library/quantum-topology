/-
The diagram on the enlarged cube that a spatial refinement determines.
-/
import Canon.Burnside.Realization

/-!
# The diagram of a spatial refinement on the enlarged cube

A spatial refinement of a diagram in the Burnside category, of the shape of the cube `2^n`, is a
homotopy coherent diagram of wedges of spheres on the cube.  With a one-point space at the further
object `∗` of the enlarged cube `2^n_+` it becomes a diagram on `2^n_+`.  The homotopy colimit of
that diagram is the space of which the realisation is a formal desuspension.

## Main definitions

* `Published3.enlargedCubeDiagram R`: the diagram on `2^n_+` of the spatial refinement `R`.
-/

universe u

open CategoryTheory Burnside

namespace Published3

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}

/-- The pointed spaces of the diagram on the enlarged cube: the wedge of the spheres `S^k` over the
set `F v` at a vertex `v` of the cube, and the one-point space at the further object `∗`. -/
def enlargedCubeSpace (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
    (k : ℕ) (x : CubePlus n) : PointedTopCat.{u} :=
  PointedTopCat.of (CubePlus.Space (fun v => BoxMap.Wedge (F.obj ⟨v⟩).carrier k) x)
    (CubePlus.Space.base (fun _ => BoxMap.Wedge.base) x)

/-- **The diagram on the enlarged cube** of a `k`-dimensional spatial refinement `R` of a
cube-shaped diagram `F` in the Burnside category.  At a vertex `v` of the cube it has the wedge of
the spheres `S^k` over the set `F v`, at the further object `∗` a single point.  Between vertices of
the cube its maps are those of `R`, families of disjoint box maps, and every map to `∗` is constant.

See more: lawson-lipshitz-sarkar-burnside p.46 -/
def enlargedCubeDiagram (R : SpatialRefinement F k) :
    HomotopyCoherentDiagram (fun x => (enlargedCubeSpace F k x).right)
      fun x => (enlargedCubeSpace F k x).pt :=
  CubePlus.extend R.diagram

end Published3
