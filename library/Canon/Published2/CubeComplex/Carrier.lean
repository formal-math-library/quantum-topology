/-
The centre of a cube and the carrier of a point in a cube complex.
-/
import Canon.Topology.CubeComplex

/-!
# Centres of cubes and carriers of points

The space of a cube complex is the disjoint union of its open cubes, the images of the interiors of
the unit cubes under the characteristic maps.

## Main definitions

* `Published2.CubeComplex.centre K e`: the centre of the cube `e`.
* `Published2.CubeComplex.carrier K x`: the cube whose open cube contains the point `x`.
-/

universe u

noncomputable section

namespace Published2.CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The **centre**, or barycentre, of a cube of a cube complex: the image of the point
`(1/2, …, 1/2)` of the unit cube under the characteristic map of the cube.

See more: standard textbooks -/
def centre {n : ℕ} (e : K.cell n) : X :=
  K.map e fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

/-- The **carrier** of a point `x` of a cube complex: the only cube, of any dimension, whose open
cube contains `x`.

See more: standard textbooks -/
def carrier (x : X) : Σ n, K.cell n :=
  ⟨_, (K.existsUnique_interior x).choose.2.1⟩

end Published2.CubeComplex
