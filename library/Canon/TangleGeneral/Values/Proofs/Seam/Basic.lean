import Canon.Lemmas.HigherCat.VertexPower
import Canon.HigherCat.HomotopyPullback
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Seams

A seam of a diagram in two directions is a map out of it along which every level is the homotopy
base change of the level of the target along the vertices of the first direction.  Completion in
the first direction is such a map for a plane: it adds objects but changes no space of arrows.

## Main definitions

* `TangleGeneral.Values.vertices Y K`: the objects at the vertices of a level.
* `TangleGeneral.Values.IsSeam c`: the seams.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Values

/-- The vertex `v` of the first entry of `K`, with the vertex `0` of the second. -/
def vertexAt (K : Fin 2 → SimplexCategory) (v : Fin ((K 0).len + 1)) : zeroIndex 2 ⟶ K :=
  Fin.cons (SimplexCategory.const ⦋0⦌ (K 0) v)
    (fun i : Fin 1 => SimplexCategory.const ⦋0⦌ (K i.succ) 0)

variable {Y Z : Local.Diagram 2}

/-- The objects at the vertices of the first direction of the level `K`. -/
def vertices (Y : Local.Diagram 2) (K : Fin 2 → SimplexCategory) :
    Y.obj (op K) ⟶ (vertexPower.obj (op (K 0))).obj (Y.obj (op (zeroIndex 2))) :=
  vertexPower.lift _ fun v => Y.map (vertexAt K v).op

/-- The component of the map to the vertices at one of them. -/
@[reassoc]
theorem vertices_π (Y : Local.Diagram 2) (K : Fin 2 → SimplexCategory)
    (v : Fin ((K 0).len + 1)) :
    vertices Y K ≫ vertexPower.π (op (K 0)) _ v = Y.map (vertexAt K v).op :=
  vertexPower.lift_π _ v

/-- The map to the vertices is natural in the diagram. -/
@[reassoc]
theorem vertices_naturality (c : Y ⟶ Z) (K : Fin 2 → SimplexCategory) :
    c.app (op K) ≫ vertices Z K =
      vertices Y K ≫ (vertexPower.obj (op (K 0))).map (c.app (op (zeroIndex 2))) := by
  refine vertexPower.hom_ext fun v => ?_
  rw [Category.assoc, vertices_π, Category.assoc, vertexPower.map_π, vertices_π_assoc]
  exact (c.naturality _).symm

/-- A seam: every level of the source is the homotopy base change of that of the target along the
objects at the vertices of the first direction. -/
structure IsSeam (c : Y ⟶ Z) : Prop where
  /-- The squares of a level and its vertices are homotopy cartesian. -/
  isHomotopyPullback : ∀ K : Fin 2 → SimplexCategory,
    HigherCat.IsHomotopyPullback (c.app (op K)) (vertices Y K) (vertices Z K)
      ((vertexPower.obj (op (K 0))).map (c.app (op (zeroIndex 2))))

end TangleGeneral.Values
