/-
The half-turn that exchanges two discs.
-/
import Canon.FactorizationHomology.Coefficient

/-!
# The half-turn of two discs

Two discs that lie side by side in a disc are exchanged by turning them half-way round one another.
This path of embeddings gives the braiding of an algebra over the little discs.

## Main definition

* `Published2.DiscEmbeddings.halfTurn`: the half-turn, for two planes embedded in the plane as its
  left and its right half.
-/

universe u

open CategoryTheory FactorizationHomology FactorizationHomology.Disk2Op

noncomputable section

namespace Published2.DiscEmbeddings

private theorem braidIsotopy_zero : braidIsotopy 0 = mulMap :=
  PlanesEmbedding.ext' rfl <| funext fun i => funext fun p => by
    change PlaneMap.rot (Real.pi * (0 : ℝ)) (mulMap.map i (PlaneMap.rot (-(Real.pi * (0 : ℝ))) p)) = _
    rw [mul_zero, neg_zero, PlaneMap.rot_zero, id, id]

private theorem braidIsotopy_one : braidIsotopy 1 = swapMap.comp mulMap := by
  refine PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _)
    (funext fun i => funext fun p => ?_)
  change PlaneMap.rot (Real.pi * (1 : ℝ)) (mulMap.map i (PlaneMap.rot (-(Real.pi * (1 : ℝ))) p)) =
    mulMap.map (swapMap.index i) (swapMap.map i p)
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [PlaneMap.rot, mulMap, swapMap, strips, PlaneMap.prod]

/-- The **half-turn** of two discs, a path in the space of embeddings of two planes in the plane.
It starts at the embedding `mulMap` of the first plane as the left half and of the second as the
right half of the plane, and it ends at the same embedding with the two planes exchanged.  On the
way the two discs turn anticlockwise round one another, the first one below the second, while each
of them keeps its direction.

See more: gjs-finiteness-skein-modules p.18 ; bjss-invertible-braided-tensor-categories p.7
Convention: the first disc starts on the left; the discs are the planes `ℝ²`, embedded as open half-planes. -/
def halfTurn : Path mulMap.toHom.{u} (swapMap.toHom ≫ mulMap.toHom) where
  toFun t := (braidIsotopy t).toHom
  continuous_toFun := PlanesEmbedding.continuous_toHom braidIsotopy (fun _ => 0) (fun _ => rfl)
    continuous_braidIsotopy
  source' := congrArg PlanesEmbedding.toHom braidIsotopy_zero
  target' := congrArg PlanesEmbedding.toHom braidIsotopy_one

end Published2.DiscEmbeddings
