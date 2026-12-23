import Canon.Lemmas.PiTensorProduct.PairContraction
import Canon.StringNet.FaceDuality
import Canon.StringNet.SphereEvaluation
import Canon.TuraevViro.CombinatorialManifold

/-!
# The local invariant of a 3-cell

A 3-cell of a combinatorial 3-manifold with labelled edges gets a vector in the product of the
state spaces of the 2-cells of its boundary sphere: its pairing with any choice of vectors in the
dual spaces is the evaluation on the sphere of the graph dual to the boundary, coloured by these
vectors.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.faceColours`: the state space `H(C, l)` of a 2-cell of
  the boundary of a 3-cell.
* `TuraevViro.CombinatorialThreeManifold.cellVector`: the local invariant `Z(F, l)`.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

namespace CombinatorialThreeManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CombinatorialThreeManifold)

/-- The labels of the edges of the boundary sphere of the 3-cell `p`, for objects on the edges of
the manifold. -/
def cellLabel (X : M.toCellGluing.MEdge → C) (p : M.Cell) (e : M.Edge p) : C :=
  X (Quot.mk _ ⟨p, e⟩)

/-- The state space `H(C, l)` of the 2-cell `i.2` on the boundary of the 3-cell `i.1`, with the
orientation that it has from the cell: the morphisms from the unit object to the product of the
labels of its sides, from its first side onwards. -/
abbrev faceColours (o : M.EdgeOrientation) (b : M.FirstSides) (X : M.toCellGluing.MEdge → C)
    (i : Σ p, M.Face p) : Type v :=
  𝟙_ C ⟶ boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The colours of a 2-cell seen from outside its 3-cell are the dual space of its colours. -/
noncomputable abbrev coFaceColours [PivotalCategoryB C] [IsFusion k C] (o : M.EdgeOrientation)
    (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) (p : M.Cell) (f : M.Face p) :=
  faceDuality (M.sphere p) (o.onCell p) k (M.cellLabel X p) (b.1 p) f

end CombinatorialThreeManifold

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The local invariant `Z(F, l)` of the 3-cell `p` of a combinatorial 3-manifold `M`, for a
spherical fusion category `C` and objects `X` on the edges of `M`: the vector in the product,
over the 2-cells `f` of the boundary sphere of `p`, of their state spaces whose pairing with any
vectors in the dual spaces is the evaluation on the sphere of the graph dual to the boundary,
with the strand across an edge coloured by its label and the vertex in `f` by the vector of `f`.
The dual space of a 2-cell is the space of colours of the same cell with the opposite
orientation, the products of the duals of the labels in the opposite order, by the nested
pairing.

See more: kirillov-balsam-turaev-viro-extended-tqft p.16
See more: kirillov-balsam-turaev-viro-extended-tqft p.16
Convention: `k` is algebraically closed of characteristic 0 (the source's field, p.2), as the evaluation needs; `l(ē) = l(e)*` is given on the positive directions of `o`, which direct the dual graph; 2-cells are read from their first side in `b`; clockwise legs are read counterclockwise in the mirror sphere. -/
noncomputable def CombinatorialThreeManifold.cellVector (M : CombinatorialThreeManifold)
    (o : M.EdgeOrientation) (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) (p : M.Cell) :
    ⨂[k] f : M.Face p, M.faceColours o b X ⟨p, f⟩ :=
  haveI := fun f : M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere p) (o.onCell p) (b.1 p).1 (M.cellLabel X p) f)
  PiTensorProduct.ofPairing
    ((graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
      (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
      (M.cellLabel X p)).compLinearMap fun f => (M.coFaceColours k o b X p f).symm.toLinearMap)

end TuraevViro
