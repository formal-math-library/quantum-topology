/-
The cells of the cylinder over an extended surface, for one labelling of its edges.
-/
import Canon.Lemmas.StringNet.ExtendedCylinderCells

/-!
# The labelled cylinder over an extended surface

The cylinder over an extended surface consists of a prism over every 2-cell outside the embedded
discs and of one tube over every disc.  For a labelling of its edges, the vectors of these 3-cells
are contracted along the vertical 2-cells.

## Main definitions

* `TuraevViro.labelledCylinder`: the vector of the labelled cylinder, as a linear map.
-/

universe w v u t

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet

/-- The vector `Z(N × I, l)` of the cylinder over an extended surface for one labelling of its
edges, read as a linear map from the space of the bottom to that of the top.

It is the contraction, along the vertical 2-cells, of the vectors of the 3-cells, a prism over every
ordinary 2-cell and a tube over every embedded disc
(`TuraevViro.Cylinder.labelledCylinder_tprod_eq_contraction`).  The vector of a 3-cell is given by
the values `Z_RT(Γ̂)` of the graph dual to its boundary (`dualGraph`, see
`TuraevViro.Cylinder.hasVertices_dualGraph`), which has a vertex in every 2-cell, a strand across
every edge and, in a tube, the longitude as an arc between the two discs.  The spaces of the two
sides of a vertical 2-cell are paired by the value of two vertices joined by parallel strands
(`verticalGraph`), with dual bases by `TuraevViro.Cylinder.exists_dualBases_verticalGraph`.

The surface is the combinatorial map `M`; a face `f` with `Y f = some y` is a disc coloured by `y`,
marked at the start of its first side.  The edges carry `X` at the bottom, `X'` at the top and `a`
over the vertices.  The code puts a loop coloured `a v` around every vertex `v` and then changes the
colours to `X'`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.29
See more: kirillov-balsam-turaev-viro-extended-tqft p.30
Convention: the manifold is `N × I`, with `H(∂(N × I), l)` read as the linear maps from the bottom to the top; labels are those of the positive darts of `o`. -/
noncomputable def labelledCylinder (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) (X : E → C)
    (a : V → C) (X' : E → C) :
    extendedLabelledStateSpace k M o base Y X →ₗ[k] extendedLabelledStateSpace k M o base Y X' :=
  discProject k M o base.1 Y (loopColour o a X) X' ∘ₗ discLoopsTensor k M o base.1 Y a X

end TuraevViro
