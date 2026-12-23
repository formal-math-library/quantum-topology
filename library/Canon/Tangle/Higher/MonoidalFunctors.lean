import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.Pointed
import Canon.HigherCat.UnderlyingEm
import Canon.Tangle.Higher.Empty
import Canon.Tangle.Higher.Point

/-!
# Monoidal functors out of framed tangles

An `E_m`-monoidal `(∞, k)`-category is given by its delooping, a diagram on the multi-indices of
length `m + k`, together with its unit, a natural transformation into it.  Such a pair is a
diagram on the product of the arrow with the multi-indices.  The framed `k`-dimensional tangles in
`ℝ^m × ℝ^k` are one, with the empty tangles as unit.  Monoidal functors are the homotopy coherent
maps of these diagrams, and a cell of shape `K` between them is such a map out of the product with
the walking cell of shape `K` in the last `k` directions.

## Main definitions

* `HigherTangle.Tang.monoidalFun m k G`: the `k`-uple simplicial space of monoidal functors from
  the tangles to `G`, and `HigherTangle.Tang.monoidalFun.evalPoint`, evaluation at the point.
* `HigherTangle.pointedDiagram X x`: a delooping pointed by an object `x`, as such a diagram.
-/

open CategoryTheory Opposite MonoidalCategory Simplicial

namespace HigherTangle

open HigherBord HigherCat

variable (m k : ℕ)

/-- An `(m + k)`-uple simplicial space `X` with a chosen object `x`, as a diagram on the product of
the arrow with the multi-indices: the source of the arrow is the point at every level, the target
is `X`, and the arrow is the constant map at the degenerate images of `x`.  When `X` is `m`-monoidal
in delooped form (`HigherCat.IsKMonoidal`), it is a monoidal category with `x` as its unit.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: ayala-francis-cobordism-hypothesis p.22
Convention: the datum of a category with a distinguished object, which enters as the map from the point; its equivalence with monoidal categories is no part of it; X is any (m+k)-uple simplicial space in the lowest universe, the E_m-monoidal (∞,k)-categories being the m-fold deloopings among these. -/
noncomputable def pointedDiagram {m k : ℕ} (X : NUpleSimplicialSpace.{0} (m + k)) (x : X.Obj) :
    Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  arrowFunctor (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} (m + k))) x)

/-- The `(∞, k)`-category of monoidal functors from the framed `k`-dimensional tangles in
`ℝ^m × ℝ^k` to an `E_m`-monoidal `(∞, k)`-category.  For `m ≥ 1` these are all homotopy coherent
maps of algebras over the little `m`-disks operad, from the tangles in the open unit disk with the
action `HigherTangle.littleDisksTang` to the target (`HigherTangle.exists_diskAlgebraMaps`).  They
are also all homotopy coherent maps of `m`-fold iterated monoids
(`HigherTangle.exists_monoidMaps`).

The target is given by its delooping with its unit as a diagram `G` on the product of the arrow
with the multi-indices of length `m + k`.  The level of `Tang.monoidalFun` at a multi-index `K` of
length `k` is the simplicial set of homotopy coherent transformations to `G` from the tangles with
their empty tangles, each multiplied with the walking cell of `K` read on the last `k` entries.
The objects are thus the maps of deloopings that carry the empty tangles to the unit up to coherent
homotopy, and the higher cells are the transformations between them, which are trivial at the unit.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: an E_m-monoidal (∞,k)-category is its delooping with unit map; functors are coherent maps of these pairs, higher cells in the last k directions; Tang_{k,k+m} is Tang 0 m k, uncompleted; G is any such diagram, with the intended homotopy type for Kan levels, as deloopings have; universe 0. -/
noncomputable def Tang.monoidalFun
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    NUpleSimplicialSpace.{0} k :=
  coherentHom
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
    (arrowFunctor (Tang.empty 0 m k)) G

/-- Evaluation of monoidal functors out of framed tangles at the point.  For an `E_m`-monoidal
`(∞, k)`-category, given by its delooping with its unit as a diagram `G`, this is the map `ev_∗`
from the space of objects of `Tang.monoidalFun m k G` to the space of objects of the monoidal
category that sends a functor `Z` to its value `Z(∗)` at the point `∗`, the origin `{0}` of `ℝ^m`
with its constant framing.  The monoidal category's space of objects `C^∼` is the level of its
delooping over the multi-index `(1, …, 1, 0, …, 0)` with `m` ones, at the end of the arrow: for
`G = underlyingEm.pointed m C` it is the core of `C⟨1⟩`, and for `G = pointedDiagram X x` with
`m = 0` the core of `X`.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: ayala-francis-cobordism-hypothesis p.25
Convention: ev_∗, the map named in Theorem 4.4.4 and Corollary 3.23, not a proposition about it (equivalence needs duals); on spaces of objects, levels (0, …, 0), C^∼ being the objects, the core when complete; k, n written m, k; tangles uncompleted; ∗ is Tang.point; G any diagram, universe 0. -/
noncomputable def Tang.monoidalFun.evalPoint
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    (Tang.monoidalFun m k G).core ⟶
      G.obj (1, op fun i : Fin (m + k) => if (i : ℕ) < m then ⦋1⦌ else ⦋0⦌) :=
  coherentHom.evalAt _ (F := arrowFunctor (Tang.empty 0 m k))
    ((1 : Fin 2), op (cellIndex (m + k) m)) (Tang.point 0 m k)

end HigherTangle
