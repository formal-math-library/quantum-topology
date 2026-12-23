import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.Pointed
import Canon.HigherCat.UnderlyingEm
import Canon.Tangle.Higher.Empty
import Canon.Tangle.Higher.Point

/-!
# Monoidal functors out of framed tangles, for targets of any size

The framed tangles are small, while the target of a monoidal functor may lie in any universe `w`.
This file lifts the tangles to that universe, level by level, and gives the `(∞, k)`-category of
monoidal functors out of them, with its evaluation at the framed point.

## Main definitions

* `StandardForms.AnySize.liftTang m k`: the framed `k`-dimensional tangles in `ℝ^m × ℝ^k` with
  their empty tangles, in the universe `w`.
* `StandardForms.AnySize.pointedDiagram X x`: a delooping pointed by an object `x`, as a diagram.
* `StandardForms.AnySize.liftedMonoidalFun m k G`: the monoidal functors from the lifted tangles
  to `G`, and `StandardForms.AnySize.liftedMonoidalFun.evalPoint m k G`, evaluation at the point.
-/

universe w

open CategoryTheory Opposite MonoidalCategory Simplicial
open HigherBord HigherCat HigherTangle

noncomputable section

namespace StandardForms.AnySize

/-- An `(m + k)`-uple simplicial space `X` in any universe with a chosen object `x`, as a diagram
on the product of the arrow with the multi-indices: the source of the arrow is the point at every
level, the target is `X`, and the arrow is the constant map at the degenerate images of `x`.  When
`X` is `m`-monoidal in delooped form (`HigherCat.IsKMonoidal`), it is a monoidal category with `x`
as its unit.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: ayala-francis-cobordism-hypothesis p.22
Convention: the datum of a category with a distinguished object, which enters as the map from the point; its equivalence with monoidal categories is no part of it; X is any (m+k)-uple simplicial space, in any universe, the E_m-monoidal (∞,k)-categories being the m-fold deloopings among these. -/
def pointedDiagram {m k : ℕ} (X : NUpleSimplicialSpace.{w} (m + k)) (x : X.Obj) :
    Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w} :=
  arrowFunctor (NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{w} (m + k))) x)

variable (m k : ℕ)

/-- The framed `k`-dimensional tangles in `ℝ^m × ℝ^k` in the universe `w`, together with their
empty tangles: the small diagram on the product of the arrow with the multi-indices, each of whose
spaces keeps its simplices. -/
def liftTang : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w} :=
  arrowFunctor (Tang.empty 0 m k) ⋙ SSet.uliftFunctor.{w, 0}

/-- The `(∞, k)`-category of monoidal functors from the framed `k`-dimensional tangles in
`ℝ^m × ℝ^k` to an `E_m`-monoidal `(∞, k)`-category of any universe, to which the tangles are
lifted.  The target is given by its delooping with its unit, as a diagram `G` on the product of the
arrow with the multi-indices of length `m + k`.  The level at a multi-index `K` of length `k` is
the simplicial set of homotopy coherent transformations to `G` from the lifted tangles with their
empty tangles, each multiplied with the walking cell of `K` read on the last `k` entries.  The
objects are thus the maps of deloopings that carry the empty tangles to the unit up to coherent
homotopy, and the higher cells are the transformations between them, which are trivial at the unit.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: an E_m-monoidal (∞,k)-category is its delooping with unit map; functors are coherent maps of these pairs, higher cells in the last k directions; Tang_{k,k+m} is Tang 0 m k, uncompleted and lifted; G is any such diagram, with the intended homotopy type for Kan levels, as deloopings have. -/
def liftedMonoidalFun (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w}) :
    NUpleSimplicialSpace.{w} k :=
  coherentHom
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
    (liftTang.{w} m k) G

/-- Evaluation of monoidal functors out of the lifted framed tangles at the point.  For an
`E_m`-monoidal `(∞, k)`-category of any universe, given by its delooping with its unit as a diagram
`G`, this is the map `ev_∗` from the space of objects of `liftedMonoidalFun m k G` to the space of
objects of the monoidal category that sends a functor `Z` to its value `Z(∗)` at the lift of the
point `∗`, the origin `{0}` of `ℝ^m` with its constant framing.  The monoidal category's space of
objects `C^∼` is the level of its delooping over the multi-index `(1, …, 1, 0, …, 0)` with `m`
ones, at the end of the arrow: for `G = underlyingEm.pointed m C` it is the core of `C⟨1⟩`, and for
`G = pointedDiagram X x` with `m = 0` the core of `X`.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: ayala-francis-cobordism-hypothesis p.25
Convention: ev_∗, the map named in Theorem 4.4.4 and Corollary 3.23, not a proposition about it (equivalence needs duals); on spaces of objects, levels (0, …, 0), C^∼ being the objects, the core when complete; k, n written m, k; tangles uncompleted, lifted; ∗ is Tang.point; G any diagram. -/
def liftedMonoidalFun.evalPoint (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w}) :
    (liftedMonoidalFun m k G).core ⟶
      G.obj (1, op fun i : Fin (m + k) => if (i : ℕ) < m then ⦋1⦌ else ⦋0⦌) :=
  coherentHom.evalAt _ (F := liftTang.{w} m k)
    ((1 : Fin 2), op (cellIndex (m + k) m)) (ULift.up (Tang.point 0 m k))

end StandardForms.AnySize
