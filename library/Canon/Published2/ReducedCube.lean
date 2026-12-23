/-
The cube of reduced chain groups of a link diagram with a marked point.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The reduced cube of a link diagram

Let `D` be a link diagram with a marked point.  Every vertex `I` of the cube of resolutions of `D`
carries a module `V(D(I))`, a tensor product of copies of `⟨1, x⟩` with one factor for each circle
of the resolution `D(I)`, and every edge of the cube carries a map between the modules of its ends,
which multiplies the labels of two circles that merge and comultiplies the label of a circle that
splits.  In the reduced theory `x = 0` on the circle through the marked point.

## Main definitions

* `Published2.ReducedCube.VertexModule R D p I`: the reduced module of the vertex `I`.
* `Published2.ReducedCube.exteriorDegree ℓ`: the number of circles with the label `x`.
* `Published2.ReducedCube.edgeMap R D p I I'`: the map of the edge from `I` to `I'`.
-/

namespace Published2.ReducedCube

open Diagram KhovanovB

/-- The *reduced module of a vertex* `I` of the cube of resolutions of the diagram `D` with a marked
point on the arc `p`: the quotient of `V(D(I))` by the tensors with the factor `x` at the circle
through the marked point.  A basis of `V(D(I))` is given by the labellings of the circles of `D(I)`
with `1` and `x`, so the quotient has as basis the labellings in which the marked circle has the
label `1`, and it is the module of the `R`-valued functions on these.

See more: ozsvath-szabo-branched-double-covers p.28 ; ozsvath-szabo-branched-double-covers p.31
Convention: `R` is any commutative ring, in the source the field with two elements; the label `true` is `x` and `false` is `1`; a labelling stands for the exterior product of its circles labelled `x`. -/
def VertexModule (R : Type*) [CommRing R] (D : PD) (p : D.Edge) (I : D.State) : Type _ :=
  {ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false} → R
deriving AddCommGroup, Module R

/-- The *exterior degree* of a labelling `ℓ` of the circles of a resolution `D(I)` with `1` and `x`:
the number `k` of circles with the label `x`, so that the basis element for which `ℓ` stands lies in
the exterior power `Λᵏ` of the exterior algebra `V(D(I))`.  The source's `q`-grading of this element
falls by two when `k` grows by one.

See more: ozsvath-szabo-branched-double-covers p.28
See more: ozsvath-szabo-branched-double-covers p.29 ; ozsvath-szabo-branched-double-covers p.30 -/
def exteriorDegree {D : PD} {I : D.State} (ℓ : D.Circle I → Bool) : ℕ :=
  (Finset.univ.filter fun C => ℓ C = true).card

/-- The *edge map* from the reduced module of the vertex `I` of the cube of resolutions to that of
the vertex `I'`.  When `I'` is obtained from `I` by changing one crossing from the 0-resolution to
the 1-resolution, two circles of `D(I)` merge or one splits; the map is the multiplication
`1 · 1 = 1`, `1 · x = x · 1 = x`, `x · x = 0` or the comultiplication `1 ↦ 1 ⊗ x + x ⊗ 1`,
`x ↦ x ⊗ x` of their labels, keeps the other labels, and sends a labelling to zero where `x` would
appear on the marked circle.  For any other `I'` there is no edge and the map is zero.

See more: ozsvath-szabo-branched-double-covers p.28 ; ozsvath-szabo-branched-double-covers p.29
Convention: the maps carry no signs, which the source does not need over the field with two elements; the resolutions are those of `Diagram.PD.State`, as in Khovanov's cube, so that the source's cube of a link is the cube of the mirror image. -/
def edgeMap (R : Type*) [CommRing R] (D : PD) (p : D.Edge) (I I' : D.State) :
    VertexModule R D p I →ₗ[R] VertexModule R D p I' :=
  Matrix.vecMulLinear (Matrix.of fun ℓ ℓ' =>
    ((∑ c, edgeIncidence mulCoeff comulCoeff D c ⟨I, ℓ.1⟩ ⟨I', ℓ'.1⟩ : ℤ) : R))

end Published2.ReducedCube
