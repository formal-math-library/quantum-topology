/-
Composites and inverses of piecewise linear homeomorphisms.
-/
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# Composites and inverses of piecewise linear homeomorphisms

The piecewise linear homeomorphisms between the polyhedra of simplicial complexes can be composed
and inverted.  For a composite the first complex is subdivided so finely that the first map is
affine on every simplex and takes it into a simplex on which the second one is affine.

## Main definitions

* `Published3.plComp e f`: the composite of two piecewise linear homeomorphisms.
* `Published3.plInverse e`: the inverse of a piecewise linear homeomorphism.
-/

open Geometry Geometry.SimplicialComplex

namespace Published3

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {M : SimplicialComplex ℝ G}

/-- The **composite** of the piecewise linear homeomorphisms `e` from `K` to `L` and `f` from `L` to
`M`: the piecewise linear homeomorphism from `K` to `M` that sends `x` to `f (e x)`.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: standard notion (Lurie, Piecewise Linear Topology (Lecture 2), 18.937 notes, Remarks 7 and 8; Friedl,
Algebraic topology I-VI, Proposition 64.8) -/
def plComp (e : PLEquiv K L) (f : PLEquiv L M) : PLEquiv K M where
  toFun x := f.toFun (e.toFun x)
  invFun z := e.invFun (f.invFun z)
  left_inv := f.left_inv.comp e.left_inv
  right_inv := Function.LeftInverse.comp e.right_inv f.right_inv
  isPLMap_toFun := ⟨e.isPLMap_toFun.1,
    exists_subdivision_comp e.toFun _ e.isPLMap_toFun.2 f.isPLMap_toFun.2⟩
  isPLMap_invFun := ⟨f.isPLMap_invFun.1,
    exists_subdivision_comp f.invFun _ f.isPLMap_invFun.2 e.isPLMap_invFun.2⟩

/-- The **inverse** of the piecewise linear homeomorphism `e` from `K` to `L`: the piecewise linear
homeomorphism from `L` to `K` that sends `e x` to `x`.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: standard notion (Lurie, Piecewise Linear Topology (Lecture 2), 18.937 notes, Remarks 7 and 8; Friedl,
Algebraic topology I-VI, Proposition 64.8) -/
def plInverse (e : PLEquiv K L) : PLEquiv L K where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  isPLMap_toFun := e.isPLMap_invFun
  isPLMap_invFun := e.isPLMap_toFun

end Published3
