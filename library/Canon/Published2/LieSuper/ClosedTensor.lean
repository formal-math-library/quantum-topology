import Canon.LieSuper.EnvelopingValue
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The tensor of a closed Jacobi diagram for a metrized Lie superalgebra

A closed Jacobi diagram with a base point on its Wilson loop gives a tensor over a metrized Lie
superalgebra, with one factor for each vertex on the loop.  The universal weight system is the image
of this tensor in the universal enveloping superalgebra; other weight systems arise by pairing the
tensor with a multilinear form.
-/

open scoped TensorProduct

noncomputable section

namespace Published2.LieSuper

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]

open Classical in
/-- The tensor `T_g(D)` of a closed Jacobi diagram `D` for a Lie superalgebra `g` of finite
dimension that is metrized by the form `B`.  The diagram is given with a base point on its Wilson
loop.  The tensor lies in the tensor power of `g` with one factor for each leg, a vertex on the
loop, and the factors are in the order in which the loop meets the legs after the base point.

To compute it, the trivalent vertices are numbered and a homogeneous basis `b` of `g` is chosen; the
coefficient at `b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))` is `LieSuperalgebraB.tensorCoeff`, in which each edge
carries the tensor of the form `B` and each trivalent vertex minus the tensor of the bracket.  The
result does not depend on these choices.

Convention: the value is zero if `B` does not metrize `g`.

See more: cdm-vassiliev-book p.182 ; cdm-vassiliev-book p.198 -/
def closedTensor (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (D : Jacobi.TangleDiagram Unit) : ⨂[K] _ : Fin (D.legs ()).length, L :=
  if g.IsMetrized B then
    ∑ a, g.tensorCoeff B g.finiteHomogeneousBasis (D.graph.map
        (.sumCongr (.prodCongr (Fintype.equivFin D.V) (.refl (Fin 3))) D.legIndex)) a •
      PiTensorProduct.tprod K fun i => g.finiteHomogeneousBasis.basis (a i)
  else 0

/-- The value of a closed Jacobi diagram `D` for a metrized Lie superalgebra `g` and a multilinear
form `F` with one argument for each leg: the tensor `T_g(D)` is paired with `F`, whose arguments
belong to the legs in the order in which the Wilson loop meets them after the base point.  For the
supertrace of the product in a representation this is the weight system of the representation.

See more: cdm-vassiliev-book p.175 ; cdm-vassiliev-book p.182 ; cdm-vassiliev-book p.198
Convention: any multilinear form may stand in the place of the trace of the product in a representation. -/
def closedPairing (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (D : Jacobi.TangleDiagram Unit) (F : MultilinearMap K (fun _ : Fin (D.legs ()).length => L) K) : K :=
  PiTensorProduct.lift F (closedTensor g B D)

end Published2.LieSuper
