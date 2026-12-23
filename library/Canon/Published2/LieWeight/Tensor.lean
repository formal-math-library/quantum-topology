import Canon.LieSuper.EnvelopingValue
import Canon.Published2.LieSuper.OfLieAlgebra
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# The tensor of a Jacobi diagram in a metrized Lie algebra

A Jacobi diagram with its `m` legs on a directed line becomes a tensor in the `m`-th tensor power
of a metrized Lie algebra: the tensors of its trivalent vertices are contracted along its edges.

## Main definition

* `Published2.LieWeight.tensor B b D`: the tensor `T_g(D)` of the diagram `D`.
-/

noncomputable section

namespace Published2.LieWeight

open Jacobi

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The **tensor** `T_g(D)` of a Jacobi diagram `D` on a directed line, for a Lie algebra `g` with a
metric `B`: an element of the tensor power of `g` with one factor for each leg, in the order of the
legs on the line.  Every edge gets the tensor in `g ⊗ g` dual to `B`, every trivalent vertex minus
the tensor of the bracket, and all indices at the trivalent vertices are contracted.  Here the
tensor is written in a basis `b` of `g`; it does not depend on this basis.

See more: cdm-vassiliev-book p.182
See more: standard textbooks
Convention: over any commutative ring, for a Lie algebra with a finite basis and any bilinear form; the source's is symmetric, invariant and non-degenerate. If not symmetric and invariant, the value depends on how the diagram is written; without an invertible matrix the dual tensor is read as zero. -/
def tensor (B : LinearMap.BilinForm R g) (b : Module.Basis ι R g) (D : TangleDiagram Unit) :
    TensorAlgebra R g :=
  ∑ a : Fin (D.legs ()).length → ι,
    (LieSuper.ofLieAlgebra R g).tensorCoeff B
        ⟨b, fun _ => 0, fun i => by simp [LieSuper.ofLieAlgebra]⟩
        (D.graph.map <| Equiv.sumCongr
          (Equiv.prodCongr (Fintype.equivFin D.V) (Equiv.refl (Fin 3))) D.legIndex) a •
      (List.ofFn fun i => TensorAlgebra.ι R (b (a i))).prod

end Published2.LieWeight

end
