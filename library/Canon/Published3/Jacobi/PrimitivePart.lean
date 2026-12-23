import Canon.Jacobi.Coproduct
import Canon.Jacobi.Product

/-!
# The primitive open Jacobi diagrams

The open Jacobi diagrams span a graded bialgebra `B`, whose unit is the empty diagram. An element of
`B` is primitive if its coproduct is `1 ⊗ x + x ⊗ 1`. The primitive elements form a graded space
`PB`.

## Main definition

* `Published3.openPrimitivePart k n`: the part `PB_n` of degree `n` of this space.
-/

noncomputable section

namespace Published3

open Jacobi TensorProduct

/-- The part `PB_n` of degree `n` of the **primitive space** of the bialgebra `B` of open Jacobi
diagrams: the elements `x` of `B` that have degree `n` and the coproduct `δ x = 1 ⊗ x + x ⊗ 1`, where
`1` is the empty diagram. The degree is half the number of vertices of a diagram, its legs included.

Convention: the coefficients form any commutative ring, where the source has a field of characteristic zero.

See more: cdm-vassiliev-book p.152
See more: cdm-vassiliev-book p.474 -/
def openPrimitivePart (k : Type*) [CommRing k] (n : ℕ) : Submodule k (OpenSpace k) where
  carrier := {x | x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) n ∧
    OpenSpace.coproduct k x = TangleSpace.of k _ (TangleDiagram.empty Unit) ⊗ₜ[k] x +
      x ⊗ₜ[k] TangleSpace.of k _ (TangleDiagram.empty Unit)}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, by
    rw [map_add, hx.2, hy.2, tmul_add, add_tmul, add_add_add_comm]⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero, tmul_zero, zero_tmul, add_zero]⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1, by
    rw [map_smul, hx.2, smul_add, tmul_smul, ← smul_tmul']⟩

end Published3
