import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.QuantumInvariant.YangBaxter
import Mathlib.LinearAlgebra.Pi

/-!
# Invariants of coloured framed links from modules over a quantum group

A closed braid whose strands carry modules over a quantum group, the same module along every
component, has a Reshetikhin–Turaev number: the R-matrices represent the braid on the tensor power
of the sum of the modules, and the trace is taken against the pivotal element on each colour.

## Main definitions

* `Canon.LusztigSpecialisation.IsColouredInvariant`: the number of a coloured framed closed braid.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] (D : CartanDatum I) {k : Type*} [Field k] [CharZero k]
  (ζ s : kˣ) {J : Type*} (V : J → Type*) [∀ j, AddCommGroup (V j)]
  [∀ j, Module k (V j)] [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]

/-- The endomorphism of `∏ l, V l` that projects to the colour `j` and lets `K_2ρ` act there. -/
def colouredPivot (j : J) : Module.End k (∀ l, V l) :=
  open scoped Classical in
  LinearMap.single k V j ∘ₗ DistribSMul.toLinearMap k (V j) (pivotalElement D ζ) ∘ₗ
    LinearMap.proj j

/-- For a datum of finite type, the number `x` is the Reshetikhin–Turaev invariant of the framed
link presented as the closure of the braid `β` and coloured by modules from the finite list `V` of
finite-dimensional modules of type one, the strand in position `p` by `V (colour p)`: the trace of
the R-matrices along the braid, restricted to the colours of the strands, composed with `K_2ρ` on
every strand.


-/
def IsColouredInvariant {n : ℕ} (β : BraidGroup n) (colour : Fin n → J) (x : k) : Prop :=
  let W := ∀ l, V l
  let IsBraidAction (word : List I) (R : W ⊗[k] W →ₗ[k] W ⊗[k] W)
      (ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, W))ˣ) : Prop :=
    IsRMatrixAction D ζ s word W W R ∧ ∀ i, (ρ (BraidGroup.σ i) : Module.End k _) =
      pairMap ((TensorProduct.comm k W W).toLinearMap ∘ₗ R)
        (EnhancedYangBaxterOperator.left_ne_right i)
  D.IsFiniteType ∧ FiniteDimensional k W ∧ (∀ j, IsTypeOne D ζ (V j)) ∧
    (∀ p, colour (BraidGroup.toPerm β p) = colour p) ∧
    (∃ word R ρ, IsBraidAction word R ρ) ∧
    ∀ word R ρ, IsBraidAction word R ρ →
      x = LinearMap.trace k (⨂[k] _ : Fin n, W)
        ((ρ β : Module.End k _) * PiTensorProduct.map fun p => colouredPivot D ζ V (colour p))

end Canon.LusztigSpecialisation

end
