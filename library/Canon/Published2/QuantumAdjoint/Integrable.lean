/-
The integrable elements of an algebra for the quantum adjoint action.
-/
import Canon.Published2.QuantumAdjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Integrable elements for the quantum adjoint action

## Main definitions

* `Published2.QuantumAdjoint.integrablePart q R E F K μ`: the elements of weight `μ` on which the
  quantum adjoint action of the raising and lowering generators is nilpotent.
-/

noncomputable section

namespace Published2.QuantumAdjoint

open QuantumGroup

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {Λ : Type*}
  [AddCommGroup Λ] {C : CartanDatum I}

/-- The **integrable elements** of weight `μ` of an algebra for the quantum adjoint action of the
Chevalley generators `E i`, `F i`, `K i`: the elements of weight `μ` that, for every `i`, are killed
by a power of the adjoint action of `E i` and by a power of that of `F i`.  Such elements span the
algebra when the adjoint action makes it an integrable module.

See more: standard textbooks -/
def integrablePart (q : kˣ) (R : LatticeDatum C Λ) (E F : I → A) (K : I → Aˣ) (μ : Λ) :
    Submodule k A :=
  weightSpace q R K μ ⊓
    ⨅ i, Module.End.maxGenEigenspace (adE k (E i) (K i)) 0 ⊓
      Module.End.maxGenEigenspace (adF k (F i) (K i)) 0

end Published2.QuantumAdjoint
