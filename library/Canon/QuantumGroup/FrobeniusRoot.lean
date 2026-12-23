/-
The orders of roots of unity allowed for the quantum Frobenius homomorphism of a reductive group.
-/
import Canon.QuantumGroup.ReductiveDatum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Complex.Basic

/-!
# Roots of unity for the quantum Frobenius homomorphism

The quantum Frobenius homomorphism of a connected reductive group and the functors that it
induces are considered at roots of unity `q` whose order `ℓ` is odd, larger than `1` and prime to
the symmetrizers `d_i` of the Cartan datum: then every `q_i = q ^ d_i` has order `ℓ` as well.

* `QuantumGroup.ReductiveDatum.IsFrobeniusOrder G q`: these conditions.
-/

namespace QuantumGroup.ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The order `ℓ` of `q` is larger than `1`, odd and prime to every symmetrizer `d_i`. -/
def IsFrobeniusOrder (G : ReductiveDatum I Λ) (q : ℂˣ) : Prop :=
  1 < orderOf q ∧ Odd (orderOf q) ∧ ∀ i, Nat.Coprime (orderOf q) (G.cartan.d i)

namespace IsFrobeniusOrder

variable {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The order is larger than `1`. -/
theorem one_lt (h : G.IsFrobeniusOrder q) : 1 < orderOf q :=
  h.1

/-- The order is odd. -/
theorem odd (h : G.IsFrobeniusOrder q) : Odd (orderOf q) :=
  h.2.1

/-- The order is prime to the symmetrizers. -/
theorem coprime (h : G.IsFrobeniusOrder q) (i : I) : Nat.Coprime (orderOf q) (G.cartan.d i) :=
  h.2.2 i

end IsFrobeniusOrder

end QuantumGroup.ReductiveDatum
