/-
Simple finite-dimensional highest weight representations of Lusztig's quantum group and of the
enveloping algebra, and restricted weights.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Canon.QuantumGroup.RestrictedWeight
import Canon.QuantumGroup.SemisimpleFrobenius
import Canon.Hopf.Irreducible

/-!
# Simple modules of a given highest weight

Weights are integer vectors in fundamental weight coordinates, `x i = ⟨x, α_i^∨⟩`.

## Main definitions

* `QuantumGroup.CartanDatum.IsSimpleTypeOneModule C q ρ x`: `ρ` is a simple finite-dimensional
  type 1 representation of Lusztig's quantum group with highest weight `x`.
* `QuantumGroup.CartanDatum.IsSimpleLieModule C π x`: `π` is a simple finite-dimensional
  representation of the semisimple Lie algebra with highest weight `x`.
* `QuantumGroup.CartanDatum.IsRestrictedWeight C l x`: `0 ≤ x i ≤ l - 1` for all `i`.
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- A weight `x` is **`l`-restricted** when `0 ≤ ⟨x, α_i^∨⟩ ≤ l - 1` for every simple coroot.

See more: standard textbooks
Convention: a weight is given by its coordinates `x i = ⟨x, α_i^∨⟩` in the fundamental weights; for `l = 0` no weight is restricted unless there are no simple roots. -/
def IsRestrictedWeight (_C : CartanDatum I) (l : ℕ) (x : I → ℤ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i < l

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The representation `ρ` of Lusztig's quantum group at `q` on `V` is a **simple type 1 module
of highest weight `x`**: it is finite-dimensional, irreducible, the sum of its weight spaces,
and has a nonzero vector of weight `x` killed by all `E_i^(n)` with `n ≥ 1`.

See more: standard textbooks
Convention: type 1 and weights are those of Lusztig and Andersen–Polo–Wen, the `K_i` and the binomial elements `[K_i; 0, t]` acting by the values of the weight; a highest weight vector is one killed by every positive divided power `E_i^(n)`. -/
structure IsSimpleTypeOneModule (q : ℂˣ)
    (ρ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V) (x : I → ℤ) : Prop where
  /-- The space is finite-dimensional. -/
  finite : FiniteDimensional ℂ V
  /-- The representation is irreducible. -/
  irreducible : Hopf.IsIrreducibleRep ρ
  /-- The space is the sum of its weight spaces. -/
  typeOne : RestrictedUq.IsTypeOne (C := C) ρ
  /-- There is a highest weight vector of weight `x`. -/
  exists_highest : ∃ v : V, v ≠ 0 ∧ v ∈ RestrictedUq.weightSpace (C := C) ρ x ∧
    ∀ (i : I) (n : ℕ), 0 < n → ρ (lusztigQuantumGroup.E C ℂ q i n) v = 0

variable [DecidableEq I]

/-- The representation `π` of the semisimple Lie algebra `𝔤` of `C`, that is of `U(𝔤)`, on `V`
is a **simple module of highest weight `x`**: it is finite-dimensional, irreducible, and has a
nonzero vector `v` with `h_i v = x i • v` and `e_i v = 0` for every `i`.

See more: standard textbooks
Convention: a `𝔤`-module is a representation of `U(𝔤)`, with `𝔤` given by Serre's presentation; weights are read in fundamental weight coordinates. -/
structure IsSimpleLieModule (π : C.Enveloping →ₐ[ℂ] Module.End ℂ V) (x : I → ℤ) : Prop where
  /-- The space is finite-dimensional. -/
  finite : FiniteDimensional ℂ V
  /-- The representation is irreducible. -/
  irreducible : Hopf.IsIrreducibleRep π
  /-- There is a highest weight vector of weight `x`. -/
  exists_highest : ∃ v : V, v ≠ 0 ∧
    (∀ i, π (Enveloping.h C i) v = (x i : ℂ) • v) ∧ ∀ i, π (Enveloping.e C i) v = 0

end CartanDatum

end QuantumGroup

end
