import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.QuantumGroup.GenericParameter

/-!
# Divided powers in a quantum group

The divided powers of the generators `E i`, `F i` and Lusztig's binomial elements in `K i`, in
the quantum group over `ℚ(q)`, where the quantum factorials and the denominators are non-zero.
-/

noncomputable section

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}

/-- The divided power `E_i ^ r / [r]_{q_i}!`.



-/
def dividedE (i : I) (r : ℕ) : QuantumGroup R qVar :=
  (qFactorial (qVar ^ D.d i) r)⁻¹ • E i ^ r

/-- The divided power `F_i ^ r / [r]_{q_i}!`.



-/
def dividedF (i : I) (r : ℕ) : QuantumGroup R qVar :=
  (qFactorial (qVar ^ D.d i) r)⁻¹ • F i ^ r

/-- Lusztig's binomial element `[K_i; c; t]`, the product over `s = 1, …, t` of
`(q_i^(c+1-s) K_i - q_i^(-(c+1-s)) K_i⁻¹) / (q_i^s - q_i^(-s))`.


-/
def kBinom (i : I) (c : ℤ) : ℕ → QuantumGroup R qVar
  | 0 => 1
  | t + 1 => kBinom i c t *
      ((((qVar ^ D.d i) ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((qVar ^ D.d i) ^ (-((t : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ •
        ((((qVar ^ D.d i) ^ (c - t) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Ki i -
          (((qVar ^ D.d i) ^ ((t : ℤ) - c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (-R.root i))

end Canon.QuantumGroup
