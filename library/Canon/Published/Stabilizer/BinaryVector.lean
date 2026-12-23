/-
The binary vectors of Pauli operators and the binary space of a stabilizer group.
-/
import Canon.Quantum.Stabilizer
import Mathlib.Algebra.Module.ZMod

/-!
# The binary vectors of Pauli operators

Forgetting phases turns the Pauli group of a register of `n` qubits into a vector space of
dimension `2 n` over the field with two elements: the operator `X(x) Z(z)`, and every multiple of
it by a phase, has the vector of the pairs of bits `(x i, z i)`. Products of operators become sums
of vectors, and a group of Pauli operators becomes a linear subspace.

## Main definitions

* `Published.Stabilizer.pauliOfVector`: the Pauli operator `X(x) Z(z)` of a vector of pairs of bits.
* `Published.Stabilizer.binaryVector`: the vector of a Pauli operator, as a homomorphism of groups.
* `Published.Stabilizer.binarySpace`: the linear subspace of the vectors of a group of Pauli
  operators.
-/

noncomputable section

open Quantum

namespace Published.Stabilizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Pauli operator `X(x) Z(z)` of a vector of pairs of bits `v i = (x i, z i)`, one pair for
each qubit `i`: the product of the operators `σˣ` on the qubits with `x i = 1`, times the product
of the operators `σᶻ` on the qubits with `z i = 1`.

See more: standard notion (A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, Quantum error correction via codes over GF(4), the operator X(a) Z(b) of a pair of binary vectors)
See more: haah-local-stabilizer-codes p.2
Convention: a vector is a family of pairs of bits, with the `X`-bit first; of the four multiples of this operator by phases the one without a phase is taken, so that the pair `(1, 1)` stands for `σˣ σᶻ`, which is `-i` times `σʸ`. -/
def pauliOfVector (v : ι → ZMod 2 × ZMod 2) : pauliGroup ι :=
  ⟨⟨pauliXString (fun i => (v i).1) * pauliZString (fun i => (v i).2),
    pauliXString_mul_pauliZString_mem_unitary _ _⟩, 0, _, _, (one_smul ℂ _).symm⟩

/-- The operators `X(x) Z(z)` of different patterns of bits are not multiples of each other. -/
theorem eq_of_smul_pauliString_eq {a b : ℂ} (ha : a ≠ 0) {x z x' z' : ι → ZMod 2}
    (h : a • pauliString x z = b • pauliString x' z') : x = x' ∧ z = z' := by
  have hs (s : ι → ZMod 2) : EuclideanSpace.single (s + x) (a * bitSign (z ⬝ᵥ s)) =
      EuclideanSpace.single (s + x') (b * bitSign (z' ⬝ᵥ s)) := by
    simpa [pauliString_single, smul_single] using
      congrArg (fun O => O (EuclideanSpace.single s (1 : ℂ))) h
  have hx : x = x' := by
    by_contra hne
    have := congrArg (fun ψ : QubitSpace ι => ψ.ofLp x) (hs 0)
    simp [hne, ha] at this
  subst hx
  have hab : a = b := by
    have := congrArg (fun ψ : QubitSpace ι => ψ.ofLp x) (hs 0)
    simpa using this
  subst hab
  refine ⟨rfl, funext fun i => ?_⟩
  have := congrArg (fun ψ : QubitSpace ι => ψ.ofLp (Pi.single i 1 + x)) (hs (Pi.single i 1))
  simp only [dotProduct_single_one, PiLp.single_apply, if_true, mul_right_inj' ha] at this
  rcases bit_eq_zero_or_one (z i) with h₁ | h₁ <;>
    rcases bit_eq_zero_or_one (z' i) with h₂ | h₂ <;> rw [h₁, h₂] at this ⊢ <;>
    norm_num [bitSign] at this

/-- A Pauli operator is a phase times `X(x) Z(z)` for exactly one vector of pairs `(x i, z i)`. -/
theorem existsUnique_vector (P : pauliGroup ι) : ∃! v : ι → ZMod 2 × ZMod 2, ∃ a : ℕ,
    P.1.1 = Complex.I ^ a • pauliString (fun i => (v i).1) (fun i => (v i).2) := by
  obtain ⟨P, a, x, z, hP⟩ := P
  refine ⟨fun i => (x i, z i), ⟨a, hP⟩, ?_⟩
  rintro v ⟨b, hb⟩
  have := eq_of_smul_pauliString_eq (pow_ne_zero a Complex.I_ne_zero) (hP.symm.trans hb)
  exact funext fun i => Prod.ext (congrFun this.1 i).symm (congrFun this.2 i).symm

/-- If two Pauli operators are phases times the operators `X(x) Z(z)` of two vectors, then their
product is a phase times that of the sum of the vectors. -/
theorem exists_mul_eq {P Q : pauliGroup ι} {v w : ι → ZMod 2 × ZMod 2}
    (hP : ∃ a : ℕ, P.1.1 = Complex.I ^ a • pauliString (fun i => (v i).1) (fun i => (v i).2))
    (hQ : ∃ a : ℕ, Q.1.1 = Complex.I ^ a • pauliString (fun i => (w i).1) (fun i => (w i).2)) :
    ∃ a : ℕ, (P * Q).1.1 =
      Complex.I ^ a • pauliString (fun i => ((v + w) i).1) (fun i => ((v + w) i).2) := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  obtain ⟨c, hc⟩ := exists_I_pow_smul_pauliString_mul a b (fun i => (v i).1) (fun i => (v i).2)
    (fun i => (w i).1) (fun i => (w i).2)
  exact ⟨c, (congrArg₂ (· * ·) ha hb).trans hc⟩

/-- The vector of a product of two Pauli operators is the sum of their vectors. -/
theorem choose_vector_mul (P Q : pauliGroup ι) : (existsUnique_vector (P * Q)).choose =
    (existsUnique_vector P).choose + (existsUnique_vector Q).choose :=
  ((existsUnique_vector (P * Q)).choose_spec.2 _ (exists_mul_eq
    (existsUnique_vector P).choose_spec.1 (existsUnique_vector Q).choose_spec.1)).symm

/-- The binary vector of a Pauli operator `P`: the only vector of pairs of bits `(x i, z i)` such
that `P` is one of the phases `1, i, -1, -i` times `X(x) Z(z)`. It sends products of operators to
sums of vectors: it is the quotient of the Pauli group by the phases, written additively.

See more: haah-local-stabilizer-codes p.2
Convention: a vector is a family of pairs of bits, with the `X`-bit first. -/
def binaryVector : pauliGroup ι →* Multiplicative (ι → ZMod 2 × ZMod 2) :=
  MonoidHom.mk' (fun P => .ofAdd fun i => (existsUnique_vector P).choose i) fun P Q => by
    rw [choose_vector_mul]
    rfl

/-- The binary space of a group `S` of Pauli operators: the subspace of the binary vectors of its
elements. For a stabilizer group it is isotropic for the commutation form.

See more: haah-local-stabilizer-codes p.2
Convention: for a group of unitary operators that are not all Pauli operators, only the Pauli operators in it count. -/
def binarySpace (S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))) :
    Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  AddSubgroup.toZModSubmodule 2
    (AddSubgroup.toSubgroup.symm ((S.subgroupOf (pauliGroup ι)).map binaryVector))

end Published.Stabilizer
