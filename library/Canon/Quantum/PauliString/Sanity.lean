import Canon.Quantum.Pauli
import Canon.Quantum.PauliString
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the products of Pauli operators on a register of qubits

The tests compute the strings `X(c)` and `Z(c)` on basis vectors and on arbitrary vectors, identify
them with the products of the one-qubit Pauli operators `σˣ` and `σᶻ` over the qubits where the
pattern `c` is `1`, and prove their relations: strings of one kind multiply by adding the patterns,
each string is a Hermitian involution, and `X(c)` and `Z(d)` commute up to the sign
`(-1) ^ (c ⬝ d)`, so that they commute exactly when the patterns share an even number of qubits.
-/

namespace Quantum

namespace PauliStringTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bits -/

/-- A bit is `0` or `1`. -/
theorem bit_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

omit [Fintype ι] [DecidableEq ι] in
/-- For bit strings, `x = y + a` if and only if `y = x + a`. -/
theorem eq_add_iff (x y a : ι → ZMod 2) : x = y + a ↔ y = x + a := by
  constructor <;>
  · rintro rfl
    rw [add_assoc, ZModModule.add_self, add_zero]

omit [DecidableEq ι] in
/-- The dot product of two bit patterns is the parity of the number of qubits where both are
`1`. -/
theorem dotProduct_eq_card (c x : ι → ZMod 2) :
    c ⬝ᵥ x = ((Finset.univ.filter fun i => c i = 1 ∧ x i = 1).card : ZMod 2) := by
  rw [dotProduct, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases bit_cases (c i) with h | h <;> rcases bit_cases (x i) with h' | h' <;> simp [h, h']

/-- The sign `(-1) ^ t` of a bit that is the parity of `n` is `(-1) ^ n`. -/
theorem neg_one_pow_val_natCast (n : ℕ) : (-1 : ℂ) ^ ((n : ZMod 2)).val = (-1) ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  simp

/-! ### The action on vectors -/

/-- The value of `X(c) ψ` at the bit string `x` is the value of `ψ` at `x + c`. -/
theorem pauliXString_apply (c : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (x : ι → ZMod 2) : (pauliXString c ψ).ofLp x = ψ.ofLp (x + c) := by
  simp only [pauliXString, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + c)]
  · simp [add_assoc, ZModModule.add_self]
  · intro y _ hy
    rw [if_neg, zero_mul]
    exact fun h => hy ((eq_add_iff _ _ _).mp h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The value of `Z(c) ψ` at the bit string `x` is the value of `ψ` at `x`, times the sign
`(-1) ^ (c ⬝ x)`. -/
theorem pauliZString_apply (c : ι → ZMod 2) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (x : ι → ZMod 2) :
    (pauliZString c ψ).ofLp x = (-1 : ℂ) ^ (c ⬝ᵥ x).val * ψ.ofLp x := by
  simp only [pauliZString, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rcases bit_cases (c ⬝ᵥ x) with h | h <;> simp [h, ZMod.val_one]

/-- `X(c)` sends the basis vector of a bit string `y` to the basis vector of `y + c`: it flips the
bits of `y` at the qubits where `c` is `1`. -/
theorem pauliXString_apply_single (c y : ι → ZMod 2) :
    pauliXString c (EuclideanSpace.single y 1) = EuclideanSpace.single (y + c) 1 := by
  ext x
  rw [pauliXString_apply]
  simp only [PiLp.single_apply]
  by_cases h : x = y + c
  · rw [if_pos h, if_pos ((eq_add_iff _ _ _).mp h).symm]
  · rw [if_neg h, if_neg fun h' => h ((eq_add_iff _ _ _).mp h'.symm)]

/-- The basis vector of a bit string `y` is an eigenvector of `Z(c)`, with eigenvalue
`(-1) ^ (c ⬝ y)`. -/
theorem pauliZString_apply_single (c y : ι → ZMod 2) :
    pauliZString c (EuclideanSpace.single y 1) =
      (-1 : ℂ) ^ (c ⬝ᵥ y).val • EuclideanSpace.single y 1 := by
  ext x
  rw [pauliZString_apply]
  simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : x = y
  · rw [h]
  · simp [h]

/-- The eigenvalue of `Z(c)` on the basis vector of a bit string `y` is `1` when the number of
qubits where `c` and `y` are both `1` is even, and `-1` when it is odd. -/
theorem pauliZString_apply_single_card (c y : ι → ZMod 2) :
    pauliZString c (EuclideanSpace.single y 1) =
      (-1 : ℂ) ^ (Finset.univ.filter fun i => c i = 1 ∧ y i = 1).card •
        EuclideanSpace.single y 1 := by
  rw [pauliZString_apply_single, dotProduct_eq_card, neg_one_pow_val_natCast]

/-! ### Two qubits -/

/-- On two qubits, `X(1, 1)` flips both bits: it sends `|01⟩` to `|10⟩`. -/
theorem pauliXString_two_qubits :
    pauliXString ![1, 1] (EuclideanSpace.single ![0, 1] 1) = EuclideanSpace.single ![1, 0] 1 := by
  rw [pauliXString_apply_single]
  congr 1
  decide

/-- On two qubits, `Z(1, 1)` sends `|01⟩` to `-|01⟩`, and it fixes `|11⟩`: two signs `-1`
cancel. -/
theorem pauliZString_two_qubits :
    pauliZString ![1, 1] (EuclideanSpace.single ![0, 1] 1) = -EuclideanSpace.single ![0, 1] 1 ∧
      pauliZString ![1, 1] (EuclideanSpace.single ![1, 1] 1) = EuclideanSpace.single ![1, 1] 1 := by
  have h1 : (![1, 1] : Fin 2 → ZMod 2) ⬝ᵥ ![0, 1] = 1 := by decide
  have h2 : (![1, 1] : Fin 2 → ZMod 2) ⬝ᵥ ![1, 1] = 0 := by decide
  constructor <;> rw [pauliZString_apply_single] <;> simp [h1, h2, ZMod.val_one]

/-! ### Strings are the products of the one-qubit Pauli operators -/

/-- The string `X(c)` of the pattern with a single `1`, at the qubit `e`, is the Pauli operator
`σˣ` on the qubit `e`. -/
theorem pauliXString_single (e : ι) : pauliXString (Pi.single e 1) = pauliX e := by
  ext ψ x
  rw [pauliXString_apply]
  simp only [pauliX, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + Pi.single e 1)]
  · simp [add_assoc, ZModModule.add_self]
  · intro y _ hy
    rw [if_neg, zero_mul]
    exact fun h => hy ((eq_add_iff _ _ _).mp h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The string `Z(c)` of the pattern with a single `1`, at the qubit `e`, is the Pauli operator
`σᶻ` on the qubit `e`. -/
theorem pauliZString_single (e : ι) : pauliZString (Pi.single e 1) = pauliZ e := by
  ext ψ x
  rw [pauliZString_apply]
  simp only [pauliZ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  have h : (Pi.single e 1 : ι → ZMod 2) ⬝ᵥ x = x e :=
    (single_dotProduct x 1 e).trans (one_mul _)
  rw [h]
  rcases bit_cases (x e) with h' | h' <;> simp [h', ZMod.val_one]

/-- Strings `X` multiply by adding the patterns. -/
theorem pauliXString_mul (c d : ι → ZMod 2) :
    pauliXString c * pauliXString d = pauliXString (c + d) := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliXString_apply]
  rw [add_assoc]

/-- Strings `Z` multiply by adding the patterns. -/
theorem pauliZString_mul (c d : ι → ZMod 2) :
    pauliZString c * pauliZString d = pauliZString (c + d) := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliZString_apply, add_dotProduct]
  rcases bit_cases (c ⬝ᵥ x) with h | h <;> rcases bit_cases (d ⬝ᵥ x) with h' | h' <;>
    simp [h, h', ZMod.val_one, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- The string `X(0)` of the zero pattern is the identity. -/
theorem pauliXString_zero : pauliXString (0 : ι → ZMod 2) = 1 := by
  ext ψ x
  simp [pauliXString_apply]

/-- The string `Z(0)` of the zero pattern is the identity. -/
theorem pauliZString_zero : pauliZString (0 : ι → ZMod 2) = 1 := by
  ext ψ x
  simp [pauliZString_apply]

/-- A bit pattern is the sum of the patterns with a single `1` over the qubits where it is `1`. -/
theorem sum_single_filter (c : ι → ZMod 2) :
    ∑ i ∈ Finset.univ.filter (fun i => c i = 1), (Pi.single i 1 : ι → ZMod 2) = c := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases bit_cases (c j) with h | h <;> simp [h]

/-- `X(c)` is the product of the Pauli operators `σˣ` over the qubits where `c` is `1`, taken in
any order. -/
theorem pauliXString_eq_prod (c : ι → ZMod 2) :
    pauliXString c = (((Finset.univ.filter fun i => c i = 1).toList.map pauliX).prod) := by
  have h : ∀ l : List ι,
      (l.map pauliX).prod = pauliXString (l.map fun i => (Pi.single i 1 : ι → ZMod 2)).sum := by
    intro l
    induction l with
    | nil => simp [pauliXString_zero]
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
        ← pauliXString_mul, pauliXString_single]
  rw [h, Finset.sum_map_toList, sum_single_filter]

/-- `Z(c)` is the product of the Pauli operators `σᶻ` over the qubits where `c` is `1`, taken in
any order. -/
theorem pauliZString_eq_prod (c : ι → ZMod 2) :
    pauliZString c = (((Finset.univ.filter fun i => c i = 1).toList.map pauliZ).prod) := by
  have h : ∀ l : List ι,
      (l.map pauliZ).prod = pauliZString (l.map fun i => (Pi.single i 1 : ι → ZMod 2)).sum := by
    intro l
    induction l with
    | nil => simp [pauliZString_zero]
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
        ← pauliZString_mul, pauliZString_single]
  rw [h, Finset.sum_map_toList, sum_single_filter]

/-! ### The algebra of strings -/

/-- A string `X` squares to the identity. -/
theorem pauliXString_mul_self (c : ι → ZMod 2) : pauliXString c * pauliXString c = 1 := by
  rw [pauliXString_mul, ZModModule.add_self, pauliXString_zero]

/-- A string `Z` squares to the identity. -/
theorem pauliZString_mul_self (c : ι → ZMod 2) : pauliZString c * pauliZString c = 1 := by
  rw [pauliZString_mul, ZModModule.add_self, pauliZString_zero]

/-- A string `X` is Hermitian. -/
theorem star_pauliXString (c : ι → ZMod 2) : star (pauliXString c) = pauliXString c := by
  rw [pauliXString, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.of_apply, eq_add_iff y x]
  split_ifs <;> simp

/-- A string `Z` is Hermitian. -/
theorem star_pauliZString (c : ι → ZMod 2) : star (pauliZString c) = pauliZString c := by
  rw [pauliZString, ← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply]
  split_ifs <;> simp

/-- A string `X` and a string `Z` commute up to the sign `(-1) ^ (c ⬝ d)`. -/
theorem pauliXString_mul_pauliZString (c d : ι → ZMod 2) :
    pauliXString c * pauliZString d =
      (-1 : ℂ) ^ (c ⬝ᵥ d).val • (pauliZString d * pauliXString c) := by
  ext ψ x
  simp only [mul_apply_eq_comp, smul_apply,
    PiLp.smul_apply, smul_eq_mul, pauliXString_apply, pauliZString_apply, dotProduct_add,
    dotProduct_comm d c]
  rcases bit_cases (d ⬝ᵥ x) with h | h <;> rcases bit_cases (c ⬝ᵥ d) with h' | h' <;>
    simp [h, h', ZMod.val_one, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- A string `X` and a string `Z` commute exactly when their patterns have dot product `0`: when
the number of qubits where both are `1` is even. -/
theorem commute_pauliXString_pauliZString_iff (c d : ι → ZMod 2) :
    Commute (pauliXString c) (pauliZString d) ↔ c ⬝ᵥ d = 0 := by
  rw [Commute, SemiconjBy, pauliXString_mul_pauliZString]
  constructor
  · intro h
    by_contra hcd
    have h1 : c ⬝ᵥ d = 1 := (bit_cases _).resolve_left hcd
    rw [h1, ZMod.val_one, pow_one] at h
    have h2 := congrArg (fun A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ι → ZMod 2) => (A (EuclideanSpace.single 0 1)).ofLp c) h
    simp only [smul_apply, mul_apply_eq_comp,
      PiLp.smul_apply, smul_eq_mul, pauliZString_apply, pauliXString_apply, ZModModule.add_self,
      PiLp.single_apply, if_true] at h2
    have h3 : (2 : ℂ) * (-1 : ℂ) ^ (d ⬝ᵥ c).val = 0 := by linear_combination -h2
    simp at h3
  · intro h
    rw [h, ZMod.val_zero, pow_zero, one_smul]

/-! ### What the strings are not -/

/-- Different patterns have different strings `X`. -/
theorem pauliXString_injective :
    Function.Injective (pauliXString : (ι → ZMod 2) →
      EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  intro c d h
  have h1 := congrArg (fun A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ι → ZMod 2) => (A (EuclideanSpace.single 0 1)).ofLp c) h
  simp only [pauliXString_apply, ZModModule.add_self, PiLp.single_apply, if_true] at h1
  by_contra hne
  rw [if_neg fun h' => hne (by
    have := congrArg (· + d) h'
    simpa [add_assoc, ZModModule.add_self] using this)] at h1
  exact one_ne_zero h1

/-- Different patterns have different strings `Z`. -/
theorem pauliZString_injective :
    Function.Injective (pauliZString : (ι → ZMod 2) →
      EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  intro c d h
  funext e
  have h1 := congrArg (fun A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ι → ZMod 2) =>
      (A (EuclideanSpace.single (Pi.single e 1) 1)).ofLp (Pi.single e 1)) h
  have hs : ∀ a : ι → ZMod 2, a ⬝ᵥ (Pi.single e 1 : ι → ZMod 2) = a e := fun a =>
    (dotProduct_single a 1 e).trans (mul_one _)
  simp only [pauliZString_apply, hs, PiLp.single_apply, if_true, mul_one] at h1
  rcases bit_cases (c e) with hc | hc <;> rcases bit_cases (d e) with hd | hd
  · rw [hc, hd]
  · rw [hc, hd, ZMod.val_zero, ZMod.val_one] at h1
    norm_num at h1
  · rw [hc, hd, ZMod.val_zero, ZMod.val_one] at h1
    norm_num at h1
  · rw [hc, hd]

/-- The string `Z` of a non-zero pattern is not the identity. -/
theorem pauliZString_ne_one {c : ι → ZMod 2} (hc : c ≠ 0) : pauliZString c ≠ 1 := fun h =>
  hc (pauliZString_injective (h.trans pauliZString_zero.symm))

/-- The strings `X` and `Z` of a non-zero pattern are different operators. -/
theorem pauliXString_ne_pauliZString {c : ι → ZMod 2} (hc : c ≠ 0) :
    pauliXString c ≠ pauliZString c := by
  intro h
  have h1 := congrArg (fun A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ι → ZMod 2) => (A (EuclideanSpace.single 0 1)).ofLp c) h
  simp only [pauliXString_apply, pauliZString_apply, ZModModule.add_self, PiLp.single_apply,
    if_true, if_neg hc, mul_zero] at h1
  exact one_ne_zero h1

end PauliStringTest

end Quantum
