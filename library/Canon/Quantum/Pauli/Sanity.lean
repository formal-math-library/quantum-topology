import Canon.Quantum.Pauli
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for the Pauli operators on a register of qubits

The tests compute the three Pauli operators on basis vectors and on arbitrary vectors, recover the
familiar `2 × 2` matrices on a register with a single qubit, check on two qubits and in general
that the other tensor factors are left alone, and prove the relations of the Pauli algebra: each
operator is a self-adjoint involution, two of them on the same qubit anticommute with product `i`
times the third, and operators on different qubits commute.

They then form the spin-`1/2` Heisenberg Hamiltonian `J ∑ (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` of a graph on
the qubits, and in particular of the kagome lattice on the torus: it is Hermitian, the state with
all the spins aligned has energy `J` times the number of edges, and the singlet of two qubits has
exchange energy `-3`.
-/

namespace Quantum

namespace PauliTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bits -/

/-- A bit is `0` or `1`. -/
theorem bit_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

/-- Flipping a bit changes the sign `(-1) ^ t`. -/
theorem neg_one_pow_val_add_one (t : ZMod 2) : (-1 : ℂ) ^ (t + 1).val = -(-1) ^ t.val := by
  rcases bit_cases t with rfl | rfl
  · simp [ZMod.val_one]
  · simp [ZMod.val_one, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- The sign `(-1) ^ t` squares to `1`. -/
theorem neg_one_pow_val_mul_self (t : ZMod 2) : (-1 : ℂ) ^ t.val * (-1) ^ t.val = 1 := by
  rw [← mul_pow]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- For bit strings, `x = y + a` if and only if `y = x + a`. -/
theorem eq_add_iff (x y a : ι → ZMod 2) : x = y + a ↔ y = x + a := by
  constructor <;>
  · rintro rfl
    rw [add_assoc, ZModModule.add_self, add_zero]

omit [Fintype ι] in
/-- Two bit strings differ exactly by the flip of the bit `e` when their bits at `e` differ and all
their other bits agree. -/
theorem eq_add_single_iff (e : ι) (x y : ι → ZMod 2) :
    x = y + Pi.single e 1 ↔ x e = y e + 1 ∧ ∀ i, i ≠ e → x i = y i := by
  constructor
  · rintro rfl
    exact ⟨by simp, fun i hi => by simp [hi]⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases hi : i = e
    · subst hi
      simp [h1]
    · simp [hi, h2 i hi]

/-! ### The action on vectors -/

/-- The value of `σˣ_e ψ` at the bit string `x` is the value of `ψ` at `x` with the bit `e`
flipped. -/
theorem pauliX_apply (e : ι) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (x : ι → ZMod 2) :
    (pauliX e ψ).ofLp x = ψ.ofLp (x + Pi.single e 1) := by
  simp only [pauliX, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + Pi.single e 1)]
  · simp [add_assoc, ZModModule.add_self]
  · intro y _ hy
    rw [if_neg, zero_mul]
    exact fun h => hy ((eq_add_iff _ _ _).mp h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The value of `σᶻ_e ψ` at the bit string `x` is the value of `ψ` at `x`, times the sign
`(-1) ^ x_e`. -/
theorem pauliZ_apply (e : ι) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (x : ι → ZMod 2) :
    (pauliZ e ψ).ofLp x = (-1 : ℂ) ^ (x e).val * ψ.ofLp x := by
  simp only [pauliZ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  rcases bit_cases (x e) with h | h <;> simp [h, ZMod.val_one]

/-- The value of `σʸ_e ψ` at the bit string `x` is the value of `ψ` at `x` with the bit `e`
flipped, times `-i (-1) ^ x_e`. -/
theorem pauliY_apply (e : ι) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (x : ι → ZMod 2) :
    (pauliY e ψ).ofLp x = -(Complex.I * (-1 : ℂ) ^ (x e).val) * ψ.ofLp (x + Pi.single e 1) := by
  simp only [pauliY, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + Pi.single e 1)]
  · rcases bit_cases (x e) with h | h <;>
      simp [h, add_assoc, ZModModule.add_self, ZMod.val_one]
  · intro y _ hy
    rw [if_neg, zero_mul]
    exact fun h => hy ((eq_add_iff _ _ _).mp h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `σˣ_e` sends the basis vector of a bit string `y` to the basis vector of `y` with the bit `e`
flipped: `σˣ |0⟩ = |1⟩` and `σˣ |1⟩ = |0⟩` on the qubit `e`. -/
theorem pauliX_apply_single (e : ι) (y : ι → ZMod 2) :
    pauliX e (EuclideanSpace.single y 1) = EuclideanSpace.single (y + Pi.single e 1) 1 := by
  ext x
  rw [pauliX_apply]
  simp only [PiLp.single_apply]
  by_cases h : x = y + Pi.single e 1
  · rw [if_pos h, if_pos ((eq_add_iff _ _ _).mp h).symm]
  · rw [if_neg h, if_neg fun h' => h ((eq_add_iff _ _ _).mp h'.symm)]

/-- The basis vector of a bit string `y` is an eigenvector of `σᶻ_e`, with eigenvalue `(-1) ^ y_e`:
`σᶻ |0⟩ = |0⟩` and `σᶻ |1⟩ = -|1⟩` on the qubit `e`. -/
theorem pauliZ_apply_single (e : ι) (y : ι → ZMod 2) :
    pauliZ e (EuclideanSpace.single y 1) = (-1 : ℂ) ^ (y e).val • EuclideanSpace.single y 1 := by
  ext x
  rw [pauliZ_apply]
  simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : x = y
  · rw [h]
  · simp [h]

/-- `σʸ_e` sends the basis vector of a bit string `y` to `i (-1) ^ y_e` times the basis vector of
`y` with the bit `e` flipped: `σʸ |0⟩ = i |1⟩` and `σʸ |1⟩ = -i |0⟩` on the qubit `e`. -/
theorem pauliY_apply_single (e : ι) (y : ι → ZMod 2) :
    pauliY e (EuclideanSpace.single y 1) =
      (Complex.I * (-1 : ℂ) ^ (y e).val) • EuclideanSpace.single (y + Pi.single e 1) 1 := by
  ext x
  rw [pauliY_apply]
  simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : x = y + Pi.single e 1
  · rw [if_pos h, if_pos ((eq_add_iff _ _ _).mp h).symm, h]
    simp only [Pi.add_apply, Pi.single_eq_same, neg_one_pow_val_add_one]
    ring
  · rw [if_neg h, if_neg fun h' => h ((eq_add_iff _ _ _).mp h'.symm)]
    simp

/-! ### A single qubit: the three Pauli matrices -/

/-- The basis `|0⟩, |1⟩` of a register with one qubit. -/
noncomputable def ket : Fin 2 → EuclideanSpace ℂ (Unit → ZMod 2) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- On a register with one qubit, the bit string with a single `1` is the bit string `1`. -/
theorem single_unit : (Pi.single () 1 : Unit → ZMod 2) = 1 := by
  funext u
  simp

/-- On a register with one qubit, flipping the bit string `1` gives the bit string `0`. -/
theorem one_add_one_unit : (1 : Unit → ZMod 2) + 1 = 0 :=
  ZModModule.add_self 1

/-- On one qubit, the matrix of `σˣ` in the basis `|0⟩, |1⟩` has rows `(0, 1)` and `(1, 0)`. -/
theorem pauliX_one_qubit :
    (Matrix.of fun i j => inner ℂ (ket i) (pauliX () (ket j))) = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ket, pauliX_apply_single, EuclideanSpace.inner_single_left, single_unit,
      one_add_one_unit]

/-- On one qubit, the matrix of `σʸ` in the basis `|0⟩, |1⟩` has rows `(0, -i)` and `(i, 0)`. -/
theorem pauliY_one_qubit :
    (Matrix.of fun i j => inner ℂ (ket i) (pauliY () (ket j))) =
      !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ket, pauliY_apply_single, EuclideanSpace.inner_single_left, ZMod.val_one, single_unit,
      one_add_one_unit]

/-- On one qubit, the matrix of `σᶻ` in the basis `|0⟩, |1⟩` has rows `(1, 0)` and `(0, -1)`. -/
theorem pauliZ_one_qubit :
    (Matrix.of fun i j => inner ℂ (ket i) (pauliZ () (ket j))) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ket, pauliZ_apply_single, EuclideanSpace.inner_single_left, ZMod.val_one]

/-! ### Two qubits: the other tensor factor is left alone -/

/-- On two qubits, `σˣ` on the first qubit sends `|01⟩` to `|11⟩`. -/
theorem pauliX_two_qubits :
    pauliX (0 : Fin 2) (EuclideanSpace.single ![0, 1] 1) = EuclideanSpace.single ![1, 1] 1 := by
  rw [pauliX_apply_single]
  congr 1
  funext i
  fin_cases i <;> simp

/-- On two qubits, `σᶻ` on the first qubit fixes `|01⟩`, and `σᶻ` on the second qubit sends it to
`-|01⟩`. -/
theorem pauliZ_two_qubits :
    pauliZ (0 : Fin 2) (EuclideanSpace.single ![0, 1] 1) = EuclideanSpace.single ![0, 1] 1 ∧
      pauliZ (1 : Fin 2) (EuclideanSpace.single ![0, 1] 1) =
        -EuclideanSpace.single ![0, 1] 1 := by
  constructor <;> rw [pauliZ_apply_single] <;> simp [ZMod.val_one]

/-- On two qubits, `σʸ` on the second qubit sends `|01⟩` to `-i |00⟩`. -/
theorem pauliY_two_qubits :
    pauliY (1 : Fin 2) (EuclideanSpace.single ![0, 1] 1) =
      -Complex.I • EuclideanSpace.single ![0, 0] 1 := by
  rw [pauliY_apply_single]
  have h : (![0, 1] : Fin 2 → ZMod 2) + Pi.single 1 1 = ![0, 0] := by
    funext i
    fin_cases i
    · simp
    · simpa using (by decide : (1 : ZMod 2) + 1 = 0)
  rw [h]
  simp [ZMod.val_one]

/-- On two qubits, `σˣ` on the first qubit and `σˣ` on the second qubit are different
operators. -/
theorem pauliX_zero_ne_pauliX_one : pauliX (0 : Fin 2) ≠ pauliX (1 : Fin 2) := by
  intro h
  have h1 := congrArg (fun A => (A (EuclideanSpace.single (0 : Fin 2 → ZMod 2) 1)).ofLp
    (Pi.single 0 1)) h
  simp only [pauliX_apply, PiLp.single_apply, ZModModule.add_self, if_true] at h1
  rw [if_neg] at h1
  · exact one_ne_zero h1
  · intro h2
    have h3 := congrFun h2 0
    simp at h3

/-! ### The matrix in the product basis: `σ` on one factor, the identity on the others -/

/-- The matrix `σˣ`, with rows `(0, 1)` and `(1, 0)`, indexed by the two values of a bit. -/
def sigmaX : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The matrix `σʸ`, with rows `(0, -i)` and `(i, 0)`, indexed by the two values of a bit. -/
noncomputable def sigmaY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The matrix `σᶻ`, with rows `(1, 0)` and `(0, -1)`, indexed by the two values of a bit. -/
def sigmaZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The entries of the tensor product of a `2 × 2` matrix `m` at the qubit `e` with identity
matrices at the other qubits: the entry of `m` at the bits at `e`, when all the other bits agree,
and `0` otherwise. -/
theorem prod_single_site (e : ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ) (x y : ι → ZMod 2) :
    ∏ i, (if i = e then m else 1) (x i) (y i) =
      m (x e) (y e) * if ∀ i, i ≠ e → x i = y i then 1 else 0 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (g := fun i => if x i = y i then (1 : ℂ) else 0)]
  · rw [Finset.prod_ite_zero]
    simp
  · intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi), Matrix.one_apply]

/-- A function of two bit strings that vanishes unless they differ exactly by the flip of the bit
`e` is a product of a condition on the bits at `e` and of the condition that the other bits
agree. -/
theorem ite_eq_add_single (e : ι) (x y : ι → ZMod 2) (c : ℂ) :
    (if x = y + Pi.single e 1 then c else 0) =
      (if x e = y e + 1 then c else 0) * if ∀ i, i ≠ e → x i = y i then 1 else 0 := by
  by_cases h1 : x e = y e + 1 <;> by_cases h2 : ∀ i, i ≠ e → x i = y i <;>
    simp [eq_add_single_iff, h1, h2]

/-- The matrix of `σˣ_e` in the basis of bit strings is the tensor product of the matrix `σˣ` at
the qubit `e` with identity matrices at all the other qubits. -/
theorem pauliX_entry (e : ι) (x y : ι → ZMod 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliX e) x y =
      ∏ i, (if i = e then sigmaX else 1) (x i) (y i) := by
  rw [pauliX, StarAlgEquiv.symm_apply_apply, Matrix.of_apply, prod_single_site,
    ite_eq_add_single]
  congr 1
  have h00 : sigmaX 0 0 = 0 := rfl
  have h01 : sigmaX 0 1 = 1 := rfl
  have h10 : sigmaX 1 0 = 1 := rfl
  have h11 : sigmaX 1 1 = 0 := rfl
  rcases bit_cases (x e) with hx | hx <;> rcases bit_cases (y e) with hy | hy <;>
    simp [hx, hy, h00, h01, h10, h11, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- The matrix of `σʸ_e` in the basis of bit strings is the tensor product of the matrix `σʸ` at
the qubit `e` with identity matrices at all the other qubits. -/
theorem pauliY_entry (e : ι) (x y : ι → ZMod 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliY e) x y =
      ∏ i, (if i = e then sigmaY else 1) (x i) (y i) := by
  rw [pauliY, StarAlgEquiv.symm_apply_apply, Matrix.of_apply, prod_single_site,
    ite_eq_add_single]
  congr 1
  have h00 : sigmaY 0 0 = 0 := rfl
  have h01 : sigmaY 0 1 = -Complex.I := rfl
  have h10 : sigmaY 1 0 = Complex.I := rfl
  have h11 : sigmaY 1 1 = 0 := rfl
  rcases bit_cases (x e) with hx | hx <;> rcases bit_cases (y e) with hy | hy <;>
    simp [hx, hy, h00, h01, h10, h11, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- The matrix of `σᶻ_e` in the basis of bit strings is the tensor product of the matrix `σᶻ` at
the qubit `e` with identity matrices at all the other qubits. -/
theorem pauliZ_entry (e : ι) (x y : ι → ZMod 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliZ e) x y =
      ∏ i, (if i = e then sigmaZ else 1) (x i) (y i) := by
  rw [pauliZ, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply, prod_single_site]
  have h00 : sigmaZ 0 0 = 1 := rfl
  have h01 : sigmaZ 0 1 = 0 := rfl
  have h10 : sigmaZ 1 0 = 0 := rfl
  have h11 : sigmaZ 1 1 = -1 := rfl
  by_cases h : x = y
  · subst h
    rcases bit_cases (x e) with hx | hx <;> simp [hx, h00, h11]
  · rw [if_neg h]
    by_cases h' : ∀ i, i ≠ e → x i = y i
    · have hne : x e ≠ y e := fun he => h (funext fun i => by
        by_cases hi : i = e
        · rw [hi, he]
        · exact h' i hi)
      rcases bit_cases (x e) with hx | hx <;> rcases bit_cases (y e) with hy | hy <;>
        simp_all
    · simp [h']

/-! ### The Pauli algebra on one qubit of the register -/

/-- `σˣ` squares to the identity. -/
theorem pauliX_mul_self (e : ι) : pauliX e * pauliX e = 1 := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, add_assoc, ZModModule.add_self, add_zero,
    one_apply_eq_self]

/-- `σʸ` squares to the identity. -/
theorem pauliY_mul_self (e : ι) : pauliY e * pauliY e = 1 := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliY_apply, Pi.add_apply, Pi.single_eq_same, add_assoc,
    ZModModule.add_self, add_zero, neg_one_pow_val_add_one, one_apply_eq_self]
  linear_combination (-(Complex.I * Complex.I) * ψ.ofLp x) * neg_one_pow_val_mul_self (x e) +
    (-ψ.ofLp x) * Complex.I_mul_I

/-- `σᶻ` squares to the identity. -/
theorem pauliZ_mul_self (e : ι) : pauliZ e * pauliZ e = 1 := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliZ_apply, one_apply_eq_self]
  linear_combination ψ.ofLp x * neg_one_pow_val_mul_self (x e)

/-- `σˣ σʸ = i σᶻ` on the same qubit. -/
theorem pauliX_mul_pauliY (e : ι) : pauliX e * pauliY e = Complex.I • pauliZ e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, pauliZ_apply, pauliY_apply, smul_apply,
    PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_same, add_assoc,
    ZModModule.add_self, add_zero, neg_one_pow_val_add_one]
  ring

/-- `σʸ σᶻ = i σˣ` on the same qubit. -/
theorem pauliY_mul_pauliZ (e : ι) : pauliY e * pauliZ e = Complex.I • pauliX e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, pauliZ_apply, pauliY_apply, smul_apply,
    PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_same, neg_one_pow_val_add_one]
  linear_combination (Complex.I * ψ.ofLp (x + Pi.single e 1)) * neg_one_pow_val_mul_self (x e)

/-- `σᶻ σˣ = i σʸ` on the same qubit. -/
theorem pauliZ_mul_pauliX (e : ι) : pauliZ e * pauliX e = Complex.I • pauliY e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, pauliZ_apply, pauliY_apply, smul_apply,
    PiLp.smul_apply, smul_eq_mul]
  linear_combination ((-1 : ℂ) ^ (x e).val * ψ.ofLp (x + Pi.single e 1)) * Complex.I_mul_I

/-- `σʸ = i σˣ σᶻ` on the same qubit. -/
theorem pauliY_eq (e : ι) : pauliY e = Complex.I • (pauliX e * pauliZ e) := by
  ext ψ x
  simp only [smul_apply, mul_apply_eq_comp, PiLp.smul_apply, smul_eq_mul, pauliX_apply,
    pauliZ_apply, pauliY_apply, Pi.add_apply, Pi.single_eq_same, neg_one_pow_val_add_one]
  ring

/-- `σˣ` and `σᶻ` on the same qubit anticommute. -/
theorem pauliX_mul_pauliZ (e : ι) : pauliX e * pauliZ e = -(pauliZ e * pauliX e) := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, pauliZ_apply, neg_apply, PiLp.neg_apply,
    Pi.add_apply, Pi.single_eq_same, neg_one_pow_val_add_one]
  ring

/-- `σˣ` and `σʸ` on the same qubit anticommute. -/
theorem pauliX_mul_pauliY_eq_neg (e : ι) : pauliX e * pauliY e = -(pauliY e * pauliX e) := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, pauliY_apply, neg_apply, PiLp.neg_apply,
    Pi.add_apply, Pi.single_eq_same, neg_one_pow_val_add_one]
  ring

/-- `σʸ` and `σᶻ` on the same qubit anticommute. -/
theorem pauliY_mul_pauliZ_eq_neg (e : ι) : pauliY e * pauliZ e = -(pauliZ e * pauliY e) := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliY_apply, pauliZ_apply, neg_apply, PiLp.neg_apply,
    Pi.add_apply, Pi.single_eq_same, neg_one_pow_val_add_one]
  ring

/-! ### Adjoints -/

/-- `σˣ` is self-adjoint. -/
theorem star_pauliX (e : ι) : star (pauliX e) = pauliX e := by
  rw [pauliX, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.of_apply, eq_add_iff y x]
  split_ifs <;> simp

/-- `σʸ` is self-adjoint. -/
theorem star_pauliY (e : ι) : star (pauliY e) = pauliY e := by
  rw [pauliY, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.of_apply, eq_add_iff y x]
  by_cases h : x = y + Pi.single e 1
  · rw [if_pos h, if_pos h, h]
    rcases bit_cases (y e) with hy | hy <;>
      simp [hy, (by decide : (1 : ZMod 2) + 1 = 0)]
  · rw [if_neg h, if_neg h, star_zero]

/-- `σᶻ` is self-adjoint. -/
theorem star_pauliZ (e : ι) : star (pauliZ e) = pauliZ e := by
  rw [pauliZ, ← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply]
  split_ifs <;> simp

/-- `σˣ` is unitary. -/
theorem pauliX_mem_unitary (e : ι) :
    pauliX e ∈ unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [Unitary.mem_iff, star_pauliX, pauliX_mul_self]
  exact ⟨rfl, rfl⟩

/-- `σʸ` is unitary. -/
theorem pauliY_mem_unitary (e : ι) :
    pauliY e ∈ unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [Unitary.mem_iff, star_pauliY, pauliY_mul_self]
  exact ⟨rfl, rfl⟩

/-- `σᶻ` is unitary. -/
theorem pauliZ_mem_unitary (e : ι) :
    pauliZ e ∈ unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [Unitary.mem_iff, star_pauliZ, pauliZ_mul_self]
  exact ⟨rfl, rfl⟩

/-! ### Operators on different qubits commute -/

/-- Two operators `σˣ` commute, on any two qubits. -/
theorem pauliX_mul_pauliX_comm (e f : ι) : pauliX e * pauliX f = pauliX f * pauliX e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply]
  rw [add_right_comm]

/-- Two operators `σᶻ` commute, on any two qubits. -/
theorem pauliZ_mul_pauliZ_comm (e f : ι) : pauliZ e * pauliZ f = pauliZ f * pauliZ e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliZ_apply]
  ring

/-- `σˣ` and `σᶻ` on different qubits commute. -/
theorem pauliX_mul_pauliZ_comm {e f : ι} (h : e ≠ f) :
    pauliX e * pauliZ f = pauliZ f * pauliX e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, pauliZ_apply, Pi.add_apply,
    Pi.single_eq_of_ne' h, add_zero]

/-- `σˣ` and `σʸ` on different qubits commute. -/
theorem pauliX_mul_pauliY_comm {e f : ι} (h : e ≠ f) :
    pauliX e * pauliY f = pauliY f * pauliX e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply, pauliY_apply, Pi.add_apply,
    Pi.single_eq_of_ne' h, add_zero]
  rw [add_right_comm]

/-- `σʸ` and `σᶻ` on different qubits commute. -/
theorem pauliY_mul_pauliZ_comm {e f : ι} (h : e ≠ f) :
    pauliY e * pauliZ f = pauliZ f * pauliY e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliY_apply, pauliZ_apply, Pi.add_apply,
    Pi.single_eq_of_ne' h, add_zero]
  ring

/-- Two operators `σʸ` on different qubits commute. -/
theorem pauliY_mul_pauliY_comm {e f : ι} (h : e ≠ f) :
    pauliY e * pauliY f = pauliY f * pauliY e := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliY_apply, Pi.add_apply, Pi.single_eq_of_ne' h,
    Pi.single_eq_of_ne' h.symm, add_zero]
  rw [add_right_comm]
  ring

/-! ### The Heisenberg Hamiltonian -/

/-- The Heisenberg exchange term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of the two qubits `e` and `f`. -/
noncomputable def exchange (e f : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  pauliX e * pauliX f + pauliY e * pauliY f + pauliZ e * pauliZ f

/-- The spin-`1/2` Heisenberg Hamiltonian `J ∑ (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` on the kagome lattice on
the torus with `L × L` unit cells. There is a qubit on each vertex `(x, y, s)`, the site `s` of the
unit cell `(x, y)`, and the sum is over the six edges attached to each cell: the three sides of its
own triangle, and the three sides of the triangle that its site `1` shares with the site `0` of the
cell `(x + 1, y)` and the site `2` of the cell `(x + 1, y - 1)`. -/
noncomputable def kagomeHeisenberg (L : ℕ) [NeZero L] (J : ℝ) :
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 3 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 3 → ZMod 2) :=
  (J : ℂ) • ∑ x : ZMod L, ∑ y : ZMod L,
    (exchange (x, y, 0) (x, y, 1) + exchange (x, y, 1) (x, y, 2) + exchange (x, y, 2) (x, y, 0) +
      exchange (x, y, 1) (x + 1, y, 0) + exchange (x + 1, y, 0) (x + 1, y - 1, 2) +
      exchange (x + 1, y - 1, 2) (x, y, 1))

/-- The exchange term of two different qubits fixes the basis vectors whose bits at the two qubits
agree. -/
theorem exchange_apply_single_of_eq {e f : ι} (h : e ≠ f) (y : ι → ZMod 2) (hy : y e = y f) :
    exchange e f (EuclideanSpace.single y 1) = EuclideanSpace.single y 1 := by
  simp only [exchange, add_apply, mul_apply_eq_comp, pauliX_apply_single, pauliY_apply_single,
    pauliZ_apply_single, map_smul, Pi.add_apply, Pi.single_eq_of_ne h, add_zero, hy]
  rcases bit_cases (y f) with h0 | h0 <;>
    simp [h0, ZMod.val_one, smul_smul, Complex.I_mul_I]

/-- On the basis vectors whose bits at the two qubits differ, the exchange term of two different
qubits is twice the exchange of the two bits minus the identity. -/
theorem exchange_apply_single_of_ne {e f : ι} (h : e ≠ f) (y : ι → ZMod 2) (hy : y e ≠ y f) :
    exchange e f (EuclideanSpace.single y 1) =
      (2 : ℂ) • EuclideanSpace.single (y + Pi.single f 1 + Pi.single e 1) 1 -
        EuclideanSpace.single y 1 := by
  simp only [exchange, add_apply, mul_apply_eq_comp, pauliX_apply_single, pauliY_apply_single,
    pauliZ_apply_single, map_smul, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  rcases bit_cases (y e) with h0 | h0 <;> rcases bit_cases (y f) with h1 | h1
  · exact absurd (h0.trans h1.symm) hy
  · simp only [h0, h1, ZMod.val_one, ZMod.val_zero, smul_smul, pow_zero, pow_one, mul_one,
      mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    module
  · simp only [h0, h1, ZMod.val_one, ZMod.val_zero, pow_zero, pow_one, mul_one, mul_neg,
      neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_neg, one_smul]
    module
  · exact absurd (h0.trans h1.symm) hy

/-- The singlet of two different qubits, the difference of a basis vector whose bits at the two
qubits differ and of the one with these two bits exchanged, is an eigenvector of their exchange
term with eigenvalue `-3`. -/
theorem exchange_apply_singlet {e f : ι} (h : e ≠ f) (y : ι → ZMod 2) (hy : y e ≠ y f) :
    exchange e f (EuclideanSpace.single y 1 -
        EuclideanSpace.single (y + Pi.single f 1 + Pi.single e 1) 1) =
      (-3 : ℂ) • (EuclideanSpace.single y 1 -
        EuclideanSpace.single (y + Pi.single f 1 + Pi.single e 1) 1) := by
  have hy' : (y + Pi.single f 1 + Pi.single e 1 : ι → ZMod 2) e ≠
      (y + Pi.single f 1 + Pi.single e 1 : ι → ZMod 2) f := by
    simpa [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm] using hy
  have hback : y + Pi.single f 1 + Pi.single e 1 + Pi.single f 1 + Pi.single e 1 = y := by
    rw [add_right_comm (y + Pi.single f 1), add_assoc y, ZModModule.add_self, add_zero, add_assoc,
      ZModModule.add_self, add_zero]
  rw [map_sub, exchange_apply_single_of_ne h y hy, exchange_apply_single_of_ne h _ hy', hback]
  module

/-- On two qubits the singlet `|01⟩ - |10⟩` is an eigenvector of the Heisenberg Hamiltonian of the
single edge, with eigenvalue `-3 J`. -/
theorem heisenberg_two_qubits_singlet (J : ℝ) :
    ((J : ℂ) • exchange (0 : Fin 2) 1)
        (EuclideanSpace.single ![0, 1] 1 - EuclideanSpace.single ![1, 0] 1) =
      (-3 * J : ℂ) • (EuclideanSpace.single ![0, 1] 1 - EuclideanSpace.single ![1, 0] 1) := by
  have h10 : (![0, 1] : Fin 2 → ZMod 2) + Pi.single 1 1 + Pi.single 0 1 = ![1, 0] := by
    decide
  have h := exchange_apply_singlet (e := (0 : Fin 2)) (f := 1) (by decide) ![0, 1] (by decide)
  rw [h10] at h
  rw [smul_apply, h, smul_smul]
  congr 1
  ring

/-- The exchange term does not depend on the order of the two qubits. -/
theorem exchange_comm (e f : ι) : exchange e f = exchange f e := by
  rcases eq_or_ne e f with rfl | h
  · rfl
  · rw [exchange, exchange, pauliX_mul_pauliX_comm, pauliY_mul_pauliY_comm h,
      pauliZ_mul_pauliZ_comm]

/-- The exchange term of two qubits is Hermitian. -/
theorem star_exchange (e f : ι) : star (exchange e f) = exchange e f := by
  have hX := star_pauliX (ι := ι)
  have hY := star_pauliY (ι := ι)
  have hZ := star_pauliZ (ι := ι)
  conv_rhs => rw [exchange_comm e f]
  simp only [exchange, ContinuousLinearMap.star_eq_adjoint] at hX hY hZ ⊢
  rw [map_add, map_add]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hX, hY, hZ]

/-- The Heisenberg Hamiltonian `J ∑ (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)`, the sum being over a finite set of
edges between the qubits and the coupling `J` real, is Hermitian. -/
theorem star_heisenberg (J : ℝ) (edges : Finset (ι × ι)) :
    star ((J : ℂ) • ∑ p ∈ edges, exchange p.1 p.2) = (J : ℂ) • ∑ p ∈ edges, exchange p.1 p.2 := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, ContinuousLinearMap.star_eq_adjoint,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← ContinuousLinearMap.star_eq_adjoint, star_exchange]

/-- The basis vector `|0…0⟩`, with all the spins aligned, is an eigenvector of the Heisenberg
Hamiltonian of a finite set of edges with different ends, with eigenvalue `J` times the number of
edges. -/
theorem heisenberg_apply_single_zero (J : ℝ) (edges : Finset (ι × ι))
    (hedges : ∀ p ∈ edges, p.1 ≠ p.2) :
    ((J : ℂ) • ∑ p ∈ edges, exchange p.1 p.2) (EuclideanSpace.single 0 1) =
      ((J : ℂ) * edges.card) • EuclideanSpace.single 0 1 := by
  rw [smul_apply, sum_apply,
    Finset.sum_congr rfl fun p hp => exchange_apply_single_of_eq (hedges p hp) 0 rfl,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- The Heisenberg Hamiltonian on the kagome lattice on the torus is Hermitian. -/
theorem star_kagomeHeisenberg (L : ℕ) [NeZero L] (J : ℝ) :
    star (kagomeHeisenberg L J) = kagomeHeisenberg L J := by
  have hadd : ∀ A B : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 3 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 3 → ZMod 2),
      star A = A → star B = B → star (A + B) = A + B := by
    intro A B hA hB
    rw [ContinuousLinearMap.star_eq_adjoint] at hA hB ⊢
    rw [map_add, hA, hB]
  rw [kagomeHeisenberg, star_smul, Complex.star_def, Complex.conj_ofReal,
    ContinuousLinearMap.star_eq_adjoint, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (star_exchange _ _) (star_exchange _ _))
    (star_exchange _ _)) (star_exchange _ _)) (star_exchange _ _)) (star_exchange _ _)

/-- On the kagome lattice on the torus with `L × L` unit cells, the basis vector `|0…0⟩` with all
the spins aligned is an eigenvector of the Heisenberg Hamiltonian with eigenvalue `6 J L²`: the
coupling times the number of edges. -/
theorem kagomeHeisenberg_apply_single_zero (L : ℕ) [NeZero L] (J : ℝ) :
    kagomeHeisenberg L J (EuclideanSpace.single 0 1) =
      (6 * J * (L : ℂ) ^ 2) • EuclideanSpace.single 0 1 := by
  have hterm : ∀ (s t : Fin 3), s ≠ t → ∀ x y x' y' : ZMod L,
      exchange ((x, y, s) : ZMod L × ZMod L × Fin 3) (x', y', t)
        (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    fun s t hst x y x' y' => exchange_apply_single_of_eq
      (fun h => hst (congrArg (fun v : ZMod L × ZMod L × Fin 3 => v.2.2) h)) 0 rfl
  simp only [kagomeHeisenberg, smul_apply, sum_apply, add_apply, hterm 0 1 (by decide),
    hterm 1 2 (by decide), hterm 2 0 (by decide), hterm 1 0 (by decide), hterm 0 2 (by decide),
    hterm 2 1 (by decide), Finset.sum_const, Finset.card_univ, ZMod.card,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-! ### What the Pauli operators are not -/

/-- `σˣ` is not the identity: it moves every basis vector. -/
theorem pauliX_ne_one (e : ι) : pauliX e ≠ 1 := by
  intro h
  have h1 := congrArg (fun A => (A (EuclideanSpace.single (0 : ι → ZMod 2) 1)).ofLp 0) h
  simp only [pauliX_apply, PiLp.single_apply, one_apply_eq_self, zero_add, if_true] at h1
  rw [if_neg] at h1
  · exact zero_ne_one h1
  · intro h2
    have h3 := congrFun h2 e
    simp at h3

/-- `σᶻ` is not the identity: it reverses the basis vector of the bit string with a single `1`
at `e`. -/
theorem pauliZ_ne_one (e : ι) : pauliZ e ≠ 1 := by
  intro h
  have h1 := congrArg (fun A =>
    (A (EuclideanSpace.single (Pi.single e 1 : ι → ZMod 2) 1)).ofLp (Pi.single e 1)) h
  simp only [pauliZ_apply, PiLp.single_apply, one_apply_eq_self, if_true, Pi.single_eq_same,
    ZMod.val_one, pow_one, mul_one] at h1
  norm_num at h1

/-- `σˣ` and `σᶻ` on the same qubit are different operators. -/
theorem pauliX_ne_pauliZ (e : ι) : pauliX e ≠ pauliZ e := by
  intro h
  have h1 := pauliX_mul_pauliZ e
  rw [h, pauliZ_mul_self] at h1
  have h2 := congrArg (fun A => (A (EuclideanSpace.single (0 : ι → ZMod 2) 1)).ofLp 0) h1
  simp only [one_apply_eq_self, neg_apply, PiLp.neg_apply, PiLp.single_apply, if_true] at h2
  norm_num at h2

/-- The matrix of `σˣ` has trace zero. -/
theorem trace_pauliX (e : ι) :
    Matrix.trace ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliX e)) = 0 := by
  rw [pauliX, StarAlgEquiv.symm_apply_apply, Matrix.trace]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.of_apply, if_neg]
  intro h
  have h1 := congrFun h e
  simp at h1

/-- The matrix of `σʸ` has trace zero. -/
theorem trace_pauliY (e : ι) :
    Matrix.trace ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliY e)) = 0 := by
  rw [pauliY, StarAlgEquiv.symm_apply_apply, Matrix.trace]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.of_apply, if_neg]
  intro h
  have h1 := congrFun h e
  simp at h1

/-- The matrix of `σᶻ` has trace zero: flipping the bit `e` pairs the bit strings with eigenvalue
`1` with those with eigenvalue `-1`. -/
theorem trace_pauliZ (e : ι) :
    Matrix.trace ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliZ e)) = 0 := by
  rw [pauliZ, StarAlgEquiv.symm_apply_apply, Matrix.trace_diagonal]
  have h : ∀ x : ι → ZMod 2, (if x e = 0 then (1 : ℂ) else -1) = (-1 : ℂ) ^ (x e).val := by
    intro x
    rcases bit_cases (x e) with hx | hx <;> simp [hx, ZMod.val_one]
  simp only [h]
  have h2 : ∑ x : ι → ZMod 2, (-1 : ℂ) ^ (x e).val =
      ∑ x : ι → ZMod 2, (-1 : ℂ) ^ ((x + Pi.single e 1 : ι → ZMod 2) e).val :=
    (Fintype.sum_equiv (Equiv.addRight (Pi.single e 1)) _ _ fun x => rfl).symm
  simp only [Pi.add_apply, Pi.single_eq_same, neg_one_pow_val_add_one, Finset.sum_neg_distrib]
    at h2
  have h3 : (2 : ℂ) * ∑ x : ι → ZMod 2, (-1 : ℂ) ^ (x e).val = 0 := by linear_combination h2
  simpa using h3

end PauliTest

end Quantum
