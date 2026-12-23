import Canon.Published3.Quantum.SwapGate
import Canon.Quantum.Circuit

/-!
# Tests for the swap gate

The four by four matrix, the action on the basis of bit strings, unitarity, the three controlled
negations that make up the gate, and the gate on two neighbouring qubits of a register.
-/

namespace Published3.SwapGateSanity

open Matrix

/-- On two qubits the gate is the four by four matrix with the rows `1000`, `0010`, `0100`, `0001`,
in the basis `00`, `01`, `10`, `11`. -/
theorem two_qubits :
    (swapGate ℤ (0 : Fin 2) 1).submatrix
        ![![false, false], ![false, true], ![true, false], ![true, true]]
        ![![false, false], ![false, true], ![true, false], ![true, true]] =
      !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
  decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of the matrix. -/
theorem swapGate_apply (R : Type*) [Zero R] [One R] (i j : ι) (x y : ι → Bool) :
    swapGate R i j x y = if x ∘ Equiv.swap i j = y then 1 else 0 := by
  simp only [swapGate, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
  rfl

/-- The gate sends the basis vector of a bit string to that of the string with the bits `i` and `j`
exchanged. -/
theorem swapGate_mulVec_single (i j : ι) (x : ι → Bool) :
    swapGate ℂ i j *ᵥ Pi.single x 1 = Pi.single (x ∘ Equiv.swap i j) 1 := by
  ext y
  have h : y ∘ Equiv.swap i j = x ↔ y = x ∘ Equiv.swap i j := by
    constructor <;> rintro rfl <;> ext k <;> simp
  simp [swapGate_apply, Pi.single_apply, h]

/-- Exchanging twice does nothing. -/
theorem swapGate_mul_self (i j : ι) : swapGate ℂ i j * swapGate ℂ i j = 1 := by
  have h : (Equiv.swap i j).arrowCongr (Equiv.refl Bool) *
      (Equiv.swap i j).arrowCongr (Equiv.refl Bool) = 1 := by
    ext x k
    simp
  rw [swapGate, ← permMatrix_mul, h, permMatrix_one]

/-- The gate is unitary. -/
theorem swapGate_mem_unitaryGroup (i j : ι) : swapGate ℂ i j ∈ unitaryGroup (ι → Bool) ℂ := by
  have h : star (swapGate ℂ i j) = swapGate ℂ i j := by
    rw [star_eq_conjTranspose, swapGate, conjTranspose_permMatrix]
    congr 1
  rw [mem_unitaryGroup_iff, h, swapGate_mul_self]

/-- A qubit is not exchanged with itself. -/
theorem swapGate_self (i : ι) : swapGate ℂ i i = 1 := by
  have h : (Equiv.swap i i).arrowCongr (Equiv.refl Bool) = 1 := by
    ext x k
    simp
  rw [swapGate, h, permMatrix_one]

omit [Fintype ι] in
/-- Three controlled negations, with the control on `i`, on `j` and on `i` again, exchange two
qubits. -/
theorem three_controlled_negations {i j : ι} (h : i ≠ j) (x : ι → Bool) :
    let c (i j : ι) (x : ι → Bool) : ι → Bool := Function.update x j (x i ^^ x j)
    c i j (c j i (c i j x)) = x ∘ Equiv.swap i j := by
  intro c
  ext k
  rcases eq_or_ne k i with rfl | hi
  · rcases hk : x k <;> rcases hj : x j <;> simp [c, h, hk, hj]
  · rcases eq_or_ne k j with rfl | hj
    · simp [c, h, h.symm]
    · simp [c, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- On two neighbouring qubits `p` and `p + 1` of a row of `n` qubits the gate is the two-qubit
gate, tensored with the identity on both sides. -/
theorem placeGate_swapGate (n p : ℕ) (h : p + 2 ≤ n) :
    Quantum.placeGate (swapGate ℂ (0 : Fin 2) 1) n p h =
      swapGate ℂ (⟨p, by omega⟩ : Fin n) ⟨p + 1, by omega⟩ := by
  ext x y
  simp only [Quantum.placeGate, of_apply, swapGate_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => funext fun k => ?_, ?_⟩ rfl rfl
  · have h0 := congrFun h2 0
    have h1' := congrFun h2 1
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1'
    rcases eq_or_ne k ⟨p, by omega⟩ with rfl | hp
    · simpa using h0
    · rcases eq_or_ne k ⟨p + 1, by omega⟩ with rfl | hp'
      · simpa using h1'
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hp hp']
        exact h1 k (by simp only [ne_eq, Fin.ext_iff] at hp hp'; omega)
  · rintro rfl
    refine ⟨fun k hk => ?_, funext fun k => ?_⟩
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;> simp only [ne_eq, Fin.ext_iff] <;>
        omega
    · fin_cases k <;> simp

end Published3.SwapGateSanity
