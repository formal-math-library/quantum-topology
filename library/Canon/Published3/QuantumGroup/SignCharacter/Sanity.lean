/-
Tests for the sign characters of a quantum group.
-/
import Canon.Published3.QuantumGroup.SignCharacter
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the sign characters

* The values on the generators; with all signs `1` the character is the counit.
* The character of a product of signs is the tensor product of the two one-dimensional
  representations.
* The classification: when no `q_i ^ 2` is `1`, in particular when `q` is not a root of unity, and
  `2 ≠ 0`, every algebra map to the ground field is a sign character, for exactly one family of
  signs; there are `2 ^ r` of them for `r` simple roots, two for `𝔰𝔩₂`.
-/

namespace Published3.SignCharacterSanity

open _root_.QuantumGroup

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The character kills the generators `E_i` and `F_i`. -/
theorem signCharacter_E_F (ε : I → ℤˣ) (i : I) :
    signCharacter k q C ε (Uq.E k q _ i) = 0 ∧ signCharacter k q C ε (Uq.F k q _ i) = 0 :=
  ⟨Uq.lift_E .., Uq.lift_F ..⟩

/-- The value on `K_μ` for an element `μ` of the root lattice. -/
theorem signCharacter_K (ε : I → ℤˣ) (μ : I →₀ ℤ) :
    signCharacter k q C ε (Uq.K k q _ μ) = ((μ.prod fun i m => ε i ^ m : ℤˣ) : ℤ) :=
  Uq.lift_K ..

/-- The value on `K_i` and on its inverse is the sign of the index. -/
theorem signCharacter_K_root (ε : I → ℤˣ) (i : I) :
    signCharacter k q C ε (Uq.K k q _ ((RootDatum.rootLattice C).root i)) = (ε i : ℤ) ∧
      signCharacter k q C ε (Uq.K k q _ (-(RootDatum.rootLattice C).root i)) = (ε i : ℤ) := by
  rw [signCharacter_K, signCharacter_K]
  simp [RootDatum.rootLattice, Finsupp.prod_neg_index, Int.units_inv_eq_self]

/-- With all signs `1` the character is the counit, the trivial representation. -/
theorem signCharacter_one :
    signCharacter k q C 1 = Bialgebra.counitAlgHom k (Uq k q (RootDatum.rootLattice C)) := by
  obtain ⟨-, hK, hEF⟩ := (Uq.uniqueHopfAlgebra k q (RootDatum.rootLattice C)).default.2
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · exact (signCharacter_E_F 1 i).1.trans (hEF i).2.2.1.symm
  · exact (signCharacter_E_F 1 i).2.trans (hEF i).2.2.2.1.symm
  · exact ((signCharacter_K 1 μ).trans (by simp)).trans (hK μ).2.1.symm

/-- The characters with values `±1` form a group: the character of a product of signs has on `K_μ`
the product of the values. -/
theorem signCharacter_mul (ε ε' : I → ℤˣ) (μ : I →₀ ℤ) :
    signCharacter k q C (ε * ε') (Uq.K k q _ μ) =
      signCharacter k q C ε (Uq.K k q _ μ) * signCharacter k q C ε' (Uq.K k q _ μ) := by
  simp only [signCharacter_K, Pi.mul_apply, mul_zpow, Finsupp.prod_mul]
  push_cast
  rfl

/-- An algebra map to the ground field kills `E_i` and `F_i` and sends `K_i` to a square root of
`1`, if `q_i ^ 2` is not `1`. -/
theorem character_values (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] k) {i : I}
    (hq : (q ^ C.d i) ^ 2 ≠ 1) :
    φ (Uq.E k q _ i) = 0 ∧ φ (Uq.F k q _ i) = 0 ∧
      φ (Uq.K k q _ ((RootDatum.rootLattice C).root i)) ^ 2 = 1 := by
  set κ := φ (Uq.K k q _ ((RootDatum.rootLattice C).root i)) with hκ
  set κ' := φ (Uq.K k q _ (-(RootDatum.rootLattice C).root i)) with hκ'
  have h1 : κ * κ' = 1 := by rw [hκ, hκ', ← map_mul, Uq.K_mul_K_neg, map_one]
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hp : (RootDatum.rootLattice C).pairing i ((RootDatum.rootLattice C).root i) =
      (C.d i * 2 : ℕ) := by
    rw [LatticeDatum.pairing_root, C.cartan_diag]
    norm_cast
  have hq' : (((q ^ C.d i) ^ 2 : kˣ) : k) ≠ 1 := fun h => hq (Units.ext h)
  have hE : φ (Uq.E k q _ i) = 0 := by
    have h := congrArg φ (Uq.K_mul_E (k := k) (q := q) ((RootDatum.rootLattice C).root i) i)
    rw [hp, zpow_natCast, pow_mul, map_mul, map_smul, map_mul, smul_eq_mul, ← hκ] at h
    by_contra h0
    exact hq' (mul_right_cancel₀ (mul_ne_zero h0 hκ0) (by rw [← h, one_mul, mul_comm]))
  have hF : φ (Uq.F k q _ i) = 0 := by
    have h := congrArg φ (Uq.K_mul_F (k := k) (q := q) ((RootDatum.rootLattice C).root i) i)
    rw [hp, zpow_neg, zpow_natCast, pow_mul, map_mul, map_smul, map_mul, smul_eq_mul, ← hκ] at h
    by_contra h0
    refine hq' ?_
    have := mul_right_cancel₀ (mul_ne_zero h0 hκ0)
      (show ((((q ^ C.d i) ^ 2)⁻¹ : kˣ) : k) * _ = 1 * _ by rw [← h, one_mul, mul_comm])
    simpa using this
  refine ⟨hE, hF, ?_⟩
  have h := congrArg φ (Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i)
  rw [map_sub, map_mul, map_mul, hE, hF, map_smul, map_sub, ← hκ, ← hκ', smul_eq_mul, mul_zero,
    sub_self, eq_comm, mul_eq_zero, inv_eq_zero, sub_eq_zero, sub_eq_zero] at h
  rcases h with h | h
  · refine absurd ?_ hq
    rw [sq]
    exact mul_eq_one_iff_eq_inv.2 (Units.ext h)
  · rw [sq]
    nth_rewrite 2 [h]
    exact h1

/-- **Classification of the one-dimensional representations**: when no `q_i ^ 2` is `1` and
`2 ≠ 0`, every algebra map from the quantum group to the ground field is the sign character of
exactly one family of signs. -/
theorem bijective_signCharacter (h2 : (2 : k) ≠ 0) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) :
    Function.Bijective (signCharacter k q C) := by
  classical
  constructor
  · intro ε ε' h
    funext i
    have h := congrArg (fun φ => φ (Uq.K k q _ ((RootDatum.rootLattice C).root i))) h
    simp only [(signCharacter_K_root _ i).1] at h
    have h3 : (1 : k) ≠ -1 := fun h => h2 (by linear_combination h)
    rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε' i) with h1' | h1' <;> simp_all [eq_comm]
  · intro φ
    refine ⟨fun i => if φ (Uq.K k q _ ((RootDatum.rootLattice C).root i)) = 1 then 1 else -1, ?_⟩
    set χ := signCharacter k q C fun i =>
      if φ (Uq.K k q _ ((RootDatum.rootLattice C).root i)) = 1 then 1 else -1 with hχ
    let S : AddSubgroup (I →₀ ℤ) :=
      { carrier := {μ | χ (Uq.K k q _ μ) = φ (Uq.K k q _ μ)}
        zero_mem' := by simp
        add_mem' := fun {μ ν} (hμ : χ _ = φ _) (hν : χ _ = φ _) => show χ _ = φ _ by
          rw [← Uq.K_mul_K, map_mul, map_mul, hμ, hν]
        neg_mem' := fun {μ} (hμ : χ _ = φ _) => show χ _ = φ _ by
          have h1 : φ (Uq.K k q _ μ) * χ (Uq.K k q _ (-μ)) = 1 := by
            rw [← hμ, ← map_mul, Uq.K_mul_K_neg, map_one]
          have h2 : φ (Uq.K k q _ μ) * φ (Uq.K k q _ (-μ)) = 1 := by
            rw [← map_mul, Uq.K_mul_K_neg, map_one]
          exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm) }
    have hS : ∀ μ, μ ∈ S := fun μ => by
      refine Finsupp.induction_linear μ S.zero_mem (fun _ _ => S.add_mem) fun i n => ?_
      rw [← Finsupp.smul_single_one]
      refine S.zsmul_mem ((signCharacter_K_root _ i).1.trans ?_) n
      rcases sq_eq_one_iff.1 (character_values φ (hq i)).2.2 with h | h
      · simp [h]
      · rw [h, if_neg fun h => h2 (by linear_combination -h)]
        simp
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) hS
    · rw [(character_values φ (hq i)).1, (signCharacter_E_F _ i).1]
    · rw [(character_values φ (hq i)).2.1, (signCharacter_E_F _ i).2]

/-- For `r` simple roots there are `2 ^ r` one-dimensional representations. -/
theorem card_characters [Fintype I] (h2 : (2 : k) ≠ 0) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) :
    Nat.card (Uq k q (RootDatum.rootLattice C) →ₐ[k] k) = 2 ^ Fintype.card I := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_signCharacter h2 hq)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units_int]

/-- The quantum group of `𝔰𝔩₂` over the complex numbers, for `q ^ 2 ≠ 1`, has exactly two
one-dimensional representations. -/
theorem card_characters_sl2 {q : ℂˣ} (hq : q ^ 2 ≠ 1) :
    Nat.card (Uq ℂ q (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[ℂ] ℂ) = 2 := by
  rw [card_characters two_ne_zero fun i => by
    rwa [show (CartanDatum.typeA 1).d i = 1 from rfl, pow_one]]
  simp

end Published3.SignCharacterSanity
