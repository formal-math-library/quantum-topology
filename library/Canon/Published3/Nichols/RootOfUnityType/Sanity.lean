import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published3.Nichols.RootOfUnityType
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of braidings of finite Cartan type at a root of unity
-/

namespace Published3.Nichols.IsCartanTypeAt

section

open QuantumGroup CartanDatum

variable {I k : Type*} [Fintype I] [Field k] {C : CartanDatum I} {ζ : kˣ} {q : I → I → kˣ}

/-- The braiding of the positive part of the small quantum group, with the matrix
`ζ ^ (d i * a i j)`. -/
theorem frobeniusLusztig (hC : C.IsFiniteType) (h1 : 1 < orderOf ζ) (ho : Odd (orderOf ζ))
    (hd : ∀ i, (orderOf ζ).Coprime (C.d i)) :
    IsCartanTypeAt C ζ fun i j => ζ ^ ((C.d i : ℤ) * C.cartan i j) := by
  refine ⟨hC, h1, ho, hd, fun i => ?_, fun i j => ?_⟩
  · rw [C.cartan_diag, mul_comm, ← zpow_natCast]
    norm_num
  · rw [C.cartan_diag, ← zpow_add, ← zpow_mul, C.symm j i]
    congr 1
    ring

/-- The diagonal entries all have the order of `ζ`. -/
theorem orderOf_diag (h : IsCartanTypeAt C ζ q) (i : I) : orderOf (q i i) = orderOf ζ := by
  rw [h.diag i]
  exact Nat.Coprime.orderOf_pow
    (Nat.Coprime.mul_right (Nat.coprime_two_right.2 h.odd_orderOf) (h.coprime i))

/-- No diagonal entry is `1`. -/
theorem diag_ne_one (h : IsCartanTypeAt C ζ q) (i : I) : q i i ≠ 1 := fun h1 => by
  have h2 := h.orderOf_diag i
  rw [h1, orderOf_one] at h2
  exact absurd h.one_lt_orderOf (by omega)

/-- The Cartan integers are in the range that makes them unique. -/
theorem neg_cartan_lt (h : IsCartanTypeAt C ζ q) {i j : I} (hij : i ≠ j) :
    -C.cartan i j < orderOf (q i i) := by
  rw [h.orderOf_diag i]
  have h4 := h.isFiniteType.cartan_mul_cartan_lt_four hij
  have hi := C.cartan_nonpos i j hij
  have hj := C.cartan_nonpos j i hij.symm
  obtain ⟨m, hm⟩ := h.odd_orderOf
  have h1 := h.one_lt_orderOf
  by_contra hcon
  have h5 : C.cartan i j ≤ -3 := by omega
  have h3 : C.cartan i j = -3 := by
    rcases hj.eq_or_lt with h0 | h0
    · have hs := C.symm i j
      rw [h0, mul_zero] at hs
      have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
      have := (mul_eq_zero.1 hs).resolve_left hd
      omega
    · have h6 : -3 ≤ C.cartan i j := by nlinarith
      omega
  obtain ⟨-, hd⟩ := h.isFiniteType.cartan_eq_neg_one_of_cartan_eq_neg_three h3
  have ho : orderOf ζ = 3 := by omega
  have hc := h.coprime j
  rw [ho] at hc
  have h3d : 3 ∣ C.d j := ⟨C.d i, by exact_mod_cast hd⟩
  exact absurd (Nat.Coprime.eq_one_of_dvd hc h3d) (by norm_num)

/-- The matrix determines the Cartan matrix. -/
theorem cartan_eq {C' : CartanDatum I} {ζ' : kˣ} (h : IsCartanTypeAt C ζ q)
    (h' : IsCartanTypeAt C' ζ' q) : C.cartan = C'.cartan := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [C.cartan_diag, C'.cartan_diag]
  have h1 := h.neg_cartan_lt hij
  have h2 := h'.neg_cartan_lt hij
  have h3 := C.cartan_nonpos i j hij
  have h4 := C'.cartan_nonpos i j hij
  have h5 : q i i ^ (C.cartan i j - C'.cartan i j) = 1 := by
    rw [zpow_sub, ← h.mul_swap, ← h'.mul_swap, mul_inv_cancel]
  have h6 := orderOf_dvd_iff_zpow_eq_one.2 h5
  have h7 := Int.eq_zero_of_abs_lt_dvd h6 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- A twist-equivalent matrix is of the same type. -/
theorem of_twist {q' : I → I → kˣ} (h : IsCartanTypeAt C ζ q) (hd : ∀ i, q' i i = q i i)
    (hs : ∀ i j, q' i j * q' j i = q i j * q j i) : IsCartanTypeAt C ζ q' :=
  ⟨h.isFiniteType, h.one_lt_orderOf, h.odd_orderOf, h.coprime, fun i => (hd i).trans (h.diag i),
    fun i j => by rw [hs, hd, h.mul_swap]⟩

/-- Each matrix of the type is twist-equivalent to the one of Frobenius and Lusztig. -/
theorem mul_swap_eq (h : IsCartanTypeAt C ζ q) (i j : I) :
    q i j * q j i =
      ζ ^ ((C.d i : ℤ) * C.cartan i j) * ζ ^ ((C.d j : ℤ) * C.cartan j i) := by
  rw [h.mul_swap, h.diag, ← zpow_add, C.symm j i, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- The flip, whose Nichols algebra is the symmetric algebra, is not of this type. -/
theorem not_one [Nonempty I] : ¬ IsCartanTypeAt C ζ fun _ _ => 1 := fun h =>
  h.diag_ne_one (Classical.arbitrary I) rfl

/-- The negative of the flip, whose Nichols algebra is the exterior algebra, is not either. -/
theorem not_neg_one [Nonempty I] : ¬ IsCartanTypeAt C ζ fun _ _ => -1 := fun h => by
  have h1 := h.orderOf_diag (Classical.arbitrary I)
  have h2 : orderOf ζ ∣ 2 := h1 ▸ orderOf_dvd_of_pow_eq_one (neg_one_sq (R := kˣ))
  obtain ⟨m, hm⟩ := h.odd_orderOf
  have h3 := Nat.le_of_dvd two_pos h2
  have := h.one_lt_orderOf
  omega

/-- The type `A₂`: a matrix is of this type exactly when both diagonal entries are `ζ ^ 2` and the
product of the other two is the inverse of `ζ ^ 2`. -/
theorem typeA_two_iff {q : Fin 2 → Fin 2 → kˣ} (h1 : 1 < orderOf ζ) (ho : Odd (orderOf ζ)) :
    IsCartanTypeAt (typeA 2) ζ q ↔
      q 0 0 = ζ ^ 2 ∧ q 1 1 = ζ ^ 2 ∧ q 0 1 * q 1 0 = (ζ ^ 2)⁻¹ := by
  have e01 : (typeA 2).cartan 0 1 = -1 := by decide
  have e10 : (typeA 2).cartan 1 0 = -1 := by decide
  have e00 : (typeA 2).cartan 0 0 = 2 := by decide
  have e11 : (typeA 2).cartan 1 1 = 2 := by decide
  constructor
  · intro h
    have h0 : q 0 0 = ζ ^ 2 := h.diag 0
    refine ⟨h0, h.diag 1, ?_⟩
    rw [h.mul_swap, e01, h0, zpow_neg_one]
  · rintro ⟨h0, h2, h3⟩
    refine ⟨isFiniteType_typeA 2, h1, ho, fun i => Nat.coprime_one_right _, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact h0
      · exact h2
    · intro i j
      fin_cases i <;> fin_cases j
      · change q 0 0 * q 0 0 = q 0 0 ^ (typeA 2).cartan 0 0
        rw [e00, zpow_two]
      · change q 0 1 * q 1 0 = q 0 0 ^ (typeA 2).cartan 0 1
        rw [e01, h3, h0, zpow_neg_one]
      · change q 1 0 * q 0 1 = q 1 1 ^ (typeA 2).cartan 1 0
        rw [e10, mul_comm, h3, h2, zpow_neg_one]
      · change q 1 1 * q 1 1 = q 1 1 ^ (typeA 2).cartan 1 1
        rw [e11, zpow_two]

/-- The type `B₂`, with a short first root: the two conditions on `q 0 1 * q 1 0` agree. -/
theorem typeB2 {q : Fin 2 → Fin 2 → kˣ} (h : IsCartanTypeAt typeB2 ζ q) :
    q 0 0 = ζ ^ 2 ∧ q 1 1 = ζ ^ 4 ∧ q 0 1 * q 1 0 = (ζ ^ 4)⁻¹ := by
  refine ⟨h.diag 0, h.diag 1, ?_⟩
  have e10 : CartanDatum.typeB2.cartan 1 0 = -1 := by decide
  rw [mul_comm, h.mul_swap, e10, zpow_neg_one, show q 1 1 = ζ ^ 4 from h.diag 1]

/-- The order `3` is excluded for the type `G₂`. -/
theorem not_typeG2 {q : Fin 2 → Fin 2 → kˣ} (h3 : orderOf ζ = 3) :
    ¬ IsCartanTypeAt typeG2 ζ q := fun h => by
  have h1 := h.coprime 1
  rw [h3] at h1
  exact absurd h1 (by decide)

/-- There are such matrices: over the complex numbers, for the types `B_n` at a primitive fifth root
of unity. -/
theorem exists_typeB (n : ℕ) : ∃ (ζ : ℂˣ) (q : Fin n → Fin n → ℂˣ),
    orderOf ζ = 5 ∧ IsCartanTypeAt (FiniteTypes.typeB n) ζ q := by
  have h := (Complex.isPrimitiveRoot_exp 5 (by norm_num)).isUnit_unit (by norm_num)
  have h5 := h.eq_orderOf.symm
  refine ⟨_, _, h5, frobeniusLusztig (FiniteTypes.isFiniteType_typeB n) (by rw [h5]; norm_num)
    (by rw [h5]; decide) fun i => ?_⟩
  rw [h5]
  change Nat.Coprime 5 (if _ then _ else _)
  split_ifs <;> decide

end

end Published3.Nichols.IsCartanTypeAt
