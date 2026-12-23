import Canon.Lemmas.Quantum.Stabilizer.PauliPhases
import Canon.Published.Quantum.WeylOperator
import Canon.Quantum.Pauli
import Canon.Quantum.Stabilizer
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the Weyl operators on a finite abelian group

* The Weyl operators are unitary, multiply and commute up to the phases given by the characters,
  have trace zero apart from the identity, and act irreducibly.
* On `ZMod d` they are the words in the shift and the clock operator, and on the bit strings of a
  register of qubits they are the products of the Pauli operators.
* The Heisenberg–Weyl group with phases of an order `n` that kills `A` has `n |A| ^ 2` elements. On
  a register of qubits, with phases of order four, it is the Pauli group.
* The operators `uᵢ` on a chain have order `d`, neighbours commute up to `exp (2 π I / d)` and the
  others commute. The sums of their powers satisfy the relations of Temperley and Lieb.
-/

namespace Published.Quantum

namespace WeylOperatorTest

section Group

variable {A : Type*}

/-- Two operators that agree on the basis vectors are equal. -/
theorem ext_single [Fintype A] [DecidableEq A] {S T : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A}
    (h : ∀ y, S (EuclideanSpace.single y 1) = T (EuclideanSpace.single y 1)) : S = T := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun A ℂ).toBasis.ext fun y => ?_)
  simpa using h y

variable [AddCommGroup A]

/-- The product of the values of a character at `a` and `-a` is one. -/
theorem apply_mul_apply_neg (χ : AddChar A ℂ) (a : A) : χ a * χ (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

variable [Fintype A] [DecidableEq A]

/-! ### The action on functions -/

/-- The value of `W(a, χ) f` at `x` is the value of `f` at `x - a`, times `χ x`. -/
theorem weylOperator_apply (a : A) (χ : AddChar A ℂ) (f : EuclideanSpace ℂ A) (x : A) :
    (weylOperator a χ f).ofLp x = χ x * f.ofLp (x - a) := by
  simp only [weylOperator, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (x - a)]
  · simp
  · intro y _ hy
    rw [if_neg, zero_mul]
    rintro rfl
    exact hy (by simp)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `W(a, χ)` sends the basis vector of `y` to `χ (y + a)` times the basis vector of `y + a`. -/
theorem weylOperator_single (a : A) (χ : AddChar A ℂ) (y : A) :
    weylOperator a χ (EuclideanSpace.single y 1) = χ (y + a) • EuclideanSpace.single (y + a) 1 := by
  ext x
  rw [weylOperator_apply]
  simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_iff_eq_add]
  split_ifs with h <;> simp [h]

/-! ### The Weyl relations -/

/-- The Weyl operator of zero and the trivial character is the identity. -/
theorem weylOperator_zero_one : weylOperator (0 : A) 1 = 1 := by
  ext f x
  simp [weylOperator_apply]

/-- Weyl operators multiply up to a phase. -/
theorem weylOperator_mul (a b : A) (χ ψ : AddChar A ℂ) :
    weylOperator a χ * weylOperator b ψ = ψ (-a) • weylOperator (a + b) (χ * ψ) := by
  ext f x
  simp only [mul_apply_eq_comp, smul_apply, PiLp.smul_apply, smul_eq_mul, weylOperator_apply,
    AddChar.mul_apply]
  rw [sub_eq_add_neg x a, AddChar.map_add_eq_mul, sub_add_eq_sub_sub, sub_eq_add_neg x a]
  ring

/-- The Weyl relation: two Weyl operators commute up to a phase, which is the value of the first
character at the second element times the inverse of the value of the second at the first. -/
theorem weylOperator_mul_comm (a b : A) (χ ψ : AddChar A ℂ) :
    weylOperator a χ * weylOperator b ψ =
      (χ b * ψ (-a)) • (weylOperator b ψ * weylOperator a χ) := by
  rw [weylOperator_mul, weylOperator_mul, smul_smul, add_comm b a, mul_comm ψ χ]
  congr 1
  linear_combination (-ψ (-a)) * apply_mul_apply_neg χ b

/-- The inverse of `W(a, χ)` is `χ (-a)` times `W(-a, χ⁻¹)`. -/
theorem weylOperator_mul_inv (a : A) (χ : AddChar A ℂ) :
    weylOperator a χ * (χ (-a) • weylOperator (-a) χ⁻¹) = 1 ∧
      (χ (-a) • weylOperator (-a) χ⁻¹) * weylOperator a χ = 1 := by
  constructor
  · rw [mul_smul_comm, weylOperator_mul, smul_smul, add_neg_cancel, mul_inv_cancel,
      weylOperator_zero_one, AddChar.inv_apply, neg_neg, mul_comm, apply_mul_apply_neg, one_smul]
  · rw [smul_mul_assoc, weylOperator_mul, smul_smul, neg_add_cancel, inv_mul_cancel,
      weylOperator_zero_one, neg_neg, mul_comm, apply_mul_apply_neg, one_smul]

/-- The adjoint of `W(a, χ)` is its inverse, `χ (-a)` times `W(-a, χ⁻¹)`. -/
theorem star_weylOperator (a : A) (χ : AddChar A ℂ) :
    star (weylOperator a χ) = χ (-a) • weylOperator (-a) χ⁻¹ := by
  rw [weylOperator, weylOperator, ← map_star, ← map_smul]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, AddChar.inv_apply,
    eq_comm (a := y), ← sub_eq_add_neg, eq_sub_iff_add_eq]
  split_ifs with h
  · rw [← AddChar.map_add_eq_mul, ← h, ← neg_add_rev, AddChar.map_neg_eq_conj]
    rfl
  · simp

/-- Weyl operators are unitary. -/
theorem weylOperator_mem_unitary (a : A) (χ : AddChar A ℂ) :
    weylOperator a χ ∈ unitary (EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) := by
  rw [Unitary.mem_iff, star_weylOperator]
  exact (weylOperator_mul_inv a χ).symm

/-- The powers of a Weyl operator whose character is trivial on its element. -/
theorem weylOperator_pow {a : A} {χ : AddChar A ℂ} (h : χ a = 1) (k : ℕ) :
    weylOperator a χ ^ k = weylOperator (k • a) (χ ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, pow_zero, weylOperator_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, weylOperator_mul, ← smul_neg, AddChar.map_nsmul_eq_pow,
      AddChar.map_neg_eq_inv, h, inv_one, one_pow, one_smul, succ_nsmul, pow_succ]

/-- A non-zero multiple of a Weyl operator determines the factor, the element and the character. -/
theorem smul_weylOperator_inj {ξ η : ℂ} (hξ : ξ ≠ 0) {a b : A} {χ ψ : AddChar A ℂ}
    (h : ξ • weylOperator a χ = η • weylOperator b ψ) : ξ = η ∧ a = b ∧ χ = ψ := by
  have h1 : ∀ x y, ξ * (χ x * (if x - a = y then 1 else 0)) =
      η * (ψ x * (if x - b = y then 1 else 0)) := fun x y => by
    have h2 := congrArg (fun T : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A =>
      (T (EuclideanSpace.single y 1)).ofLp x) h
    simpa only [smul_apply, PiLp.smul_apply, smul_eq_mul, weylOperator_apply,
      PiLp.single_apply] using h2
  have hab : a = b := by
    by_contra hab
    have h2 := h1 a 0
    rw [sub_self, if_pos rfl, if_neg (sub_ne_zero.mpr hab), mul_one, mul_zero, mul_zero] at h2
    exact mul_ne_zero hξ (fun h3 => by simpa [h3] using apply_mul_apply_neg χ a) h2
  subst hab
  have h3 : ∀ x, ξ * χ x = η * ψ x := fun x => by simpa using h1 x (x - a)
  have hη : ξ = η := by simpa using h3 0
  subst hη
  exact ⟨rfl, rfl, DFunLike.ext _ _ fun x => mul_left_cancel₀ hξ (h3 x)⟩

/-- The trace of a Weyl operator is zero, except for that of the identity. -/
theorem trace_weylOperator (a : A) (χ : AddChar A ℂ) [Decidable (a = 0 ∧ χ = 1)] :
    LinearMap.trace ℂ (EuclideanSpace ℂ A) (weylOperator a χ) =
      if a = 0 ∧ χ = 1 then (Fintype.card A : ℂ) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun A ℂ).toBasis]
  have h : ∀ x : A, Matrix.diag (LinearMap.toMatrix (EuclideanSpace.basisFun A ℂ).toBasis
      (EuclideanSpace.basisFun A ℂ).toBasis (weylOperator a χ)) x = if a = 0 then χ x else 0 := by
    intro x
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp [weylOperator_apply, PiLp.single_apply]
  simp only [Matrix.trace, h]
  by_cases ha : a = 0
  · classical
    simp only [ha, if_true, true_and, AddChar.sum_eq_ite]
    rfl
  · simp [ha]

/-- The Weyl operators act irreducibly: an operator that commutes with all of them is a scalar. -/
theorem exists_eq_smul_one_of_commute (T : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)
    (h : ∀ a χ, Commute T (weylOperator a χ)) : ∃ c : ℂ, T = c • 1 := by
  have hT : ∀ a χ f, T (weylOperator a χ f) = weylOperator a χ (T f) := fun a χ f =>
    DFunLike.congr_fun (h a χ).eq f
  have h0 : T (EuclideanSpace.single 0 1) =
      (T (EuclideanSpace.single 0 1)).ofLp 0 • EuclideanSpace.single 0 1 := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr hx
      have h1 := congrArg (fun f : EuclideanSpace ℂ A => f.ofLp x)
        (hT 0 χ (EuclideanSpace.single 0 1))
      simp only [weylOperator_single, weylOperator_apply, add_zero, AddChar.map_zero_eq_one,
        one_smul, sub_zero] at h1
      have h2 : (T (EuclideanSpace.single 0 1)).ofLp x = 0 := by
        by_contra h3
        exact hχ (mul_right_cancel₀ h3 (by rw [← h1, one_mul]))
      simp [h2, hx]
  refine ⟨(T (EuclideanSpace.single 0 1)).ofLp 0, ext_single fun y => ?_⟩
  have h1 := hT y 1 (EuclideanSpace.single 0 1)
  rw [h0, map_smul, weylOperator_single] at h1
  simpa using h1

/-! ### The Heisenberg–Weyl group -/

/-- If `n` kills `A`, the Heisenberg–Weyl group with phases of order `n` consists of the multiples
`ξ W(a, χ)` of Weyl operators with `ξ ^ n = 1`. -/
theorem mem_heisenbergWeylGroup_iff {n : ℕ} (hn : ∀ a : A, n • a = 0)
    (U : unitary (EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A)) :
    U ∈ heisenbergWeylGroup A n ↔ ∃ (ξ : ℂ) (a : A) (χ : AddChar A ℂ), ξ ^ n = 1 ∧
      (U : EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) = ξ • weylOperator a χ := by
  have hχ : ∀ (χ : AddChar A ℂ) (a : A), χ a ^ n = 1 := fun χ a => by
    rw [← AddChar.map_nsmul_eq_pow, hn, AddChar.map_zero_eq_one]
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem U hU => exact hU
  | one => exact ⟨1, 0, 1, one_pow n, by rw [weylOperator_zero_one, one_smul]; rfl⟩
  | mul U V _ _ hU hV =>
    obtain ⟨ξ, a, χ, hξ, hU⟩ := hU
    obtain ⟨η, b, ψ, hη, hV⟩ := hV
    refine ⟨ξ * η * ψ (-a), a + b, χ * ψ, ?_, ?_⟩
    · rw [mul_pow, mul_pow, hξ, hη, hχ, one_mul, one_mul]
    · rw [Submonoid.coe_mul, hU, hV, smul_mul_smul_comm, weylOperator_mul, smul_smul]
  | inv U _ hU =>
    obtain ⟨ξ, a, χ, hξ, hU⟩ := hU
    refine ⟨star ξ * χ (-a), -a, χ⁻¹, ?_, ?_⟩
    · rw [mul_pow, hχ, mul_one, ← star_pow, hξ, star_one]
    · rw [← Unitary.star_eq_inv, Unitary.coe_star, hU, star_smul, star_weylOperator, smul_smul]

/-- The Heisenberg–Weyl group is finite: with phases of an order `n` that kills `A` it has
`n |A| ^ 2` elements. -/
theorem card_heisenbergWeylGroup {n : ℕ} [NeZero n] (hn : ∀ a : A, n • a = 0) :
    Nat.card (heisenbergWeylGroup A n) = n * Fintype.card A ^ 2 := by
  have hmem : ∀ p : rootsOfUnity n ℂ × A × AddChar A ℂ,
      ((p.1 : ℂˣ) : ℂ) • weylOperator p.2.1 p.2.2 ∈
        unitary (EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ A) := fun p => by
    have h1 := weylOperator_mem_unitary p.2.1 p.2.2
    have h2 : star ((p.1 : ℂˣ) : ℂ) * ((p.1 : ℂˣ) : ℂ) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_eq_one_of_mem_rootsOfUnity p.1.2]
      simp
    rw [Unitary.mem_iff] at h1 ⊢
    rw [star_smul, smul_mul_smul_comm, smul_mul_smul_comm, h1.1, h1.2, h2, mul_comm, h2, one_smul]
    exact ⟨rfl, rfl⟩
  have e : rootsOfUnity n ℂ × A × AddChar A ℂ ≃ heisenbergWeylGroup A n :=
    Equiv.ofBijective (fun p => ⟨⟨_, hmem p⟩, (mem_heisenbergWeylGroup_iff hn _).mpr
      ⟨_, p.2.1, p.2.2, (mem_rootsOfUnity' n _).mp p.1.2, rfl⟩⟩) ⟨fun p q h => by
        obtain ⟨h1, h2, h3⟩ := smul_weylOperator_inj (Units.ne_zero _)
          (congrArg Subtype.val (congrArg Subtype.val h))
        exact Prod.ext (Subtype.ext (Units.ext h1)) (Prod.ext h2 h3), fun U => by
        obtain ⟨ξ, a, χ, hξ, hU⟩ := (mem_heisenbergWeylGroup_iff hn _).mp U.2
        exact ⟨(rootsOfUnity.mkOfPowEq ξ hξ, a, χ), Subtype.ext (Subtype.ext hU.symm)⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Complex.card_rootsOfUnity,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq, pow_two]

end Group

/-! ### The shift and the clock -/

section Cyclic

variable (d : ℕ) [NeZero d]

/-- On a system with `d` basis states, `W(1, 1)` is the shift: it sends the state `j` to the state
`j + 1`, and the last state to the first. -/
theorem weylOperator_shift (j : ZMod d) :
    weylOperator (1 : ZMod d) 1 (EuclideanSpace.single j 1) = EuclideanSpace.single (j + 1) 1 := by
  rw [weylOperator_single, AddChar.one_apply, one_smul]

/-- On a system with `d` basis states, the Weyl operator of the standard character is the clock: it
multiplies the state `j` by `exp (2 π I j / d)`. -/
theorem weylOperator_clock (j : ℤ) :
    weylOperator (0 : ZMod d) ZMod.stdAddChar (EuclideanSpace.single (j : ZMod d) 1) =
      Complex.exp (2 * Real.pi * Complex.I * j / d) • EuclideanSpace.single (j : ZMod d) 1 := by
  rw [weylOperator_single, add_zero, ZMod.stdAddChar_coe]

/-- The value of the standard character at one. -/
theorem stdAddChar_one :
    ZMod.stdAddChar (1 : ZMod d) = Complex.exp (2 * Real.pi * Complex.I / d) := by
  simpa using ZMod.stdAddChar_coe (N := d) 1

/-- The clock times the shift is `exp (2 π I / d)` times the shift times the clock. -/
theorem weylOperator_clock_mul_shift :
    weylOperator (0 : ZMod d) ZMod.stdAddChar * weylOperator (1 : ZMod d) 1 =
      Complex.exp (2 * Real.pi * Complex.I / d) •
        (weylOperator (1 : ZMod d) 1 * weylOperator (0 : ZMod d) ZMod.stdAddChar) := by
  rw [weylOperator_mul_comm, stdAddChar_one, AddChar.one_apply, mul_one]

end Cyclic

/-! ### Registers of qubits -/

section Qubits

variable {ι : Type*} [Fintype ι]

/-- The character `x ↦ (-1) ^ (z ⬝ x)` of the group of the bit strings. -/
noncomputable def signChar (z : ι → ZMod 2) : AddChar (ι → ZMod 2) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom
    (AddMonoidHom.mk' (fun x => z ⬝ᵥ x) fun x y => dotProduct_add z x y)

theorem signChar_apply (z x : ι → ZMod 2) : signChar z x = Quantum.bitSign (z ⬝ᵥ x) := by
  change ZMod.stdAddChar (z ⬝ᵥ x) = _
  rcases Quantum.bit_eq_zero_or_one (z ⬝ᵥ x) with h | h
  · simp [h]
  · rw [h, stdAddChar_one, Quantum.bitSign_one, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring

variable [DecidableEq ι]

/-- Every character of the group of the bit strings is a sign. -/
theorem exists_signChar_eq (χ : AddChar (ι → ZMod 2) ℂ) : ∃ z, χ = signChar z := by
  have h : Function.Injective (signChar : (ι → ZMod 2) → _) := by
    intro z z' h
    funext i
    have h1 := DFunLike.congr_fun h (Pi.single i 1)
    simp only [signChar_apply, dotProduct_single_one] at h1
    rcases Quantum.bit_eq_zero_or_one (z i) with h2 | h2 <;>
      rcases Quantum.bit_eq_zero_or_one (z' i) with h3 | h3 <;> rw [h2, h3] at h1 ⊢ <;>
      norm_num [Quantum.bitSign_one] at h1
  obtain ⟨z, hz⟩ :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, AddChar.card_eq.symm⟩).2 χ
  exact ⟨z, hz.symm⟩

/-- On a register of qubits, the Weyl operator of the bit string `x` and the sign of the bit string
`z` is the product of the operators `σˣ` where `x` is one, followed by the operators `σᶻ` where `z`
is one. -/
theorem weylOperator_eq_pauliString (x z : ι → ZMod 2) :
    weylOperator x (signChar z) = Quantum.pauliZString z * Quantum.pauliXString x := by
  ext f y
  rw [mul_apply_eq_comp, Quantum.pauliZString_apply, Quantum.pauliXString_apply,
    weylOperator_apply, signChar_apply, ZModModule.sub_eq_add]
  rfl

/-- On a register of qubits, the Heisenberg–Weyl group with phases of order four is the Pauli
group. -/
theorem heisenbergWeylGroup_eq_pauliGroup :
    heisenbergWeylGroup (ι → ZMod 2) 4 = Quantum.pauliGroup ι := by
  have h4 : ∀ t : ZMod 2, 4 • t = 0 := by decide
  have hs : ∀ x z : ι → ZMod 2, ∃ b : ℕ, Quantum.pauliZString z * Quantum.pauliXString x =
      Complex.I ^ b • (Quantum.pauliXString x * Quantum.pauliZString z) := fun x z => by
    obtain ⟨b, hb⟩ := Quantum.exists_bitSign_eq_I_pow (z ⬝ᵥ x)
    exact ⟨b, by rw [Quantum.pauliZString_mul_pauliXString, ← hb]; rfl⟩
  ext P
  rw [mem_heisenbergWeylGroup_iff fun a => funext fun i => h4 (a i)]
  constructor
  · rintro ⟨ξ, x, χ, hξ, hP⟩
    obtain ⟨z, rfl⟩ := exists_signChar_eq χ
    obtain ⟨b, hb⟩ := hs x z
    obtain ⟨a, -, rfl⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hξ
    exact ⟨a + b, x, z, by rw [hP, weylOperator_eq_pauliString, hb, smul_smul, pow_add]⟩
  · rintro ⟨a, x, z, hP⟩
    obtain ⟨b, hb⟩ := hs x z
    refine ⟨Complex.I ^ (a + 3 * b), x, signChar z, ?_, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
    · rw [hP, weylOperator_eq_pauliString, hb, smul_smul, ← pow_add,
        show a + 3 * b + b = a + 4 * b by ring, pow_add, pow_mul, Complex.I_pow_four, one_pow,
        mul_one]

end Qubits

/-! ### The chain -/

section Chain

variable (d : ℕ) [NeZero d] {m : ℕ}

/-- The operator `uᵢ` raises the state of the site `i` by one and multiplies by the phase
`exp (2 π I k / d)`, where `k` is the state of the site `i + 1`. -/
theorem shiftClock_single (i : Fin m) (v : Fin (m + 1) → ZMod d) :
    shiftClock d i (EuclideanSpace.single v 1) =
      ZMod.stdAddChar (v i.succ) • EuclideanSpace.single (v + Pi.single i.castSucc 1) 1 := by
  rw [shiftClock, weylOperator_single]
  congr 1
  simp [i.castSucc_lt_succ.ne']

/-- The `d`-th power of `uᵢ` is the identity. -/
theorem shiftClock_pow (i : Fin m) : shiftClock d i ^ d = 1 := by
  rw [shiftClock, weylOperator_pow (by simp [i.castSucc_lt_succ.ne'])]
  have h1 : d • (Pi.single i.castSucc 1 : Fin (m + 1) → ZMod d) = 0 := by
    funext j
    simp
  have h2 : (ZMod.stdAddChar.compAddMonoidHom
      (Pi.evalAddMonoidHom (fun _ : Fin (m + 1) => ZMod d) i.succ)) ^ d = 1 := by
    ext v
    rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, AddChar.one_apply]
    simp
  rw [h1, h2, weylOperator_zero_one]

/-- Neighbours commute up to a phase: `uᵢ uᵢ₊₁` is `exp (2 π I / d)` times `uᵢ₊₁ uᵢ`. -/
theorem shiftClock_mul_of_succ_eq {i j : Fin m} (h : (i : ℕ) + 1 = j) :
    shiftClock d i * shiftClock d j =
      Complex.exp (2 * Real.pi * Complex.I / d) • (shiftClock d j * shiftClock d i) := by
  have h1 : i.succ = j.castSucc := Fin.ext h
  have h2 : j.succ ≠ i.castSucc := Fin.ne_of_val_ne (by simp; omega)
  rw [shiftClock, shiftClock, weylOperator_mul_comm, ← stdAddChar_one]
  congr 1
  simp [h1, h2]

/-- Operators `uᵢ` that are not neighbours commute. -/
theorem shiftClock_commute {i j : Fin m} (h : (i : ℕ) + 1 < j) :
    Commute (shiftClock d i) (shiftClock d j) := by
  have h1 : i.succ ≠ j.castSucc := Fin.ne_of_val_ne (by simp; omega)
  have h2 : j.succ ≠ i.castSucc := Fin.ne_of_val_ne (by simp; omega)
  rw [Commute, SemiconjBy, shiftClock, shiftClock, weylOperator_mul_comm]
  simp [h1, h2]

end Chain

/-! ### The Potts model -/

/-- If `u ^ d = 1`, the sum of the powers of `u` absorbs the powers of `u`. -/
theorem pow_mul_sum_pow {R : Type*} [Ring R] {d : ℕ} {u : R} (hu : u ^ d = 1) (j : ℕ) :
    u ^ j * ∑ k ∈ Finset.range d, u ^ k = ∑ k ∈ Finset.range d, u ^ k := by
  have h1 : u * ∑ k ∈ Finset.range d, u ^ k = ∑ k ∈ Finset.range d, u ^ k := by
    have h := Finset.sum_range_succ' (fun k => u ^ k) d
    rw [Finset.sum_range_succ, hu, pow_zero] at h
    rw [Finset.mul_sum, add_right_cancel h]
    exact Finset.sum_congr rfl fun k _ => (pow_succ' u k).symm
  induction j with
  | zero => rw [pow_zero, one_mul]
  | succ j ih => rw [pow_succ, mul_assoc, h1, ih]

/-- If `u` and `v` commute up to a primitive `d`-th root of unity and `u ^ d = 1`, the sums `E` and
`F` of their first `d` powers satisfy `E F E = d E`. -/
theorem sum_pow_mul_sum_pow_mul_sum_pow {R : Type*} [Ring R] [Algebra ℂ R] {d : ℕ} {u v : R}
    {ω : ℂ} (hω : IsPrimitiveRoot ω d) (hd : d ≠ 0) (hu : u ^ d = 1) (h : u * v = ω • (v * u)) :
    (∑ k ∈ Finset.range d, u ^ k) * (∑ k ∈ Finset.range d, v ^ k) * ∑ k ∈ Finset.range d, u ^ k =
      (d : ℂ) • ∑ k ∈ Finset.range d, u ^ k := by
  have h1 : ∀ k, u * v ^ k = ω ^ k • (v ^ k * u) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm,
        smul_smul, mul_assoc, pow_succ]
  have h2 : ∀ j k, u ^ j * v ^ k = (ω ^ k) ^ j • (v ^ k * u ^ j) := fun j k => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc,
        smul_smul, mul_assoc, pow_succ]
  have h3 : ∀ k, (∑ j ∈ Finset.range d, u ^ j) * v ^ k * ∑ j ∈ Finset.range d, u ^ j =
      (∑ j ∈ Finset.range d, (ω ^ k) ^ j) • (v ^ k * ∑ j ∈ Finset.range d, u ^ j) := fun k => by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h2, smul_mul_assoc, mul_assoc, pow_mul_sum_pow hu]
  rw [Finset.mul_sum (Finset.range d) _ (∑ k ∈ Finset.range d, u ^ k), Finset.sum_mul,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hd)), h3]
  · simp
  · intro k hk hk0
    rw [h3, geom_sum_eq (hω.pow_ne_one_of_pos_of_lt hk0 (Finset.mem_range.mp hk)), ← pow_mul,
      mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_div, zero_smul]

/-- The operator of the Potts model at the place `i`: the sum of the powers of `uᵢ`, divided by
the square root of `d`. -/
noncomputable def pottsOperator (d : ℕ) [NeZero d] {m : ℕ} (i : Fin m) :
    EuclideanSpace ℂ (Fin (m + 1) → ZMod d) →L[ℂ] EuclideanSpace ℂ (Fin (m + 1) → ZMod d) :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ k ∈ Finset.range d, shiftClock d i ^ k

/-- The square of the square root of `d`. -/
theorem sqrt_mul_sqrt (d : ℕ) : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = d := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt d.cast_nonneg, Complex.ofReal_natCast]

variable (d : ℕ) [NeZero d] {m : ℕ}

/-- The square root of `d` is not zero. -/
theorem sqrt_ne_zero : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := fun h => by
  have h1 := sqrt_mul_sqrt d
  rw [h, mul_zero] at h1
  exact NeZero.ne d (by exact_mod_cast h1.symm)

/-- The first relation of Temperley and Lieb in the Potts model with `d` states: the square of an
operator is `√d` times the operator. -/
theorem pottsOperator_mul_self (i : Fin m) :
    pottsOperator d i * pottsOperator d i = ((Real.sqrt d : ℝ) : ℂ) • pottsOperator d i := by
  have h1 : (∑ k ∈ Finset.range d, shiftClock d i ^ k) * ∑ k ∈ Finset.range d, shiftClock d i ^ k =
      (d : ℂ) • ∑ k ∈ Finset.range d, shiftClock d i ^ k := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => pow_mul_sum_pow (shiftClock_pow d i) k,
      Finset.sum_const, Finset.card_range]
    exact (Nat.cast_smul_eq_nsmul ℂ d _).symm
  have h2 := sqrt_ne_zero d
  rw [pottsOperator, smul_mul_smul_comm, h1, smul_smul, smul_smul, ← sqrt_mul_sqrt]
  congr 1
  field_simp

/-- The second relation of Temperley and Lieb in the Potts model: neighbouring operators satisfy
`eᵢ eⱼ eᵢ = eᵢ`. -/
theorem pottsOperator_mul_mul {i j : Fin m} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    pottsOperator d i * pottsOperator d j * pottsOperator d i = pottsOperator d i := by
  have hω := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  have h1 : ∃ ω : ℂ, IsPrimitiveRoot ω d ∧
      shiftClock d i * shiftClock d j = ω • (shiftClock d j * shiftClock d i) := by
    rcases h with h | h
    · exact ⟨_, hω, shiftClock_mul_of_succ_eq d h⟩
    · exact ⟨_, hω.inv, by
        rw [shiftClock_mul_of_succ_eq d h, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _),
          one_smul]⟩
  obtain ⟨ω, hω, h1⟩ := h1
  have h2 := sqrt_ne_zero d
  rw [pottsOperator, pottsOperator, smul_mul_smul_comm, smul_mul_smul_comm,
    sum_pow_mul_sum_pow_mul_sum_pow hω (NeZero.ne d) (shiftClock_pow d i) h1, smul_smul,
    ← sqrt_mul_sqrt]
  congr 1
  field_simp

/-- The third relation of Temperley and Lieb in the Potts model: operators that are not neighbours
commute. -/
theorem pottsOperator_commute {i j : Fin m} (h : (i : ℕ) + 1 < j) :
    Commute (pottsOperator d i) (pottsOperator d j) := by
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  exact Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
    (shiftClock_commute d h).pow_pow k l

end WeylOperatorTest

end Published.Quantum
