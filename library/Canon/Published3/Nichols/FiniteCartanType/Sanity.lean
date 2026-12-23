/-
Tests of the braidings of finite Cartan type.
-/
import Canon.Published3.Hopf.CartanTypeDatum
import Canon.Published3.Nichols.FiniteCartanType
import Canon.Published3.Nichols.RootOfUnityType
import Canon.Published3.Nichols.TwistEquivalence
import Canon.Lemmas.Cluster.FiniteClusterType.RankTwo
import Canon.Lemmas.Links3.Nichols.FiniteCartanMatrix
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Tests of braidings of finite Cartan type

The braiding determines its Cartan matrix, and twist-equivalent braidings have the same one.  The
braidings of the data of finite Cartan type and those at a root of unity are examples.  In rank two
the condition is `q₀₁ q₁₀ = q₀₀ ^ (-a) = q₁₁ ^ (-b)` with `a b ≤ 3`.  The braiding of type `A₂` at
`-1` shows what the bound by the order does: without it the Cartan matrix of `G₂` would be allowed
as well.
-/

namespace Published3.Nichols.FiniteCartanTypeSanity

open Matrix

variable {I k : Type*} [Finite I] [DecidableEq I] [Field k] {q q' : I → I → kˣ}
  {a a' : Matrix I I ℤ}

/-- The braiding determines the Cartan matrix. -/
theorem cartan_unique (h : IsFiniteCartanType q a) (h' : IsFiniteCartanType q a') : a = a' := by
  ext i j
  by_cases hij : i = j
  · rw [hij, h.isFiniteType.1.diag, h'.isFiniteType.1.diag]
  have he : q i i ^ a i j = q i i ^ a' i j := (h.cartan i j).symm.trans (h'.cartan i j)
  have h1 := h.isFiniteType.1.nonpos i j hij
  have h1' := h'.isFiniteType.1.nonpos i j hij
  by_cases hf : IsOfFinOrder (q i i)
  · have h2 := h.neg_lt_orderOf i j hij hf
    have h2' := h'.neg_lt_orderOf i j hij hf
    have h4 := Int.eq_zero_of_abs_lt_dvd (orderOf_dvd_sub_iff_zpow_eq_zpow.2 he)
      (by rw [abs_lt]; constructor <;> omega)
    omega
  · exact injective_zpow_iff_not_isOfFinOrder.2 hf he

/-- Twist-equivalent braidings are of the same Cartan type. -/
theorem isFiniteCartanType_congr (h : IsTwistEquivalent q q') :
    IsFiniteCartanType q a ↔ IsFiniteCartanType q' a := by
  refine ⟨fun h' => ⟨h'.1, fun i => ?_, fun i j => ?_, fun i j => ?_⟩,
    fun h' => ⟨h'.1, fun i => ?_, fun i j => ?_, fun i j => ?_⟩⟩
  · exact h.1 i ▸ h'.2 i
  · exact h.1 i ▸ h.2 i j ▸ h'.3 i j
  · exact h.1 i ▸ h'.4 i j
  · exact (h.1 i).symm ▸ h'.2 i
  · exact (h.1 i).symm ▸ (h.2 i j).symm ▸ h'.3 i j
  · exact (h.1 i).symm ▸ h'.4 i j

/-- The condition is that of the library, for a Cartan matrix of finite type. -/
theorem iff_isCartanTypeWith : IsFiniteCartanType q a ↔
    a.IsFiniteTypeCartan ∧ (of fun i j => (q i j : k)).IsCartanTypeWith a := by
  refine ⟨fun h => ⟨h.1, fun i hi => h.2 i (Units.ext hi), h.1.1.diag, h.1.1.nonpos,
    fun i j hij => ?_, fun i j => ?_⟩, fun h => ⟨h.1, fun i hi => h.2.diag_ne_one i ?_,
    fun i j => Units.ext ?_, fun i j hij hf => ?_⟩⟩
  · rw [of_apply, orderOf_units, orderOf_eq_zero_iff, ← imp_iff_not_or]
    exact h.4 i j hij
  · simpa using congrArg Units.val (h.3 i j)
  · rw [of_apply, hi, Units.val_one]
  · simpa using h.2.mul_eq_zpow i j
  · have h1 := h.2.neg_lt_orderOf i j hij
    rw [of_apply, orderOf_units, orderOf_eq_zero_iff, ← imp_iff_not_or] at h1
    exact h1 hf

section Datum

open _root_.QuantumGroup

variable {Γ J : Type*} [CommGroup Γ] [Fintype J] [DecidableEq J] {C : CartanDatum J}

/-- The braiding of a datum of finite Cartan type is of finite Cartan type if the orders of its
diagonal entries are large. -/
theorem isFiniteCartanType_braiding (D : CartanTypeDatum k Γ C)
    (h : ∀ i j, i ≠ j → IsOfFinOrder (D.braiding i i) → -C.cartan i j < orderOf (D.braiding i i)) :
    IsFiniteCartanType D.braiding C.cartan :=
  ⟨Links.isFiniteTypeCartan_of_isFiniteType D.isFiniteType, D.ne_one, D.cartan, h⟩

/-- The braidings of finite Cartan type at a root of unity are of finite Cartan type. -/
theorem isFiniteCartanType_of_isCartanTypeAt {ζ : kˣ} {q : J → J → kˣ} (h : IsCartanTypeAt C ζ q) :
    IsFiniteCartanType q C.cartan := by
  have hord : ∀ i, orderOf (q i i) = orderOf ζ := fun i => by
    rw [h.diag]
    exact ((Nat.coprime_two_right.2 h.odd_orderOf).mul_right (h.coprime i)).orderOf_pow
  refine ⟨Links.isFiniteTypeCartan_of_isFiniteType h.isFiniteType, fun i hi => ?_, h.mul_swap,
    fun i j hij _ => ?_⟩
  · exact absurd (hord i) (by rw [hi, orderOf_one]; exact h.one_lt_orderOf.ne)
  · rw [hord]
    have h1 := h.isFiniteType.cartan_mul_cartan_lt_four hij
    have h2 := h.one_lt_orderOf
    have h3 := C.cartan_nonpos i j hij
    have h4 := C.cartan_nonpos j i hij.symm
    have h5 := C.symm i j
    obtain ⟨m, hm⟩ := h.odd_orderOf
    by_cases h6 : C.cartan i j = 0
    · omega
    have h7 : C.cartan j i ≤ -1 := by
      have h8 := mt (C.cartan_eq_zero_iff i j).2 h6
      omega
    by_contra h8
    have h9 : C.cartan i j = -3 := le_antisymm (by omega) (by nlinarith)
    rw [h9] at h1 h5
    have h10 : C.cartan j i = -1 := by omega
    have h11 : orderOf ζ = 3 := by omega
    have h12 : C.d j = 3 * C.d i := by
      rw [h10] at h5
      omega
    have h13 := h.coprime j
    rw [h11, h12] at h13
    exact absurd (Nat.Coprime.eq_one_of_dvd h13 (dvd_mul_right 3 _)) (by decide)

end Datum

/-- The Cartan matrices of finite type and of rank two. -/
theorem isFiniteTypeCartan_two (a b : ℕ) :
    (!![2, -a; -b, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsFiniteTypeCartan ↔
      (a = 0 ↔ b = 0) ∧ a * b ≤ 3 := by
  have hdet : ((!![2, -a; -b, 2] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (fun i : (Finset.univ : Finset (Fin 2)) => (i : Fin 2))
        fun i : (Finset.univ : Finset (Fin 2)) => (i : Fin 2)).det = 4 - (a : ℤ) * b := by
    refine (det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) _).trans ?_
    simp [det_fin_two]
  constructor
  · intro h
    have h1 := h.1.eq_zero_iff 0 1
    have h2 := h.2 Finset.univ
    rw [hdet] at h2
    simp at h1
    exact ⟨h1, by zify; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩, fun s => ?_⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp [h1]
    · have hs : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide +revert
      rcases hs with rfl | rfl | rfl | rfl
      · simp
      · simp [det_unique]
      · simp [det_unique]
      · rw [hdet]
        zify at h2
        omega

/-- **Rank two.**  A braiding `q` with `q₀₀` and `q₁₁` of infinite order is of finite Cartan type
exactly if `q₀₁ q₁₀ = q₀₀ ^ (-a) = q₁₁ ^ (-b)` for two numbers `a` and `b` with `a b ≤ 3`. -/
theorem rank_two {q : Fin 2 → Fin 2 → kˣ} (h0 : ¬ IsOfFinOrder (q 0 0))
    (h1 : ¬ IsOfFinOrder (q 1 1)) (a b : ℕ) :
    IsFiniteCartanType q !![2, -a; -b, 2] ↔ a * b ≤ 3 ∧
      q 0 1 * q 1 0 = q 0 0 ^ (-a : ℤ) ∧ q 0 1 * q 1 0 = q 1 1 ^ (-b : ℤ) := by
  refine ⟨fun h => ⟨((isFiniteTypeCartan_two a b).1 h.1).2, h.3 0 1,
    (mul_comm _ _).trans (h.3 1 0)⟩, fun ⟨h, h2, h3⟩ => ⟨(isFiniteTypeCartan_two a b).2 ⟨?_, h⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨(zpow_two _).symm, h2⟩, Fin.forall_fin_two.2 ⟨(mul_comm _ _).trans h3, (zpow_two _).symm⟩⟩,
    fun i j hij hf => ?_⟩⟩
  · have ha := injective_zpow_iff_not_isOfFinOrder.2 h0 (a₁ := -a) (a₂ := 0)
    have hb := injective_zpow_iff_not_isOfFinOrder.2 h1 (a₁ := -b) (a₂ := 0)
    simp only [zpow_zero, neg_eq_zero, Nat.cast_eq_zero] at ha hb
    exact ⟨fun h => hb (by rw [← h3, h2, h]; simp), fun h => ha (by rw [← h2, h3, h]; simp)⟩
  · exact fun h => h0 (h ▸ IsOfFinOrder.one)
  · exact fun h => h1 (h ▸ IsOfFinOrder.one)
  · fin_cases i
    exacts [absurd hf h0, absurd hf h1]

/-- The braiding with `q₀₀ = 2`, `q₁₁ = 4` and `q₀₁ q₁₀ = 1 / 4` is of type `B₂`. -/
theorem isFiniteCartanType_typeB2 : IsFiniteCartanType
    ![![Units.mk0 (2 : ℚ) two_ne_zero, Units.mk0 4⁻¹ (inv_ne_zero four_ne_zero)],
      ![1, Units.mk0 4 four_ne_zero]] !![2, -2; -1, 2] := by
  have h : ∀ x : ℚˣ, 1 < (x : ℚ) → ¬ IsOfFinOrder x := fun x hx hf => by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    exact (one_lt_pow₀ hx hn.ne').ne' (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])
  refine (rank_two (h _ one_lt_two) (h _ (by norm_num)) 2 1).2 ⟨by decide, ?_, ?_⟩ <;>
    exact Units.ext (by norm_num [_root_.zpow_neg])

/-- The braiding with `q₀₀ = q₁₁ = q₀₁ q₁₀ = -1` is of type `A₂`. -/
theorem isFiniteCartanType_typeA2 :
    IsFiniteCartanType ![![(-1 : ℚˣ), -1], ![1, -1]] (CartanMatrix.A 2) := by
  refine ⟨Cluster.isFiniteTypeCartan_A_two, ?_, ?_, ?_⟩
  · decide +kernel
  · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨by decide +kernel, by decide +kernel⟩,
      Fin.forall_fin_two.2 ⟨by decide +kernel, by decide +kernel⟩⟩
  · intro i j hij _
    have h : orderOf (-1 : ℚˣ) = 2 := orderOf_eq_prime (by simp) (by decide +kernel)
    fin_cases i <;> fin_cases j <;> simp [h, CartanMatrix.A] at hij ⊢

/-- It is not of type `G₂`, although `(-1) ^ (-3) = -1`: the order of `-1` is `2`. -/
theorem not_isFiniteCartanType_typeG2 :
    ¬ IsFiniteCartanType ![![(-1 : ℚˣ), -1], ![1, -1]] CartanMatrix.G₂ := fun h =>
  absurd (cartan_unique h isFiniteCartanType_typeA2) (by decide)

/-- The flip of a line is not of finite Cartan type. -/
theorem not_isFiniteCartanType_one :
    ¬ IsFiniteCartanType (fun _ _ : Fin 1 => (1 : ℚˣ)) !![2] :=
  fun h => h.ne_one 0 rfl

/-- No braiding is of finite Cartan type with the affine Cartan matrix of type `A₁⁽¹⁾`. -/
theorem not_isFiniteCartanType_affine (q : Fin 2 → Fin 2 → ℚˣ) :
    ¬ IsFiniteCartanType q !![2, -2; -2, 2] := fun h => by
  have h1 := ((isFiniteTypeCartan_two 2 2).1 h.1).2
  omega

/-- The braiding with all entries `2` is not of type `A₂`. -/
theorem not_isFiniteCartanType_two :
    ¬ IsFiniteCartanType (fun _ _ => Units.mk0 (2 : ℚ) two_ne_zero) (CartanMatrix.A 2) := by
  intro h
  have h1 := congrArg Units.val (h.cartan 0 1)
  rw [show CartanMatrix.A 2 0 1 = -1 by decide] at h1
  norm_num at h1

end Published3.Nichols.FiniteCartanTypeSanity
