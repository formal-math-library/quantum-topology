import Canon.RootSystem.TypeG2
import Canon.RootSystem.Basic
import Canon.RootSystem.Datum
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for Cartan data of type `G₂`

The datum on Mathlib's Cartan matrix of `G₂` and the one with the two indices exchanged are of
type `G₂`; the types `A_n`, `B₂` and the affine type `A₁⁽¹⁾` are not; a datum of type `G₂` has two
indices, joined by a triple bond, and its symmetrizers are in the ratio `1 : 3`.  A datum of type
`G₂` is of finite type and indecomposable, and among the data of finite type that are
indecomposable, the Cartan data of the simple Lie algebras, it is the only one with a triple bond.
A datum of type `G₂` has a factor of type `G₂` (`CartanDatum.HasFactorG2`), and the data of type
`G₂` are those with a factor of type `G₂` that have two indices, or that are indecomposable.
Among the Cartan data of simple Lie algebras (`CartanDatum.IsSimple`) exactly one is of type `G₂`,
up to the numbering of the indices: the datum `typeG2`.
The Cartan datum of a base of an irreducible root system is of type `G₂` exactly when the root
system is, in Mathlib's sense (`RootPairing.IsG2`).
-/

namespace QuantumGroup

namespace CartanDatum

open Matrix

/-- A Cartan datum is of type `G₂` exactly when it has two indices `i ≠ j` with `a i j = -3` and
`a j i = -1`: a triple bond whose arrow points to the short root `i`. -/
theorem isTypeG2_iff {I : Type*} (C : CartanDatum I) :
    C.IsTypeG2 ↔ ∃ i j : I, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧ C.cartan i j = -3 ∧
      C.cartan j i = -1 := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.symm 0, e.symm 1, fun h => by simpa using e.symm.injective h, fun k => ?_, ?_, ?_⟩
    · have hk : e k = 0 ∨ e k = 1 := by
        generalize e k = x
        fin_cases x <;> simp
      rcases hk with hk | hk
      · exact Or.inl (by rw [← hk, Equiv.symm_apply_apply])
      · exact Or.inr (by rw [← hk, Equiv.symm_apply_apply])
    · have h := congrFun (congrFun he 0) 1
      simpa [CartanMatrix.G₂] using h
    · have h := congrFun (congrFun he 1) 0
      simpa [CartanMatrix.G₂] using h
  · rintro ⟨i, j, hij, hcov, h1, h2⟩
    classical
    let e : I ≃ Fin 2 :=
      { toFun := fun k => if k = i then 0 else 1
        invFun := fun x => if x = 0 then i else j
        left_inv := fun k => by
          rcases hcov k with rfl | rfl
          · simp
          · simp [hij.symm]
        right_inv := fun x => by
          fin_cases x
          · simp
          · simp [hij.symm] }
    have hi : e.symm 0 = i := by simp [e]
    have hj : e.symm 1 = j := by simp [e]
    refine ⟨e, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y
    · simpa [CartanMatrix.G₂, hi] using C.cartan_diag i
    · simpa [CartanMatrix.G₂, hi, hj] using h1
    · simpa [CartanMatrix.G₂, hi, hj] using h2
    · simpa [CartanMatrix.G₂, hj] using C.cartan_diag j

/-- The datum on Mathlib's Cartan matrix of `G₂` is of type `G₂`. -/
theorem isTypeG2_typeG2 : typeG2.IsTypeG2 :=
  (isTypeG2_iff _).mpr ⟨0, 1, by decide, fun k => by fin_cases k <;> simp, by decide, by decide⟩

/-- A datum of rank two whose Cartan matrix has the rows `(2, -1)` and `(-3, 2)`, the matrix of
`G₂` with the two indices exchanged, is of type `G₂`. -/
theorem isTypeG2_of_cartan_eq_transpose (C : CartanDatum (Fin 2))
    (h : C.cartan = !![2, -1; -3, 2]) : C.IsTypeG2 :=
  (isTypeG2_iff _).mpr ⟨1, 0, by decide, fun k => by fin_cases k <;> simp, by simp [h],
    by simp [h]⟩

/-- A datum of type `G₂` has exactly two indices. -/
theorem IsTypeG2.card_eq_two {I : Type*} [Fintype I] {C : CartanDatum I} (h : C.IsTypeG2) :
    Fintype.card I = 2 := by
  obtain ⟨e, -⟩ := h
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- In a datum of type `G₂` the symmetrizers are in the ratio `1 : 3`: the root `j` at the tail
of the triple bond is long, with `d j = 3 * d i`. -/
theorem IsTypeG2.exists_d_eq {I : Type*} {C : CartanDatum I} (h : C.IsTypeG2) :
    ∃ i j : I, i ≠ j ∧ C.cartan i j = -3 ∧ C.d j = 3 * C.d i := by
  obtain ⟨i, j, hij, -, h1, h2⟩ := (isTypeG2_iff C).mp h
  refine ⟨i, j, hij, h1, ?_⟩
  have hs := C.symm i j
  rw [h1, h2] at hs
  omega

/-- The type `B₂`, with a double bond, is not the type `G₂`. -/
theorem not_isTypeG2_typeB2 : ¬ typeB2.IsTypeG2 := by
  intro h
  obtain ⟨i, j, -, -, h1, -⟩ := (isTypeG2_iff _).mp h
  revert h1
  fin_cases i <;> fin_cases j <;> decide

/-- No datum of type `A_n` is of type `G₂`: its Cartan integers are at least `-1`. -/
theorem not_isTypeG2_typeA (n : ℕ) : ¬ (typeA n).IsTypeG2 := by
  intro h
  obtain ⟨i, j, -, -, h1, -⟩ := (isTypeG2_iff _).mp h
  have h2 : (typeA n).cartan i j = CartanMatrix.A n i j := rfl
  rw [h2, CartanMatrix.A, Matrix.of_apply] at h1
  split_ifs at h1
  omega

/-- The affine type `A₁⁽¹⁾` is not the type `G₂`. -/
theorem not_isTypeG2_affineA1 : ¬ affineA1.IsTypeG2 := by
  intro h
  obtain ⟨i, j, -, -, h1, -⟩ := (isTypeG2_iff _).mp h
  revert h1
  fin_cases i <;> fin_cases j <;> decide

section Simple

variable {I : Type*} [Fintype I]

/-- The square length of an element of the root lattice as a double sum over the indices. -/
private theorem rootNorm_eq_sum_sum (C : CartanDatum I) (β : I → ℤ) :
    C.rootNorm β = ∑ p, ∑ q, β p * ((C.d p : ℤ) * (C.cartan p q * β q)) := by
  simp only [rootNorm, form, toWeight, simpleRoot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

variable [DecidableEq I]

/-- The square length of a combination `x α_i + y α_j + z α_c` of three simple roots. -/
private theorem rootNorm_three (C : CartanDatum I) (i j c : I) (x y z : ℤ) :
    C.rootNorm (x • Pi.single i 1 + y • Pi.single j 1 + z • Pi.single c 1) =
      x * x * (C.d i * C.cartan i i) + x * y * (C.d i * C.cartan i j) +
        x * z * (C.d i * C.cartan i c) + y * x * (C.d j * C.cartan j i) +
        y * y * (C.d j * C.cartan j j) + y * z * (C.d j * C.cartan j c) +
        z * x * (C.d c * C.cartan c i) + z * y * (C.d c * C.cartan c j) +
        z * z * (C.d c * C.cartan c c) := by
  rw [rootNorm_eq_sum_sum]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    add_mul, mul_add, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- A datum of type `G₂` is of finite type: its invariant form
`2 d (x² - 3 x y + 3 y²)` is positive definite. -/
theorem IsTypeG2.isFiniteType {C : CartanDatum I} (hC : C.IsTypeG2) : C.IsFiniteType := by
  obtain ⟨i, j, hij, hcov, h1, h2⟩ := (isTypeG2_iff C).mp hC
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hs := C.symm i j
  rw [h1, h2] at hs
  intro β hβ
  have hβ' : β = β i • Pi.single i 1 + β j • Pi.single j 1 + (0 : ℤ) • Pi.single i 1 := by
    funext k
    rcases hcov k with rfl | rfl
    · simp [hij]
    · simp [hij.symm]
  have hne : β i ≠ 0 ∨ β j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hβ
    rw [hβ', hcon.1, hcon.2]
    simp
  rw [hβ', rootNorm_three, C.cartan_diag, C.cartan_diag, h1, h2]
  have hq : 0 < (2 * β i - 3 * β j) ^ 2 + 3 * β j ^ 2 := by
    rcases hne with hne | hne
    · by_cases hj : β j = 0
      · rw [hj]
        have : 0 < β i ^ 2 := by positivity
        nlinarith
      · have : 0 < β j ^ 2 := by positivity
        nlinarith [sq_nonneg (2 * β i - 3 * β j)]
    · have : 0 < β j ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * β i - 3 * β j)]
  nlinarith

/-- A datum of type `G₂` is indecomposable: its two indices are joined. -/
theorem IsTypeG2.isIndecomposable {C : CartanDatum I} (hC : C.IsTypeG2) :
    C.IsIndecomposable := by
  obtain ⟨i, j, hij, hcov, h1, h2⟩ := (isTypeG2_iff C).mp hC
  refine ⟨⟨i⟩, fun S hS hzero => ?_⟩
  have hi : i ∈ S := by
    by_contra hi
    obtain ⟨k, hk⟩ := hS
    rcases hcov k with rfl | rfl
    · exact hi hk
    · have := hzero k hk i hi
      omega
  have hj : j ∈ S := by
    by_contra hj
    have := hzero i hi j hj
    omega
  ext k
  rcases hcov k with rfl | rfl <;> simp [hi, hj]

/-- Among the Cartan data of simple Lie algebras the type `G₂` is the one with a triple bond: a
datum of finite type that is indecomposable and has a Cartan integer `-3` is of type `G₂`.  A
third index joined to the triple bond would give the root lattice an element of square length at
most zero, `2 α_i + α_j + α_c` or `3 α_i + 2 α_j + α_c`. -/
theorem isTypeG2_of_cartan_eq_neg_three (C : CartanDatum I) (hF : C.IsFiniteType)
    (hI : C.IsIndecomposable) {i j : I} (h : C.cartan i j = -3) : C.IsTypeG2 := by
  have hij : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at h
    omega
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have hs := C.symm i j
  rw [h] at hs
  have hji0 := C.cartan_nonpos j i hij.symm
  have h1 : 0 < C.rootNorm ((1 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 +
      (0 : ℤ) • Pi.single i 1) := by
    apply hF
    intro h0
    have := congrFun h0 i
    simp [hij] at this
  rw [rootNorm_three, C.cartan_diag, C.cartan_diag, h] at h1
  have hji : C.cartan j i = -1 := by
    by_contra hne
    have h2 : C.cartan j i ≤ -2 ∨ C.cartan j i = 0 := by omega
    rcases h2 with h2 | h2
    · nlinarith
    · rw [h2] at hs
      omega
  rw [hji] at hs h1
  have hdj3 : (C.d j : ℤ) = 3 * C.d i := by omega
  refine (isTypeG2_iff C).mpr ⟨i, j, hij, ?_, h, hji⟩
  by_contra hcov
  push Not at hcov
  obtain ⟨k, hki, hkj⟩ := hcov
  have hS : ¬ ∀ a ∈ ({i, j} : Finset I), ∀ b ∉ ({i, j} : Finset I), C.cartan a b = 0 := by
    intro hall
    have := hI.2 {i, j} ⟨i, by simp⟩ hall
    have hk : k ∈ ({i, j} : Finset I) := by rw [this]; exact Finset.mem_univ k
    simp [hki, hkj] at hk
  push Not at hS
  obtain ⟨a, ha, b, hb, hab⟩ := hS
  have hbi : b ≠ i := fun e => hb (by simp [e])
  have hbj : b ≠ j := fun e => hb (by simp [e])
  have hdb : (0 : ℤ) < C.d b := by exact_mod_cast C.d_pos b
  have hib := C.cartan_nonpos i b hbi.symm
  have hjb := C.cartan_nonpos j b hbj.symm
  have hbi' := C.cartan_nonpos b i hbi
  have hbj' := C.cartan_nonpos b j hbj
  have hsib := C.symm i b
  have hsjb := C.symm j b
  rcases Finset.mem_insert.mp ha with rfl | ha
  · have h3 : 0 < C.rootNorm ((2 : ℤ) • Pi.single a 1 + (1 : ℤ) • Pi.single j 1 +
        (1 : ℤ) • Pi.single b 1) := by
      apply hF
      intro h0
      have := congrFun h0 a
      simp [hij, hbi.symm] at this
    rw [rootNorm_three, C.cartan_diag, C.cartan_diag, C.cartan_diag, h, hji] at h3
    have h4 : C.cartan a b ≤ -1 := by omega
    have h5 : C.cartan b a ≤ -1 := by
      have : C.cartan b a ≠ 0 := by
        intro e
        rw [e, mul_zero] at hsib
        have := mul_eq_zero.mp hsib
        omega
      omega
    nlinarith
  · rw [Finset.mem_singleton] at ha
    subst ha
    have h3 : 0 < C.rootNorm ((3 : ℤ) • Pi.single i 1 + (2 : ℤ) • Pi.single a 1 +
        (1 : ℤ) • Pi.single b 1) := by
      apply hF
      intro h0
      have := congrFun h0 i
      simp [hij, hbi.symm] at this
    rw [rootNorm_three, C.cartan_diag, C.cartan_diag, C.cartan_diag, h, hji] at h3
    have h4 : C.cartan a b ≤ -1 := by omega
    have h5 : C.cartan b a ≤ -1 := by
      have : C.cartan b a ≠ 0 := by
        intro e
        rw [e, mul_zero] at hsjb
        have := mul_eq_zero.mp hsjb
        omega
      omega
    nlinarith

end Simple

section Factor

/-- A Cartan datum of type `G₂` has a factor of type `G₂`: its two indices form the whole Dynkin
diagram. -/
theorem IsTypeG2.hasFactorG2 {I : Type*} {C : CartanDatum I} (h : C.IsTypeG2) :
    C.HasFactorG2 := by
  obtain ⟨i, j, -, hcov, h1, h2⟩ := (isTypeG2_iff C).1 h
  refine ⟨i, j, h1, h2, fun k hki hkj => ?_⟩
  rcases hcov k with hk | hk
  · exact absurd hk hki
  · exact absurd hk hkj

/-- The Cartan data of type `G₂` are the data with two indices that have a factor of type
`G₂`. -/
theorem isTypeG2_iff_hasFactorG2_and_card {I : Type*} [Fintype I] (C : CartanDatum I) :
    C.IsTypeG2 ↔ C.HasFactorG2 ∧ Fintype.card I = 2 := by
  constructor
  · intro h
    exact ⟨h.hasFactorG2, h.card_eq_two⟩
  · rintro ⟨⟨i, j, h1, h2, -⟩, hcard⟩
    have hij : i ≠ j := by
      rintro rfl
      rw [C.cartan_diag] at h1
      omega
    refine (isTypeG2_iff C).2 ⟨i, j, hij, fun k => ?_, h1, h2⟩
    classical
    by_contra hk
    push Not at hk
    have h3 : ({i, j, k} : Finset I).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hk.2.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hij, hk.1.symm⟩
    have := Finset.card_le_univ ({i, j, k} : Finset I)
    omega

/-- For an indecomposable Cartan datum, such as that of a simple Lie algebra, having a factor of
type `G₂` is being of type `G₂`. -/
theorem isTypeG2_iff_hasFactorG2 {I : Type*} [Fintype I] (C : CartanDatum I)
    (hI : C.IsIndecomposable) : C.IsTypeG2 ↔ C.HasFactorG2 := by
  refine ⟨IsTypeG2.hasFactorG2, ?_⟩
  rintro ⟨i, j, h1, h2, h3⟩
  have hij : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at h1
    omega
  classical
  have hS : ({i, j} : Finset I) = Finset.univ := by
    refine hI.2 {i, j} ⟨i, by simp⟩ fun a ha b hb => ?_
    have hbi : b ≠ i := fun e => hb (by simp [e])
    have hbj : b ≠ j := fun e => hb (by simp [e])
    have hlink := h3 b hbi hbj
    unfold IsLinked at hlink
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have := C.cartan_nonpos a b hbi.symm
      omega
    · rw [Finset.mem_singleton] at ha
      subst ha
      have := C.cartan_nonpos a b hbj.symm
      omega
  refine (isTypeG2_iff C).2 ⟨i, j, hij, fun k => ?_, h1, h2⟩
  have hk : k ∈ ({i, j} : Finset I) := by rw [hS]; exact Finset.mem_univ k
  simpa using hk

end Factor

section SimpleDatum

variable {I : Type*} [Fintype I]

/-- The datum `typeG2` is the Cartan datum of a simple Lie algebra (`CartanDatum.IsSimple`) and
is of type `G₂`. -/
theorem isSimple_and_isTypeG2_typeG2 : typeG2.IsSimple ∧ typeG2.IsTypeG2 :=
  ⟨⟨isTypeG2_typeG2.isFiniteType, isTypeG2_typeG2.isIndecomposable, 0, rfl⟩, isTypeG2_typeG2⟩

/-- Among the Cartan data of simple Lie algebras, those of type `G₂` are the ones with a Cartan
integer `-3`. -/
theorem IsSimple.isTypeG2_iff {C : CartanDatum I} (hC : C.IsSimple) :
    C.IsTypeG2 ↔ ∃ i j, C.cartan i j = -3 := by
  constructor
  · intro h
    obtain ⟨i, j, -, -, h1, -⟩ := (CartanDatum.isTypeG2_iff C).mp h
    exact ⟨i, j, h1⟩
  · rintro ⟨i, j, h⟩
    classical
    exact isTypeG2_of_cartan_eq_neg_three C hC.1 hC.2.1 h

/-- The Cartan datum of a simple Lie algebra that is of type `G₂` is the datum `typeG2` up to the
numbering of its two indices: it has the same Cartan matrix and the same symmetrizers `(1, 3)`.
So being simple and of type `G₂` singles out one Cartan datum. -/
theorem IsSimple.exists_equiv_typeG2 {C : CartanDatum I} (hC : C.IsSimple) (hG : C.IsTypeG2) :
    ∃ e : I ≃ Fin 2, (∀ i j, C.cartan i j = typeG2.cartan (e i) (e j)) ∧
      ∀ i, C.d i = typeG2.d (e i) := by
  obtain ⟨e, he⟩ := hG
  have hc : ∀ i j, C.cartan i j = CartanMatrix.G₂ (e i) (e j) := by
    intro i j
    rw [← he]
    simp
  refine ⟨e, hc, ?_⟩
  have h01 := hc (e.symm 0) (e.symm 1)
  have h10 := hc (e.symm 1) (e.symm 0)
  simp only [Equiv.apply_symm_apply] at h01 h10
  have hs := C.symm (e.symm 0) (e.symm 1)
  rw [h01, h10] at hs
  have hs' : (C.d (e.symm 1) : ℤ) = 3 * C.d (e.symm 0) := by
    simp [CartanMatrix.G₂] at hs
    omega
  obtain ⟨k, hk⟩ := hC.2.2
  have hk' : e k = 0 ∨ e k = 1 := by
    generalize e k = x
    fin_cases x <;> simp
  have h0 : C.d (e.symm 0) = 1 := by
    rcases hk' with hk' | hk'
    · rw [← hk', Equiv.symm_apply_apply]
      exact hk
    · rw [← hk', Equiv.symm_apply_apply, hk] at hs'
      omega
  have h1 : C.d (e.symm 1) = 3 := by
    rw [h0] at hs'
    exact_mod_cast hs'
  intro i
  have hi : e i = 0 ∨ e i = 1 := by
    generalize e i = x
    fin_cases x <;> simp
  have hd : typeG2.d = ![1, 3] := rfl
  have hi' : i = e.symm (e i) := (Equiv.symm_apply_apply e i).symm
  rcases hi with hi | hi
  · rw [hi] at hi' ⊢
    rw [hi', h0, hd]
    rfl
  · rw [hi] at hi' ⊢
    rw [hi', h1, hd]
    rfl

end SimpleDatum

section RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- Two elements of a base of the root system `𝔤₂` have the pairing `-3`: otherwise all roots would
have the same length. -/
theorem exists_cartanMatrix_eq_neg_three [P.IsG2] (b : P.Base) :
    ∃ i j : b.support, b.cartanMatrix i j = -3 := by
  have := Fintype.ofFinite ι
  by_contra! hne
  let B := P.posRootForm ℤ
  have hswap (i j : ι) : P.pairingIn ℤ j i * B.rootLength i = P.pairingIn ℤ i j * B.rootLength j :=
    B.pairingIn_mul_eq_pairingIn_mul_swap i j
  have hval (i j : b.support) (hij : i ≠ j) (h0 : b.cartanMatrix i j ≠ 0) :
      P.pairingIn ℤ i j = -1 := by
    have h1 := RootPairing.IsG2.pairingIn_mem_zero_one_three P i j
      (fun h => hij (Subtype.ext (P.root.injective h))) (b.root_ne_neg_of_ne i.2 j.2 (by simpa using fun h => hij (Subtype.ext h)))
    have h2 := b.cartanMatrix_le_zero_of_ne i j hij
    have h3 := hne i j
    change P.pairingIn ℤ i j ≠ 0 at h0
    change P.pairingIn ℤ i j ≤ 0 at h2
    change P.pairingIn ℤ i j ≠ -3 at h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    omega
  have hlen (k l : b.support) : B.rootLength l = B.rootLength k := by
    refine b.induction_on_cartanMatrix (fun l => B.rootLength l = B.rootLength k) rfl
      fun i j hi hij => ?_
    rcases eq_or_ne i j with rfl | h
    · exact hi
    · have h1 := hswap i j
      rw [hval j i h.symm hij, hval i j h ((b.cartanMatrix_apply_eq_zero_iff_symm).not.1 hij)] at h1
      rw [← hi]
      linarith
  have hrefl (i j : ι) : B.rootLength (P.reflectionPerm j i) = B.rootLength i := by
    refine (FaithfulSMul.algebraMap_injective ℤ R) ?_
    rw [B.algebraMap_rootLength, B.algebraMap_rootLength, P.root_reflectionPerm]
    exact B.isOrthogonal_reflection j _ _
  obtain ⟨i, j, hij⟩ := RootPairing.IsG2.exists_pairingIn_neg_three (P := P)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := b.support_nonempty
  have hall (i : ι) : B.rootLength i = B.rootLength k :=
    b.induction_reflect i (fun i h => (hrefl i i).trans h) (fun i hi => hlen ⟨k, hk⟩ ⟨i, hi⟩)
      fun i j h _ => (hrefl i j).trans h
  have h1 := hswap i j
  rw [hall i, hall j, hij] at h1
  have h2 := mul_right_cancel₀ (B.rootLength_pos k).ne' h1
  have h3 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  rw [hij, h2] at h3
  simp at h3

/-- **Mathlib's root system of type `G₂`.**  Let `C` be the Cartan datum of a base of a reduced
irreducible crystallographic root system.  It is of type `G₂` exactly when the root system is
(`RootPairing.IsG2`): when two of its roots, not only of its simple roots, have the pairing `-3`. -/
theorem isTypeG2_iff_isG2 [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)
    {C : CartanDatum b.support} (h : C.cartan = b.cartanMatrix.transpose) :
    C.IsTypeG2 ↔ P.IsG2 := by
  have hC (i j : b.support) : C.cartan i j = P.pairingIn ℤ j i := by
    rw [h]
    rfl
  constructor
  · intro hG
    obtain ⟨i, j, -, -, h1, -⟩ := (isTypeG2_iff C).1 hG
    exact P.isG2_iff.2 ⟨j, i, by rw [← hC, h1]⟩
  · intro hP
    obtain ⟨j, i, h1⟩ := exists_cartanMatrix_eq_neg_three b
    change P.pairingIn ℤ j i = -3 at h1
    rw [← hC] at h1
    have h2 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed j i
    rw [← hC, ← hC, h1] at h2
    have hij : i ≠ j := by
      rintro rfl
      rw [C.cartan_diag] at h1
      omega
    classical
    have hu := Finset.eq_univ_of_card {i, j} (by
      rw [Finset.card_pair hij, Fintype.card_coe, RootPairing.IsG2.card_base_support_eq_two])
    refine (isTypeG2_iff C).2 ⟨i, j, hij, fun k => ?_, h1, by simpa using h2⟩
    have hk := Finset.mem_univ k
    rw [← hu] at hk
    simpa using hk

end RootPairing

end CartanDatum

end QuantumGroup
