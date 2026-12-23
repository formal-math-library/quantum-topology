/-
Tests for the `l`-center of a quantum group.
-/
import Mathlib
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.ParameterOne
import Canon.Lemmas.QuantumGroup.PowerCenter
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.TypeATwoRootVector
import Canon.QuantumGroup.LCenter

/-!
# Tests for `Uq.lCenter`

* In every rank, for every word and every `l`: `Z_l` contains the `l`-th powers of the root
  vectors, of the `K_i` and of their inverses, and is the least subalgebra that does; it contains
  `K (l • μ)` for every `μ` of the root lattice; `Z_m ≤ Z_l` when `l` divides `m`; and when
  `q ^ l = 1` the elements `K (l • μ)` commute with the whole algebra.
* In rank one, when `q ^ l = 1` and `q_i ^ 2 ≠ 1`: every element of `Z_l` commutes with the whole
  algebra, and none of `E`, `F`, `K_α` lies in `Z_l`.
* In rank one: `Z_1` is the whole algebra, and for `q` not a root of unity and `l ≠ 0` the
  subalgebra `Z_l` is not central.
* In type `A₂` with the reduced word `s₀ s₁ s₀` of the longest element: `Z_l` contains the
  `l`-th power of the root vector `E₀ E₁ - q⁻¹ E₁ E₀` of the non-simple root.
* The source's setting in rank one: quantum `𝔰𝔩₂` over `ℂ` at a primitive cube root of unity.
-/

namespace QuantumGroup

namespace Uq

open Finsupp

section General

variable {I : Type*} [DecidableEq I]
variable (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I) (w : List I) (l : ℕ)

/-- `Z_l` contains the `l`-th power of every root vector `E_β` of the word. -/
theorem posRootVector_pow_mem_lCenter (r : Fin w.length) :
    posRootVector k q C w r ^ l ∈ lCenter k q C w l :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨r, rfl⟩)))

/-- `Z_l` contains the `l`-th power of every root vector `F_β` of the word. -/
theorem negRootVector_pow_mem_lCenter (r : Fin w.length) :
    negRootVector k q C w r ^ l ∈ lCenter k q C w l :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨r, rfl⟩)))

/-- `Z_l` contains the `l`-th power of every `K_i`. -/
theorem K_pow_mem_lCenter (i : I) :
    K k q (RootDatum.rootLattice C) (single i 1) ^ l ∈ lCenter k q C w l := by
  rw [← K_nsmul, smul_single, nsmul_eq_mul, mul_one]
  exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

/-- `Z_l` contains the `l`-th power of the inverse of every `K_i`. -/
theorem K_neg_pow_mem_lCenter (i : I) :
    K k q (RootDatum.rootLattice C) (single i (-1)) ^ l ∈ lCenter k q C w l := by
  rw [← K_nsmul, smul_single, nsmul_eq_mul, mul_neg, mul_one]
  exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- `Z_l` is the least subalgebra that contains the `l`-th powers of the root vectors of the
word, of the `K_i` and of their inverses. -/
theorem lCenter_le_iff (S : Subalgebra k (Uq k q (RootDatum.rootLattice C))) :
    lCenter k q C w l ≤ S ↔
      (∀ r, posRootVector k q C w r ^ l ∈ S) ∧ (∀ r, negRootVector k q C w r ^ l ∈ S) ∧
        ∀ i, K k q (RootDatum.rootLattice C) (single i 1) ^ l ∈ S ∧
          K k q (RootDatum.rootLattice C) (single i (-1)) ^ l ∈ S := by
  have e1 : ∀ i : I, K k q (RootDatum.rootLattice C) (single i 1) ^ l =
      K k q (RootDatum.rootLattice C) (single i (l : ℤ)) := fun i => by
    rw [← K_nsmul, smul_single, nsmul_eq_mul, mul_one]
  have e2 : ∀ i : I, K k q (RootDatum.rootLattice C) (single i (-1)) ^ l =
      K k q (RootDatum.rootLattice C) (single i (-(l : ℤ))) := fun i => by
    rw [← K_nsmul, smul_single, nsmul_eq_mul, mul_neg, mul_one]
  refine ⟨fun h => ⟨fun r => h (posRootVector_pow_mem_lCenter k q C w l r),
    fun r => h (negRootVector_pow_mem_lCenter k q C w l r),
    fun i => ⟨h (K_pow_mem_lCenter k q C w l i), h (K_neg_pow_mem_lCenter k q C w l i)⟩⟩, ?_⟩
  rintro ⟨hE, hF, hK⟩
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hE r
  · exact hF r
  · change K k q (RootDatum.rootLattice C) (single i (l : ℤ)) ∈ S
    rw [← e1 i]
    exact (hK i).1
  · change K k q (RootDatum.rootLattice C) (single i (-(l : ℤ))) ∈ S
    rw [← e2 i]
    exact (hK i).2

/-- `Z_l` contains `K (l • μ)` for every element `μ` of the root lattice. -/
theorem K_nsmul_mem_lCenter (μ : I →₀ ℤ) :
    K k q (RootDatum.rootLattice C) (l • μ) ∈ lCenter k q C w l := by
  induction μ using Finsupp.induction with
  | zero =>
    rw [smul_zero, K_zero]
    exact one_mem _
  | single_add a b g _ _ hg =>
    rw [smul_add, ← K_mul_K]
    refine mul_mem ?_ hg
    rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
    · have e : l • (single a (n : ℤ) : I →₀ ℤ) = (n * l) • single a 1 := by
        rw [smul_single, smul_single]
        simp [mul_comm]
      rw [e, mul_smul, K_nsmul]
      exact pow_mem (by rw [K_nsmul]; exact K_pow_mem_lCenter k q C w l a) n
    · have e : l • (single a (-(n : ℤ)) : I →₀ ℤ) = (n * l) • single a (-1) := by
        rw [smul_single, smul_single]
        simp [mul_comm]
      rw [e, mul_smul, K_nsmul]
      exact pow_mem (by rw [K_nsmul]; exact K_neg_pow_mem_lCenter k q C w l a) n

/-- If `l` divides `m` then `Z_m` lies in `Z_l`. -/
theorem lCenter_le_of_dvd {l m : ℕ} (h : l ∣ m) : lCenter k q C w m ≤ lCenter k q C w l := by
  obtain ⟨c, rfl⟩ := h
  refine (lCenter_le_iff k q C w (l * c) _).mpr ⟨fun r => ?_, fun r => ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [pow_mul]
    exact pow_mem (posRootVector_pow_mem_lCenter k q C w l r) c
  · rw [pow_mul]
    exact pow_mem (negRootVector_pow_mem_lCenter k q C w l r) c
  · rw [pow_mul]
    exact pow_mem (K_pow_mem_lCenter k q C w l i) c
  · rw [pow_mul]
    exact pow_mem (K_neg_pow_mem_lCenter k q C w l i) c

omit [DecidableEq I] in
/-- In every rank, when `q ^ l = 1` the elements `K (l • μ)` of `Z_l` commute with the whole
algebra. -/
theorem K_nsmul_mul_comm (hq : q ^ l = 1) (μ : I →₀ ℤ)
    (x : Uq k q (RootDatum.rootLattice C)) :
    K k q (RootDatum.rootLattice C) (l • μ) * x = x * K k q (RootDatum.rootLattice C) (l • μ) := by
  refine K_mul_comm_of_pairing (fun i => ?_) x
  rw [map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast, hq, one_zpow]

end General

section RankOne

variable {I : Type*} [DecidableEq I] [Unique I]
variable {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I) (l : ℕ)

/-- In rank one, when `q ^ l = 1` and `q_i ^ 2 ≠ 1`, every element of `Z_l` commutes with the
whole algebra. -/
theorem mul_comm_of_mem_lCenter (hq : q ^ l = 1) (hq2 : (q ^ C.d default) ^ 2 ≠ 1)
    {z : Uq k q (RootDatum.rootLattice C)} (hz : z ∈ lCenter k q C [default] l)
    (x : Uq k q (RootDatum.rootLattice C)) : z * x = x * z := by
  have hl : ((q ^ C.d default) ^ 2) ^ l = 1 := by
    have e : ((q ^ C.d default) ^ 2) ^ l = (q ^ l) ^ (C.d default * 2) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [e, hq, one_pow]
  have hp : ∀ p : ℤ, ((q ^ p : kˣ) : k) ^ l = 1 := fun p => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hq, one_zpow, Units.val_one]
  have hle : lCenter k q C [default] l ≤
      Subalgebra.center k (Uq k q (RootDatum.rootLattice C)) := by
    refine (lCenter_le_iff k q C [default] l _).mpr ⟨fun r => ?_, fun r => ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [posRootVector_singleton, Subalgebra.mem_center_iff]
      intro b
      refine (mul_comm_of_generators (fun i => ?_) (fun i => ?_) (fun μ => ?_) b).symm
      · rw [Subsingleton.elim i default]
        exact (Commute.pow_self _ l).eq
      · rw [Subsingleton.elim i default]
        exact (F_mul_E_pow_comm default hl hq2).symm
      · rw [K_mul_E_pow, hp, one_smul]
    · rw [negRootVector_singleton, Subalgebra.mem_center_iff]
      intro b
      refine (mul_comm_of_generators (fun i => ?_) (fun i => ?_) (fun μ => ?_) b).symm
      · rw [Subsingleton.elim i default]
        exact (E_mul_F_pow_comm default hl hq2).symm
      · rw [Subsingleton.elim i default]
        exact (Commute.pow_self _ l).eq
      · rw [K_mul_F_pow, hp, one_smul]
    · rw [← K_nsmul, Subalgebra.mem_center_iff]
      exact fun b => (K_nsmul_mul_comm k q C l hq _ b).symm
    · rw [← K_nsmul, Subalgebra.mem_center_iff]
      exact fun b => (K_nsmul_mul_comm k q C l hq _ b).symm
  exact (Subalgebra.mem_center_iff.mp (hle hz) x).symm

/-- In rank one, when `q ^ l = 1` and `q_i ^ 2 ≠ 1`, the generator `E` is not in `Z_l`. -/
theorem E_notMem_lCenter (hq : q ^ l = 1) (hq2 : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    E k q (RootDatum.rootLattice C) i ∉ lCenter k q C [default] l := fun h =>
  K_root_mul_E_ne (RootDatum.rootLattice C) hq2 i (mul_comm_of_mem_lCenter q C l hq hq2 h _).symm

/-- In rank one, when `q ^ l = 1` and `q_i ^ 2 ≠ 1`, the generator `F` is not in `Z_l`. -/
theorem F_notMem_lCenter (hq : q ^ l = 1) (hq2 : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    F k q (RootDatum.rootLattice C) i ∉ lCenter k q C [default] l := fun h =>
  K_root_mul_F_ne (RootDatum.rootLattice C) hq2 i (mul_comm_of_mem_lCenter q C l hq hq2 h _).symm

/-- In rank one, when `q ^ l = 1` and `q_i ^ 2 ≠ 1`, the element `K_α` is not in `Z_l`, which
contains its power `K_α ^ l`. -/
theorem K_notMem_lCenter (hq : q ^ l = 1) (hq2 : (q ^ C.d default) ^ 2 ≠ 1) :
    K k q (RootDatum.rootLattice C) (single default 1) ∉ lCenter k q C [default] l := fun h =>
  K_root_mul_E_ne (RootDatum.rootLattice C) hq2 default (mul_comm_of_mem_lCenter q C l hq hq2 h _)

/-- In rank one `Z_1` is the whole algebra. -/
theorem lCenter_one : lCenter k q C [default] 1 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← adjoin_generators (k := k) (q := q) (R := RootDatum.rootLattice C)]
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · have h := posRootVector_pow_mem_lCenter k q C [default] 1 ⟨0, Nat.zero_lt_one⟩
    rw [pow_one, posRootVector_singleton] at h
    rw [Subsingleton.elim i default]
    exact h
  · have h := negRootVector_pow_mem_lCenter k q C [default] 1 ⟨0, Nat.zero_lt_one⟩
    rw [pow_one, negRootVector_singleton] at h
    rw [Subsingleton.elim i default]
    exact h
  · have h := K_nsmul_mem_lCenter k q C [default] 1 μ
    rwa [one_nsmul] at h

/-- In rank one, for `q` not a root of unity and `l ≠ 0`, the subalgebra `Z_l` is not central:
`E ^ l` does not commute with `K_α`. -/
theorem exists_mul_ne_mul_of_mem_lCenter (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (hl : l ≠ 0) :
    ∃ z ∈ lCenter k q C [default] l, ∃ x, z * x ≠ x * z := by
  refine ⟨E k q (RootDatum.rootLattice C) default ^ l, ?_,
    K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default), fun h => ?_⟩
  · have h := posRootVector_pow_mem_lCenter k q C [default] l ⟨0, Nat.zero_lt_one⟩
    rwa [posRootVector_singleton] at h
  · rw [K_mul_E_pow, (RootDatum.rootLattice C).pairing_root, C.cartan_diag,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul] at h
    have hc : ((q ^ ((C.d default : ℤ) * 2 * (l : ℤ)) : kˣ) : k) - 1 ≠ 0 := by
      refine sub_ne_zero.mpr fun h1 => ?_
      have h2 := hq _ (Units.ext h1)
      have hd := C.d_pos default
      have : (C.d default : ℤ) * 2 * (l : ℤ) ≠ 0 := by positivity
      exact this h2
    have h0 : (((q ^ ((C.d default : ℤ) * 2 * (l : ℤ)) : kˣ) : k) - 1) •
        (E k q (RootDatum.rootLattice C) default ^ l *
          K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default)) = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    exact E_pow_ne_zero_of_generic C hq default l
      (eq_zero_of_mul_K_eq_zero ((smul_eq_zero.mp h0).resolve_left hc))

end RankOne

section TypeA2

variable (k : Type*) [Field k] (q : kˣ) (l : ℕ)

/-- In type `A₂` with the reduced word `s₀ s₁ s₀` of the longest element, `Z_l` contains the
`l`-th power of the root vector `E₀ E₁ - q⁻¹ E₁ E₀` of the non-simple root. -/
theorem quantumCommutator_pow_mem_lCenter :
    (E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 *
          E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 -
        ((q⁻¹ : kˣ) : k) • (E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 *
          E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0)) ^ l ∈
      lCenter k q (CartanDatum.typeA 2) [0, 1, 0] l := by
  rw [← posRootVector_typeA_two]
  exact posRootVector_pow_mem_lCenter k q _ _ l _

end TypeA2

section Example

/-- The primitive cube root of unity `e^{2πi/3}` of `ℂ`, as a unit. -/
noncomputable abbrev zetaThree : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)

/-- `e^{2πi/3}` is a primitive cube root of unity. -/
theorem zetaThree_isPrimitiveRoot : IsPrimitiveRoot (zetaThree : ℂ) 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa using h

/-- The cube of `e^{2πi/3}` is `1`. -/
theorem zetaThree_pow : zetaThree ^ 3 = 1 :=
  Units.ext (by simpa using zetaThree_isPrimitiveRoot.pow_eq_one)

/-- In type `A₁` the square of `ζ ^ d`, for `ζ = e^{2πi/3}`, is not `1`. -/
theorem zetaThree_pow_d_sq_ne_one : (zetaThree ^ (CartanDatum.typeA 1).d default) ^ 2 ≠ 1 := by
  intro h
  have h1 : (zetaThree : ℂ) ^ 2 = 1 := by
    have h2 := congrArg Units.val h
    simpa [CartanDatum.typeA, CartanDatum.ofSymm] using h2
  exact zetaThree_isPrimitiveRoot.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h1

/-- The source's setting in rank one: quantum `𝔰𝔩₂` over `ℂ` at the primitive cube root of unity
`ζ = e^{2πi/3}`, with `l = 3`, an odd number above the Coxeter number `2`.  `Z_3` contains `E ^ 3`,
`F ^ 3`, `K ^ 3` and `K ^ (-3)`, every element of `Z_3` commutes with the whole algebra, and none
of `E`, `F`, `K` lies in `Z_3`. -/
theorem lCenter_sl2_complex :
    E ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ 3 ∈
      lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3 ∧
    F ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ 3 ∈
      lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3 ∧
    K ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)) (single 0 1) ^ 3 ∈
      lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3 ∧
    K ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)) (single 0 (-1)) ^ 3 ∈
      lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3 ∧
    (∀ z ∈ lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3,
      ∀ x : Uq ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)), z * x = x * z) ∧
    E ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ∉
      lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3 ∧
    F ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ∉
      lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3 ∧
    K ℂ zetaThree (RootDatum.rootLattice (CartanDatum.typeA 1)) (single 0 1) ∉
      lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3 := by
  refine ⟨?_, ?_, K_pow_mem_lCenter ℂ zetaThree _ [0] 3 0, K_neg_pow_mem_lCenter ℂ zetaThree _ [0] 3 0,
    fun z hz x => mul_comm_of_mem_lCenter zetaThree _ 3 zetaThree_pow zetaThree_pow_d_sq_ne_one hz x,
    E_notMem_lCenter zetaThree _ 3 zetaThree_pow zetaThree_pow_d_sq_ne_one 0,
    F_notMem_lCenter zetaThree _ 3 zetaThree_pow zetaThree_pow_d_sq_ne_one 0,
    K_notMem_lCenter zetaThree _ 3 zetaThree_pow zetaThree_pow_d_sq_ne_one⟩
  · have h := posRootVector_pow_mem_lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3
      ⟨0, Nat.zero_lt_one⟩
    rwa [posRootVector_singleton] at h
  · have h := negRootVector_pow_mem_lCenter ℂ zetaThree (CartanDatum.typeA 1) [0] 3
      ⟨0, Nat.zero_lt_one⟩
    rwa [negRootVector_singleton] at h

end Example

end Uq

end QuantumGroup
