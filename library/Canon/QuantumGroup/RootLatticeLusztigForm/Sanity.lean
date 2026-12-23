/-
Tests for Lusztig's quantum group at a root of unity.
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.QuantumGroup.RootLatticeLusztigForm
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QNumberRootOfUnity
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.RestrictedScalar
import Canon.Lemmas.QuantumGroup.RestrictedSerre
import Canon.Lemmas.QuantumGroup.RestrictedWeyl

/-!
# Tests for `CartanDatum.lusztigQuantumGroup`

Write `U = C.lusztigQuantumGroup R ζ`, an algebra over `R`, with the divided powers `E i n`,
`F i n` and the elements `K i`, `Kinv i`, and `ζ_i = ζ ^ d_i`.

* Every `C`, `R`, `ζ`: `U` is the restricted quantum group at `ζ` of the root lattice of `C`;
  the relations of the source hold in `U` with `ζ_i` in place of `v_i`: the `K i`, `Kinv i`
  commute and are inverse to each other, `K_i E_j K_i⁻¹ = ζ_i ^ a_ij E_j` and its analogue for
  `F_j`, the commutator of `E_i` and `F_j`, the Serre relations with divided powers;
  `E_i ^ n = [n]! E_i^(n)` and the products of divided powers; the `E i n`, `F i n`, `K i`,
  `Kinv i` generate `U`.
* Roots of unity, `R` an integral domain: if `ζ_i ^ p = 1` and `ζ_i ^ 2 ≠ 1` then
  `E_i ^ p = F_i ^ p = 0`; this holds for a primitive `p`-th root of unity `ζ` with `p > 1` odd
  and prime to `d_i`, the case of the source.
* Type `A₁`: the Weyl modules; no divided power vanishes; at a primitive root of unity of odd
  order `p` in a field, `E ^ p = 0` while `E^(p) ≠ 0` and `E ^ n ≠ 0` for `n < p`; the cube root
  of unity `exp (2 π i / 3)` in the complex numbers; at `ζ = 2` in the rational numbers no power
  of `E` vanishes; the relation between `K` and `E` determines its scalar `ζ ^ 2`.
* Type `B₂`: `K_1 E_2 = ζ ^ (-2) E_2 K_1` and `K_2 E_1 = ζ ^ (-2) E_1 K_2`, the symmetrizers
  `d = (1, 2)` making up for the Cartan matrix not being symmetric.
-/

namespace QuantumGroup.CartanDatum.LusztigQuantumGroupSanity

open lusztigQuantumGroup

/-! ### Every Cartan datum, ring and unit -/

section General

variable {I : Type*} (C : CartanDatum I) (R : Type*) [CommRing R] (ζ : Rˣ)

/-- The algebra `U_p` is the restricted quantum group at `ζ` of the root lattice of `C`: the base
change along `v ↦ ζ` of the divided power form over `ℤ[v, v⁻¹]`, whose elements `K_μ` are the
monomials in the `K_i` and their inverses. -/
theorem rootLusztig_eq_restrictedUq :
    C.lusztigQuantumGroup R ζ = RestrictedUq (RootDatum.rootLattice C) R ζ :=
  rfl

/-- `K_i K_i⁻¹ = 1`. -/
theorem rootLusztig_K_mul_Kinv (i : I) : K C R ζ i * Kinv C R ζ i = 1 := by
  have h := RestrictedUq.K_mul_K (RootDatum.rootLattice C) R ζ (Finsupp.single i 1)
    (-Finsupp.single i 1)
  rw [add_neg_cancel, RestrictedUq.K_zero] at h
  exact h

/-- `K_i⁻¹ K_i = 1`. -/
theorem rootLusztig_Kinv_mul_K (i : I) : Kinv C R ζ i * K C R ζ i = 1 := by
  have h := RestrictedUq.K_mul_K (RootDatum.rootLattice C) R ζ (-Finsupp.single i 1)
    (Finsupp.single i 1)
  rw [neg_add_cancel, RestrictedUq.K_zero] at h
  exact h

/-- The `K_i` commute with one another. -/
theorem rootLusztig_K_mul_K_comm (i j : I) : K C R ζ i * K C R ζ j = K C R ζ j * K C R ζ i := by
  have h1 := RestrictedUq.K_mul_K (RootDatum.rootLattice C) R ζ (Finsupp.single i 1)
    (Finsupp.single j 1)
  have h2 := RestrictedUq.K_mul_K (RootDatum.rootLattice C) R ζ (Finsupp.single j 1)
    (Finsupp.single i 1)
  rw [add_comm] at h2
  exact h1.trans h2.symm

/-- The `K_i` commute with the `K_j⁻¹`. -/
theorem rootLusztig_K_mul_Kinv_comm (i j : I) :
    K C R ζ i * Kinv C R ζ j = Kinv C R ζ j * K C R ζ i := by
  have h1 := RestrictedUq.K_mul_K (RootDatum.rootLattice C) R ζ (Finsupp.single i 1)
    (-Finsupp.single j 1)
  have h2 := RestrictedUq.K_mul_K (RootDatum.rootLattice C) R ζ (-Finsupp.single j 1)
    (Finsupp.single i 1)
  rw [add_comm] at h2
  exact h1.trans h2.symm

/-- `E_i^(0) = 1`. -/
theorem rootLusztig_E_zero (i : I) : E C R ζ i 0 = 1 :=
  RestrictedUq.E_zero _ _ _ i

/-- `F_i^(0) = 1`. -/
theorem rootLusztig_F_zero (i : I) : F C R ζ i 0 = 1 :=
  RestrictedUq.F_zero _ _ _ i

/-- `K_i E_j^(n) = (ζ_i ^ a_ij) ^ n E_j^(n) K_i` with `ζ_i = ζ ^ d_i`. -/
theorem rootLusztig_K_mul_E (i j : I) (n : ℕ) :
    K C R ζ i * E C R ζ j n =
      (((ζ ^ C.d i) ^ C.cartan i j : Rˣ) : R) ^ n • (E C R ζ j n * K C R ζ i) := by
  have h := RestrictedUq.K_mul_E (RootDatum.rootLattice C) R ζ (Finsupp.single i 1) j n
  have h2 : (RootDatum.rootLattice C).pairing j (Finsupp.single i 1) =
      (C.d i : ℤ) * C.cartan i j := (RootDatum.rootLattice C).pairing_root i j
  rw [h2, zpow_mul, zpow_natCast] at h
  exact h

/-- `K_i F_j^(n) = (ζ_i ^ (-a_ij)) ^ n F_j^(n) K_i` with `ζ_i = ζ ^ d_i`. -/
theorem rootLusztig_K_mul_F (i j : I) (n : ℕ) :
    K C R ζ i * F C R ζ j n =
      (((ζ ^ C.d i) ^ (-C.cartan i j) : Rˣ) : R) ^ n • (F C R ζ j n * K C R ζ i) := by
  have h := RestrictedUq.K_mul_F (RootDatum.rootLattice C) R ζ (Finsupp.single i 1) j n
  have h2 : (RootDatum.rootLattice C).pairing j (Finsupp.single i 1) =
      (C.d i : ℤ) * C.cartan i j := (RootDatum.rootLattice C).pairing_root i j
  rw [h2, ← mul_neg, zpow_mul, zpow_natCast] at h
  exact h

/-- `K_i E_j K_i⁻¹ = ζ_i ^ a_ij E_j`, the relation of the source at `v = ζ`. -/
theorem rootLusztig_K_mul_E_mul_Kinv (i j : I) :
    K C R ζ i * E C R ζ j 1 * Kinv C R ζ i =
      (((ζ ^ C.d i) ^ C.cartan i j : Rˣ) : R) • E C R ζ j 1 := by
  rw [rootLusztig_K_mul_E, pow_one, smul_mul_assoc, mul_assoc, rootLusztig_K_mul_Kinv, mul_one]

/-- `K_i F_j K_i⁻¹ = ζ_i ^ (-a_ij) F_j`, the relation of the source at `v = ζ`. -/
theorem rootLusztig_K_mul_F_mul_Kinv (i j : I) :
    K C R ζ i * F C R ζ j 1 * Kinv C R ζ i =
      (((ζ ^ C.d i) ^ (-C.cartan i j) : Rˣ) : R) • F C R ζ j 1 := by
  rw [rootLusztig_K_mul_F, pow_one, smul_mul_assoc, mul_assoc, rootLusztig_K_mul_Kinv, mul_one]

/-- `E_i ^ n = [n]! E_i^(n)`, with the quantum factorial at `ζ_i = ζ ^ d_i`. -/
theorem rootLusztig_E_one_pow (i : I) (n : ℕ) :
    E C R ζ i 1 ^ n = qFactorial (ζ ^ C.d i) n • E C R ζ i n :=
  RestrictedUq.E_one_pow _ _ _ i n

/-- `F_i ^ n = [n]! F_i^(n)`, with the quantum factorial at `ζ_i = ζ ^ d_i`. -/
theorem rootLusztig_F_one_pow (i : I) (n : ℕ) :
    F C R ζ i 1 ^ n = qFactorial (ζ ^ C.d i) n • F C R ζ i n :=
  RestrictedUq.F_one_pow _ _ _ i n

/-- `E_i^(m) E_i^(n) = [m + n choose m] E_i^(m + n)`, the Gaussian binomial at `ζ_i`. -/
theorem rootLusztig_E_mul_E (i : I) (m n : ℕ) :
    E C R ζ i m * E C R ζ i n = qBinomial (ζ ^ C.d i) (m + n) m • E C R ζ i (m + n) :=
  RestrictedUq.E_mul_E _ _ _ i m n

/-- `F_i^(m) F_i^(n) = [m + n choose m] F_i^(m + n)`, the Gaussian binomial at `ζ_i`. -/
theorem rootLusztig_F_mul_F (i : I) (m n : ℕ) :
    F C R ζ i m * F C R ζ i n = qBinomial (ζ ^ C.d i) (m + n) m • F C R ζ i (m + n) :=
  RestrictedUq.F_mul_F _ _ _ i m n

/-- `(ζ_i - ζ_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, the relation of the source at `v = ζ`
with the denominator cleared. -/
theorem rootLusztig_sub_inv_smul_E_mul_F_sub (i : I) :
    (((ζ ^ C.d i : Rˣ) : R) - (((ζ ^ C.d i)⁻¹ : Rˣ) : R)) •
        (E C R ζ i 1 * F C R ζ i 1 - F C R ζ i 1 * E C R ζ i 1) =
      K C R ζ i - Kinv C R ζ i := by
  have h1 := RestrictedUq.E_mul_F_sub (RootDatum.rootLattice C) R ζ i
  have h2 := RestrictedUq.sub_inv_smul_kBinomial_one (RootDatum.rootLattice C) R ζ i 0
  rw [zpow_zero, neg_zero, zpow_zero, Units.val_one, one_smul, one_smul] at h2
  exact (congrArg _ h1).trans h2

/-- `E_i F_j = F_j E_i` for `i ≠ j`. -/
theorem rootLusztig_E_mul_F_comm {i j : I} (hij : i ≠ j) :
    E C R ζ i 1 * F C R ζ j 1 = F C R ζ j 1 * E C R ζ i 1 :=
  RestrictedUq.E_mul_F_comm _ _ _ hij

/-- The Serre relation of the source: `∑_s (-1)^s E_i^(s) E_j E_i^(1 - a_ij - s) = 0` for
`i ≠ j`, the sum over `s = 0, …, 1 - a_ij`. -/
theorem rootLusztig_serre_E {i j : I} (hij : i ≠ j) :
    ∑ s ∈ Finset.range (C.serreExp i j + 1), (-1 : C.lusztigQuantumGroup R ζ) ^ s *
      (E C R ζ i s * E C R ζ j 1 * E C R ζ i (C.serreExp i j - s)) = 0 :=
  RestrictedUq.sum_E_mul_E_mul_E _ _ _ hij

/-- The Serre relation of the source: `∑_s (-1)^s F_i^(s) F_j F_i^(1 - a_ij - s) = 0` for
`i ≠ j`, the sum over `s = 0, …, 1 - a_ij`. -/
theorem rootLusztig_serre_F {i j : I} (hij : i ≠ j) :
    ∑ s ∈ Finset.range (C.serreExp i j + 1), (-1 : C.lusztigQuantumGroup R ζ) ^ s *
      (F C R ζ i s * F C R ζ j 1 * F C R ζ i (C.serreExp i j - s)) = 0 :=
  RestrictedUq.sum_F_mul_F_mul_F _ _ _ hij

/-- The number of terms of the Serre relation: `C.serreExp i j = 1 - a_ij` for `i ≠ j`. -/
theorem rootLusztig_serreExp {i j : I} (hij : i ≠ j) :
    (C.serreExp i j : ℤ) = 1 - C.cartan i j := by
  have h := C.cartan_nonpos i j hij
  rw [CartanDatum.serreExp, Int.toNat_of_nonneg (by omega)]

/-- The divided powers `E_i^(n)`, `F_i^(n)` and the elements `K_i`, `K_i⁻¹` generate `U_p` as an
algebra over `R`. -/
theorem rootLusztig_adjoin_generators :
    Algebra.adjoin R (Set.range (fun p : I × ℕ => E C R ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F C R ζ p.1 p.2) ∪ Set.range (K C R ζ) ∪
      Set.range (Kinv C R ζ)) = ⊤ := by
  set S := Algebra.adjoin R (Set.range (fun p : I × ℕ => E C R ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F C R ζ p.1 p.2) ∪ Set.range (K C R ζ) ∪
      Set.range (Kinv C R ζ)) with hS
  have hK : ∀ i, K C R ζ i ∈ S := fun i =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hKinv : ∀ i, Kinv C R ζ i ∈ S := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hmul : ∀ μ ν : I →₀ ℤ,
      (RestrictedUq.K (RootDatum.rootLattice C) R ζ (μ + ν) : C.lusztigQuantumGroup R ζ) =
        RestrictedUq.K (RootDatum.rootLattice C) R ζ μ *
          RestrictedUq.K (RootDatum.rootLattice C) R ζ ν :=
    fun μ ν => (RestrictedUq.K_mul_K _ _ _ μ ν).symm
  have hzero : (RestrictedUq.K (RootDatum.rootLattice C) R ζ 0 : C.lusztigQuantumGroup R ζ) = 1 :=
    RestrictedUq.K_zero _ _ _
  have hnat : ∀ (i : I) (n : ℕ),
      (RestrictedUq.K (RootDatum.rootLattice C) R ζ (Finsupp.single i (n : ℤ)) :
        C.lusztigQuantumGroup R ζ) ∈ S ∧
      (RestrictedUq.K (RootDatum.rootLattice C) R ζ (Finsupp.single i (-(n : ℤ))) :
        C.lusztigQuantumGroup R ζ) ∈ S := by
    intro i n
    induction n with
    | zero =>
      rw [Nat.cast_zero, neg_zero, Finsupp.single_zero, hzero]
      exact ⟨S.one_mem, S.one_mem⟩
    | succ n ih =>
      have hneg : Finsupp.single i (-1 : ℤ) = -Finsupp.single i (1 : ℤ) :=
        Finsupp.single_neg _ _
      rw [Nat.cast_succ, neg_add, Finsupp.single_add, Finsupp.single_add, hmul, hmul, hneg]
      exact ⟨S.mul_mem ih.1 (hK i), S.mul_mem ih.2 (hKinv i)⟩
  have hall : ∀ μ : I →₀ ℤ,
      (RestrictedUq.K (RootDatum.rootLattice C) R ζ μ : C.lusztigQuantumGroup R ζ) ∈ S := by
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero =>
      rw [hzero]
      exact S.one_mem
    | add μ ν hμ hν =>
      rw [hmul]
      exact S.mul_mem hμ hν
    | single i n =>
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · exact (hnat i m).1
      · exact (hnat i m).2
  have h := RestrictedUq.adjoin_generators (RootDatum.rootLattice C) R ζ
  refine top_le_iff.mp (h.symm.le.trans (Algebra.adjoin_le ?_))
  rintro _ ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
  · exact hall μ

end General

/-! ### Roots of unity -/

section RootOfUnity

variable {I : Type*} (C : CartanDatum I) (R : Type*) [CommRing R] [IsDomain R] (ζ : Rˣ)

/-- Over an integral domain, if `ζ_i ^ p = 1` with `p > 0` and `ζ_i ^ 2 ≠ 1`, where
`ζ_i = ζ ^ d_i`, then `E_i ^ p = 0` and `F_i ^ p = 0` in `U_p`. -/
theorem rootLusztig_pow_eq_zero (i : I) (p : ℕ) (hp : 0 < p) (h1 : (ζ ^ C.d i) ^ p = 1)
    (h2 : (ζ ^ C.d i) ^ 2 ≠ 1) : E C R ζ i 1 ^ p = 0 ∧ F C R ζ i 1 ^ p = 0 := by
  have h := qFactorial_eq_zero_of_pow_eq_one (ζ ^ C.d i) p hp h1 h2
  rw [rootLusztig_E_one_pow, rootLusztig_F_one_pow, h, zero_smul, zero_smul]
  exact ⟨rfl, rfl⟩

/-- The case of the source: over an integral domain, at a primitive `p`-th root of unity `ζ`
with `p > 1` odd and prime to the symmetrizer `d_i`, the `p`-th powers of `E_i` and `F_i`
vanish in `U_p`.  In the source `d_i` is `1`, `2` or `3`, and `p` is prime to `3` where some
`d_i` is `3`. -/
theorem rootLusztig_pow_eq_zero_of_isPrimitiveRoot (i : I) (p : ℕ) (hp : 1 < p) (hodd : Odd p)
    (hd : (C.d i).Coprime p) (hζ : IsPrimitiveRoot (ζ : R) p) :
    E C R ζ i 1 ^ p = 0 ∧ F C R ζ i 1 ^ p = 0 := by
  have hv : IsPrimitiveRoot (ζ ^ C.d i) p :=
    (IsPrimitiveRoot.coe_units_iff.mp hζ).pow_of_coprime _ hd
  exact rootLusztig_pow_eq_zero C R ζ i p (by omega) hv.pow_eq_one
    (sq_ne_one_of_isPrimitiveRoot _ hp hodd hv)

end RootOfUnity

/-! ### Type `A₁` -/

section TypeA1

variable (R : Type*) [CommRing R] (ζ : Rˣ)

/-- The Weyl module of highest weight `n` of `U_p` in type `A₁`, on `R ^ (n + 1)`, whatever
`ζ`: the divided powers act by Gaussian binomials at `ζ`,
`E^(r) e_b = [n - b + r choose r] e_(b - r)` and `F^(r) e_b = [b + r choose r] e_(b + r)`, and
`K e_b = ζ ^ (n - 2 b) e_b`. -/
theorem rootLusztig_typeA1_weyl (n : ℕ) :
    ∃ ρ : (CartanDatum.typeA 1).lusztigQuantumGroup R ζ →ₐ[R]
        Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      (∀ (r : ℕ) (a b : Fin (n + 1)), ρ (E (CartanDatum.typeA 1) R ζ 0 r) a b =
        if (a : ℕ) + r = (b : ℕ) then qBinomial ζ (n - (a : ℕ)) r else 0) ∧
      (∀ (r : ℕ) (a b : Fin (n + 1)), ρ (F (CartanDatum.typeA 1) R ζ 0 r) a b =
        if (a : ℕ) = (b : ℕ) + r then qBinomial ζ (a : ℕ) r else 0) ∧
      ρ (K (CartanDatum.typeA 1) R ζ 0) =
        Matrix.diagonal fun a : Fin (n + 1) => ((ζ ^ ((n : ℤ) - 2 * ((a : ℕ) : ℤ)) : Rˣ) : R) := by
  refine ⟨RestrictedUq.weylRep R ζ n, fun r a b => ?_, fun r a b => ?_, ?_⟩
  · exact (congrFun (congrFun (RestrictedUq.weylRep_E R ζ n r) a) b).trans
      (Sl2Weyl.EDiv_apply ζ n r a b)
  · exact (congrFun (congrFun (RestrictedUq.weylRep_F R ζ n r) a) b).trans
      (Sl2Weyl.FDiv_apply ζ n r a b)
  · exact RestrictedUq.weylRep_K_root R ζ n

/-- In type `A₁`, over a nontrivial ring, no divided power `E^(n)` or `F^(n)` vanishes in `U_p`,
at any `ζ`. -/
theorem rootLusztig_typeA1_ne_zero [Nontrivial R] (n : ℕ) :
    E (CartanDatum.typeA 1) R ζ 0 n ≠ 0 ∧ F (CartanDatum.typeA 1) R ζ 0 n ≠ 0 :=
  ⟨RestrictedUq.E_ne_zero R ζ n, RestrictedUq.F_ne_zero R ζ n⟩

/-- In type `A₁`, `K E = ζ ^ 2 E K`. -/
theorem rootLusztig_typeA1_K_mul_E :
    K (CartanDatum.typeA 1) R ζ 0 * E (CartanDatum.typeA 1) R ζ 0 1 =
      (ζ : R) ^ 2 • (E (CartanDatum.typeA 1) R ζ 0 1 * K (CartanDatum.typeA 1) R ζ 0) := by
  have h := rootLusztig_K_mul_E (CartanDatum.typeA 1) R ζ 0 0 1
  have h1 : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h2 : (CartanDatum.typeA 1).cartan 0 0 = 2 := (CartanDatum.typeA 1).cartan_diag 0
  rw [h1, h2, pow_one, pow_one, zpow_ofNat, Units.val_pow_eq_pow_val] at h
  exact h

end TypeA1

section TypeA1Field

variable (k : Type*) [Field k] (ζ : kˣ)

/-- In type `A₁` over a field the relation between `K` and `E` determines its scalar:
`K E = c E K` holds for `c = ζ ^ 2` only. -/
theorem rootLusztig_typeA1_K_mul_E_eq_smul_iff (c : k) :
    K (CartanDatum.typeA 1) k ζ 0 * E (CartanDatum.typeA 1) k ζ 0 1 =
        c • (E (CartanDatum.typeA 1) k ζ 0 1 * K (CartanDatum.typeA 1) k ζ 0) ↔
      c = (ζ : k) ^ 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := RestrictedUq.eq_of_K_mul_E_eq_smul (RootDatum.rootLattice (CartanDatum.typeA 1))
      ζ 0 1 (Finsupp.single 0 1) c (RestrictedUq.E_ne_zero k ζ 1) h
    have h2 : (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 (Finsupp.single 0 1) =
        2 := by
      have h3 := (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing_root 0 0
      have h4 : ((CartanDatum.typeA 1).d 0 : ℤ) = 1 := rfl
      rw [h4, one_mul, (CartanDatum.typeA 1).cartan_diag 0] at h3
      exact h3
    rw [h2, pow_one, zpow_ofNat, Units.val_pow_eq_pow_val] at h1
    exact h1
  · rw [h]
    exact rootLusztig_typeA1_K_mul_E k ζ

/-- In type `A₁` over a field, at a primitive `p`-th root of unity `ζ` with `p > 1` odd, the
case of the source: `E ^ p = 0` in `U_p`, the divided power `E^(p)` is not zero, and the powers
`E ^ n` with `n < p` are not zero.  So `E^(p)` is not a multiple of a power of `E`: the divided
powers are new elements. -/
theorem rootLusztig_typeA1_isPrimitiveRoot (p : ℕ) (hp : 1 < p) (hodd : Odd p)
    (hζ : IsPrimitiveRoot (ζ : k) p) :
    E (CartanDatum.typeA 1) k ζ 0 1 ^ p = 0 ∧ E (CartanDatum.typeA 1) k ζ 0 p ≠ 0 ∧
      ∀ n < p, E (CartanDatum.typeA 1) k ζ 0 1 ^ n ≠ 0 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  refine ⟨(rootLusztig_pow_eq_zero_of_isPrimitiveRoot (CartanDatum.typeA 1) k ζ 0 p hp hodd
    (by rw [hd]; exact Nat.coprime_one_left p) hζ).1, RestrictedUq.E_ne_zero k ζ p,
    fun n hn => ?_⟩
  refine RestrictedUq.E_one_pow_ne_zero _ ζ 0 n (RestrictedUq.E_ne_zero k ζ n) ?_
  rw [hd, pow_one]
  exact qFactorial_ne_zero_of_isPrimitiveRoot ζ hodd (IsPrimitiveRoot.coe_units_iff.mp hζ) hn

/-- At the cube root of unity `exp (2 π i / 3)` in the complex numbers, in type `A₁`:
`E ^ 3 = 0` in `U_3`, while `E^(3) ≠ 0` and `E ^ 2 ≠ 0`. -/
theorem rootLusztig_typeA1_cubeRoot :
    E (CartanDatum.typeA 1) ℂ
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)) 0 1 ^ 3 =
        0 ∧
      E (CartanDatum.typeA 1) ℂ
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)) 0 3 ≠
        0 ∧
      E (CartanDatum.typeA 1) ℂ
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)) 0 1 ^ 2 ≠
        0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    rw [Nat.cast_ofNat] at h
    exact h
  have h := rootLusztig_typeA1_isPrimitiveRoot ℂ
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _)) 3
    (by norm_num) (by decide) hζ
  exact ⟨h.1, h.2.1, h.2.2 2 (by norm_num)⟩

/-- At `ζ = 2` in the rational numbers, which is not a root of unity, no power of `E` vanishes
in type `A₁`, unlike at a root of unity. -/
theorem rootLusztig_typeA1_E_pow_ne_zero_two (n : ℕ) :
    E (CartanDatum.typeA 1) ℚ (Units.mk0 2 two_ne_zero) 0 1 ^ n ≠ 0 := by
  refine RestrictedUq.E_one_pow_ne_zero _ _ 0 n (RestrictedUq.E_ne_zero ℚ _ n) ?_
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one]
  refine qFactorial_ne_zero _ (fun m hm => ?_) n
  have h2 : ((2 : ℚ)) ^ m = 1 := by
    have := congrArg Units.val hm
    rwa [Units.val_zpow_eq_zpow_val] at this
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h2

end TypeA1Field

/-! ### Type `B₂`: the symmetrizers -/

section TypeB2

variable (R : Type*) [CommRing R] (ζ : Rˣ)

/-- In type `B₂`, with Cartan matrix of rows `(2, -2)`, `(-1, 2)` and symmetrizers `(1, 2)`:
`K_1 E_2 = ζ ^ (-2) E_2 K_1`, from `ζ_1 = ζ` and `a_12 = -2`. -/
theorem rootLusztig_typeB2_K_zero_mul_E_one :
    K CartanDatum.typeB2 R ζ 0 * E CartanDatum.typeB2 R ζ 1 1 =
      ((ζ ^ (-2 : ℤ) : Rˣ) : R) • (E CartanDatum.typeB2 R ζ 1 1 * K CartanDatum.typeB2 R ζ 0) := by
  have h := rootLusztig_K_mul_E CartanDatum.typeB2 R ζ 0 1 1
  have h1 : CartanDatum.typeB2.d 0 = 1 := rfl
  have h2 : CartanDatum.typeB2.cartan 0 1 = -2 := by decide
  rw [h1, h2, pow_one, pow_one] at h
  exact h

/-- In type `B₂`: `K_2 E_1 = ζ ^ (-2) E_1 K_2`, from `ζ_2 = ζ ^ 2` and `a_21 = -1`. -/
theorem rootLusztig_typeB2_K_one_mul_E_zero :
    K CartanDatum.typeB2 R ζ 1 * E CartanDatum.typeB2 R ζ 0 1 =
      ((ζ ^ (-2 : ℤ) : Rˣ) : R) • (E CartanDatum.typeB2 R ζ 0 1 * K CartanDatum.typeB2 R ζ 1) := by
  have h := rootLusztig_K_mul_E CartanDatum.typeB2 R ζ 1 0 1
  have h1 : CartanDatum.typeB2.d 1 = 2 := rfl
  have h2 : CartanDatum.typeB2.cartan 1 0 = -1 := by decide
  have h3 : ((ζ ^ 2) ^ (-1 : ℤ) : Rˣ) = ζ ^ (-2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num
  rw [h1, h2, pow_one, h3] at h
  exact h

/-- In type `B₂` the long simple root has `K_2 E_2 = ζ ^ 4 E_2 K_2`, from `ζ_2 = ζ ^ 2`. -/
theorem rootLusztig_typeB2_K_one_mul_E_one :
    K CartanDatum.typeB2 R ζ 1 * E CartanDatum.typeB2 R ζ 1 1 =
      (ζ : R) ^ 4 • (E CartanDatum.typeB2 R ζ 1 1 * K CartanDatum.typeB2 R ζ 1) := by
  have h := rootLusztig_K_mul_E CartanDatum.typeB2 R ζ 1 1 1
  have h1 : CartanDatum.typeB2.d 1 = 2 := rfl
  have h2 : CartanDatum.typeB2.cartan 1 1 = 2 := CartanDatum.typeB2.cartan_diag 1
  rw [h1, h2, pow_one, zpow_ofNat, ← pow_mul, Units.val_pow_eq_pow_val] at h
  exact h

end TypeB2

end QuantumGroup.CartanDatum.LusztigQuantumGroupSanity
