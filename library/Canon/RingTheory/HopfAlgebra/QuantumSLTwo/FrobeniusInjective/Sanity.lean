import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.FrobeniusInjective
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace QuantumSLTwoFrobeniusInjectiveSanity

open QuantumSLTwo

variable {k : Type*} [CommRing k]

section Skew

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

/-- `y x = s x y` gives `yⁿ x = sⁿ x yⁿ`. -/
theorem skew_pow_mul {x y : R} {s : K} (h : y * x = s • (x * y)) (n : ℕ) :
    y ^ n * x = s ^ n • (x * y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      pow_succ', mul_comm s, mul_assoc]

/-- `y x = s x y` gives `yᵐ xⁿ = s^{mn} xⁿ yᵐ`. -/
theorem skew_pow_mul_pow {x y : R} {s : K} (h : y * x = s • (x * y)) (m n : ℕ) :
    y ^ m * x ^ n = s ^ (m * n) • (x ^ n * y ^ m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, skew_pow_mul h, mul_smul_comm,
      smul_smul, ← mul_assoc, ← pow_succ, ← pow_add, mul_add, mul_one]

/-- The relations of `O_q[SL₂]` at a primitive cube root of unity force the cubes of the
generators to satisfy the determinant relations of `O_1[SL₂]`: with `x = bc`, `a x = q x a` and
`ad = 1 + q⁻¹ x` give `a³d³ = (1 + q x)(1 + x)(1 + q² x) = 1 + x³ = 1 + b³c³`, likewise `d³a³`. -/
theorem cube_relations {a b c d : R} {q q' : K} (hq : q * q' = 1) (h3 : 1 + q + q ^ 2 = 0)
    (rba : b * a = q • (a * b)) (rca : c * a = q • (a * c)) (rdb : d * b = q • (b * d))
    (rdc : d * c = q • (c * d)) (rcb : c * b = b * c) (rad : a * d = 1 + q' • (b * c))
    (rda : d * a = 1 + q • (b * c)) :
    a ^ 3 * d ^ 3 = 1 + b ^ 3 * c ^ 3 ∧ d ^ 3 * a ^ 3 = 1 + b ^ 3 * c ^ 3 := by
  have q3 : q ^ 3 = 1 := by linear_combination (q - 1) * h3
  have hq' : q' = q ^ 2 := by linear_combination (-q') * q3 + q ^ 2 * hq
  set x := b * c with hx
  have hbc : b ^ 3 * c ^ 3 = x ^ 3 := ((Commute.mul_pow rcb.symm) 3).symm
  have hxa : a * x = q • (x * a) := by
    have : x * a = q ^ 2 • (a * x) := by
      rw [hx, mul_assoc, rca, mul_smul_comm, ← mul_assoc, rba, smul_mul_assoc, smul_smul,
        mul_assoc, pow_two]
    rw [this, smul_smul, ← pow_succ', q3, one_smul]
  have hdx : d * x = q ^ 2 • (x * d) := by
    rw [hx, ← mul_assoc, rdb, smul_mul_assoc, mul_assoc, rdc, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_two]
  have stepA (n : ℕ) :
      a ^ (n + 1) * d ^ (n + 1) = (1 + (q' * q ^ n) • x) * (a ^ n * d ^ n) := by
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a, rad, add_mul, one_mul, smul_mul_assoc,
      mul_add, mul_smul_comm, ← mul_assoc, skew_pow_mul hxa, smul_mul_assoc, smul_smul,
      add_mul, one_mul, smul_mul_assoc, mul_assoc]
  have stepD (n : ℕ) : d ^ (n + 1) * a ^ (n + 1) =
      (1 + (q * (q ^ 2) ^ n) • x) * (d ^ n * a ^ n) := by
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc d, rda, add_mul, one_mul, smul_mul_assoc,
      mul_add, mul_smul_comm, ← mul_assoc, skew_pow_mul hdx, smul_mul_assoc, smul_smul,
      add_mul, one_mul, smul_mul_assoc, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [stepA 2, stepA 1, stepA 0, hbc]
    simp only [pow_zero, mul_one, add_mul, mul_add, one_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add, ← mul_assoc, pow_succ, hq']
    match_scalars <;>
      first
      | ring1
      | linear_combination (q ^ 6 + q ^ 3 + 1) * q3
      | linear_combination q ^ 2 * h3 | linear_combination -q ^ 2 * h3
      | linear_combination q ^ 5 * h3
  · rw [stepD 2, stepD 1, stepD 0, hbc]
    simp only [pow_zero, mul_one, add_mul, mul_add, one_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_add, ← mul_assoc, pow_succ]
    match_scalars <;>
      first
      | ring1
      | linear_combination (q ^ 6 + q ^ 3 + 1) * q3
      | linear_combination q ^ 2 * h3 | linear_combination -q ^ 2 * h3
      | linear_combination q ^ 5 * h3 | linear_combination -q ^ 5 * h3
      | linear_combination q * (1 - q + q ^ 2) * h3
      | linear_combination -q * (1 - q + q ^ 2) * h3
      | linear_combination q ^ 4 * (1 - q + q ^ 2) * h3

end Skew

/-- The quantum Frobenius `α_{ij} ↦ α_{ij}³` at any `q` with `1 + q + q² = 0`. -/
def cubeFrobenius (q : kˣ) (h3 : 1 + (q : k) + (q : k) ^ 2 = 0) : Frobenius k q 3 where
  toAlgHom := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => gen ij.1 ij.2 ^ 3, by
    have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
    have q9 : (q : k) ^ (3 * 3) = 1 := by
      rw [pow_mul, show (q : k) ^ 3 = 1 by linear_combination ((q : k) - 1) * h3, one_pow]
    have rel {x y : FreeAlgebra k (Fin 2 × Fin 2)} (h : Rel k q x y) :
        RingQuot.mkAlgHom k (Rel k q) x = RingQuot.mkAlgHom k (Rel k q) y :=
      RingQuot.mkAlgHom_rel k h
    have rba := rel Rel.ba; have rca := rel Rel.ca; have rdb := rel Rel.db
    have rdc := rel Rel.dc; have rcb := rel Rel.cb; have rad := rel Rel.ad
    have rda := rel Rel.da
    simp only [map_mul, map_smul, map_add, map_one] at rba rca rdb rdc rcb rad rda
    obtain ⟨hA, hD⟩ := cube_relations hq h3 rba rca rdb rdc rcb rad rda
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Units.val_one,
        inv_one, one_smul, hA, hD]
    · rw [skew_pow_mul_pow rba, q9, one_smul]
    · rw [skew_pow_mul_pow rca, q9, one_smul]
    · rw [skew_pow_mul_pow rdb, q9, one_smul]
    · rw [skew_pow_mul_pow rdc, q9, one_smul]
    · rw [skew_pow_mul_pow (s := (1 : k)) (by rw [one_smul, rcb]), one_pow, one_smul]⟩
  map_gen _ _ :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The primitive cube root of unity `ω = e^{2πi/3}` as a unit of `ℂ`. -/
def omegaThree : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

/-- `ω = e^{2πi/3}` is a root of `1 + X + X²`. -/
theorem one_add_omegaThree_add_sq : 1 + (omegaThree : ℂ) + (omegaThree : ℂ) ^ 2 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simpa [omegaThree, Finset.sum_range_succ, add_assoc] using h

/-- The quantum Frobenius `Fr(α_{ij}) = α_{ij}³` over `ℂ` at `q = ω = e^{2πi/3}`. -/
def cubeFrobeniusOmega : Frobenius ℂ omegaThree 3 :=
  cubeFrobenius omegaThree one_add_omegaThree_add_sq

/-- The identity of `O[SL₂]` over `ℤ` as a Frobenius morphism with `q = 1`, `N = 1`. -/
def idFrobeniusInt : Frobenius ℤ 1 1 where
  toAlgHom := AlgHom.id ℤ _
  map_gen _ _ := (pow_one _).symm

/-- The central Frobenius `Fr(α_{ij}) = α_{ij}³` over `ℂ` at the primitive cube root of unity
`q = ω = e^{2πi/3}`, `N = 3`: the source's Frobenius morphism at `N = 3`.
See more: karuo-korinman-semi-weight, Definition 8.3(3).
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
def centralFrobeniusOmega : CentralFrobenius ℂ omegaThree 3 where
  toFrobenius := cubeFrobeniusOmega
  isPrimitiveRoot := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  odd := ⟨1, rfl⟩

/-- The degenerate central Frobenius: `q = 1`, `N = 1`, the identity of `O[SL₂]` over `ℤ`.
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
def centralFrobeniusIntId : CentralFrobenius ℤ 1 1 where
  toFrobenius := idFrobeniusInt
  isPrimitiveRoot := by rw [Units.val_one]; exact IsPrimitiveRoot.one
  odd := odd_one

/-- The source's ⸤embedding⸥ at `ω`, `N = 3`: `Fr : O[SL₂] → O_ω[SL₂]` is injective.
See more: karuo-korinman-semi-weight, Definition 8.3(3).
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem centralFrobeniusOmega_injective :
    Function.Injective centralFrobeniusOmega.toAlgHom :=
  centralFrobeniusOmega.toAlgHom_injective

/-- The source's ⸤embedding⸥ at the degenerate case `q = 1`, `N = 1` over `ℤ`.
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem centralFrobeniusIntId_injective :
    Function.Injective centralFrobeniusIntId.toAlgHom :=
  centralFrobeniusIntId.toAlgHom_injective

/-- The same at `ω` through the theorem on every Frobenius morphism with `0 < N`, with no
condition on `q`.
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem cubeFrobeniusOmega_injective : Function.Injective cubeFrobeniusOmega.toAlgHom :=
  cubeFrobeniusOmega.toAlgHom_injective (by norm_num)

/-- At `ω` the kernel of `Fr` is zero: `Fr(x) = 0` only for `x = 0`.
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem centralFrobeniusOmega_eq_zero_iff (x : QuantumSLTwo ℂ 1) :
    centralFrobeniusOmega.toAlgHom x = 0 ↔ x = 0 :=
  ⟨fun h => centralFrobeniusOmega_injective (h.trans (map_zero _).symm),
    fun h => h ▸ map_zero _⟩

/-- Separation: at `ω` the embedding is not the identity on generators, `Fr(a) = a³ ≠ a` (the
normal monomials `a³` and `a` are linearly independent), while at `q = 1`, `N = 1` it is.
Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem centralFrobeniusOmega_gen_ne :
    centralFrobeniusOmega.toAlgHom (gen 0 0) ≠ gen 0 0 ∧
      centralFrobeniusIntId.toAlgHom (gen 0 0) = gen 0 0 := by
  refine ⟨?_, by rw [centralFrobeniusIntId.map_gen, pow_one]⟩
  rw [centralFrobeniusOmega.map_gen]
  intro h
  have h3 : QuantumSLTwoBasis.monomial ℂ omegaThree (.inl (3, 0, 0)) =
      QuantumSLTwoBasis.monomial ℂ omegaThree (.inl (1, 0, 0)) := by
    simpa [QuantumSLTwoBasis.monomial] using h
  have := (QuantumSLTwoBasis.linearIndependent (k := ℂ) omegaThree).injective h3
  simp at this

/-- Catalogue: qt-con-frobenius-morphism-quantum-groups. -/
theorem centralFrobenius_commute_of_build {q : kˣ} {N : ℕ} (F : CentralFrobenius k q N)
    (x : QuantumSLTwo k 1) (y : QuantumSLTwo k q) : Commute (F.toAlgHom x) y :=
  QuantumSLTwoBasis.frobeniusCentral N (IsPrimitiveRoot.coe_units_iff.1 F.isPrimitiveRoot) F.odd
    F.toFrobenius x y

end QuantumSLTwoFrobeniusInjectiveSanity
