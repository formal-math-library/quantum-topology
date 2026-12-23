/-
Tests of the Frobenius homomorphism of the Chekhov–Fock algebra.
-/
import Canon.Skein.ChekhovFock.Frobenius
import Canon.Lemmas.Skein.ChekhovFock

/-!
# Tests of the Frobenius homomorphism of the Chekhov–Fock algebra

* Values: the monomial with exponent `k` goes to the monomial with exponent `N • k`; the
  generator of an edge and its inverse go to their `N`-th powers.
* The property of the source: with finitely many edges the Frobenius homomorphism is the only
  algebra map sending the generator of every edge to its `N`-th power.
* Why the parameter of the source algebra is `ω ^ N ^ 2`: the `N`-th powers of the generators
  satisfy the relations of the generators for that parameter.
* Special cases: `N = 1` fixes the monomials, `N = 0` sends every generator to `1`, `N = 2` is
  `Skein.ChekhovFock.squareHom`; for `N ≥ 1` the map is injective.
* What fails: for `N = 2` no generator goes to the generator of the same edge.
-/

namespace Skein

namespace ChekhovFock

namespace FrobeniusSanity

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] (ω : Rˣ) (side : F → Fin 3 → E)

/-! ### Values -/

/-- The Frobenius homomorphism sends the monomial with exponent `k` to the monomial with
exponent `N • k`. -/
theorem frobenius_monomial (N : ℕ) (k : E → ℤ) :
    frobenius ω side N (monomial (R := R) (ω ^ N ^ 2) side k) = monomial ω side (N • k) := by
  rw [monomial_eq_e, monomial_eq_e]
  exact QuantumTorus.lift_e _ _ _ k

/-- The Frobenius homomorphism sends the generator `Z i` of an edge to the `N`-th power
`Z i ^ N` of the generator of the same edge. -/
theorem frobenius_gen [DecidableEq E] (N : ℕ) (i : E) :
    frobenius ω side N (gen (R := R) (ω ^ N ^ 2) side i) =
      (gen ω side i : ChekhovFock R ω side) ^ N := by
  have h : N • (Pi.single i 1 : E → ℤ) = Pi.single i (N : ℤ) := by
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
  rw [coe_gen, frobenius_monomial, h, ← coe_gen_zpow, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The Frobenius homomorphism sends the inverse of the generator of an edge to the `N`-th power
of the inverse of the generator of the same edge. -/
theorem frobenius_gen_inv [DecidableEq E] (N : ℕ) (i : E) :
    frobenius ω side N (((gen (R := R) (ω ^ N ^ 2) side i)⁻¹ : (ChekhovFock R (ω ^ N ^ 2) side)ˣ) :
        ChekhovFock R (ω ^ N ^ 2) side) =
      (((gen ω side i)⁻¹ : (ChekhovFock R ω side)ˣ) : ChekhovFock R ω side) ^ N := by
  have h : N • (Pi.single i (-1) : E → ℤ) = Pi.single i (-(N : ℤ)) := by
    rw [← Pi.single_smul, nsmul_eq_mul, mul_neg, mul_one]
  rw [coe_gen_inv, frobenius_monomial, h, ← coe_gen_zpow, ← Units.val_pow_eq_pow_val, inv_pow,
    ← zpow_natCast, ← zpow_neg]

/-! ### Uniqueness -/

/-- With finitely many edges, an algebra map sending the generator of every edge to its `N`-th
power is the Frobenius homomorphism. -/
theorem eq_frobenius_of_gen [DecidableEq E] [Finite E] (N : ℕ)
    (φ : ChekhovFock R (ω ^ N ^ 2) side →ₐ[R] ChekhovFock R ω side)
    (h : ∀ i, φ (gen (ω ^ N ^ 2) side i) = (gen ω side i : ChekhovFock R ω side) ^ N) :
    φ = frobenius ω side N :=
  algHom_ext_gen _ side fun i => (h i).trans (frobenius_gen ω side N i).symm

/-- The statement of the source: with finitely many edges there is exactly one algebra map from
the Chekhov–Fock algebra with parameter `ω ^ N ^ 2` to the one with parameter `ω` sending the
generator of every edge to the `N`-th power of the generator of the same edge, and it is the
Frobenius homomorphism. -/
theorem existsUnique_frobenius [DecidableEq E] [Finite E] (N : ℕ) :
    (∀ i, frobenius ω side N (gen (R := R) (ω ^ N ^ 2) side i) =
        (gen ω side i : ChekhovFock R ω side) ^ N) ∧
      ∃! φ : ChekhovFock R (ω ^ N ^ 2) side →ₐ[R] ChekhovFock R ω side,
        ∀ i, φ (gen (ω ^ N ^ 2) side i) = (gen ω side i : ChekhovFock R ω side) ^ N :=
  ⟨frobenius_gen ω side N, frobenius ω side N, frobenius_gen ω side N,
    fun φ h => eq_frobenius_of_gen ω side N φ h⟩

/-! ### The parameter `ω ^ N ^ 2` -/

/-- The images `Z i ^ N` of the generators under the Frobenius homomorphism satisfy the
relations of the generators of the algebra with parameter `ι = ω ^ N ^ 2`:
`Z i ^ N * Z j ^ N = ι ^ (2 * σ i j) • (Z j ^ N * Z i ^ N)`. -/
theorem gen_pow_mul_gen_pow [DecidableEq E] (N : ℕ) (i j : E) :
    frobenius ω side N (gen (R := R) (ω ^ N ^ 2) side i) *
        frobenius ω side N (gen (R := R) (ω ^ N ^ 2) side j) =
      (((ω ^ N ^ 2) ^ (2 * Surface.edgeForm side (Pi.single i 1) (Pi.single j 1)) : Rˣ) : R) •
        ((gen ω side j : ChekhovFock R ω side) ^ N * (gen ω side i : ChekhovFock R ω side) ^ N) := by
  rw [← map_mul, gen_mul_gen, map_smul, map_mul, frobenius_gen, frobenius_gen]

/-! ### Special cases -/

/-- For `N = 1` the Frobenius homomorphism fixes the exponent of every monomial. -/
theorem frobenius_one_monomial (k : E → ℤ) :
    frobenius ω side 1 (monomial (R := R) (ω ^ 1 ^ 2) side k) = monomial ω side k := by
  rw [frobenius_monomial, one_smul]

/-- For `N = 0`, which the source excludes, every generator goes to `1`. -/
theorem frobenius_zero_gen [DecidableEq E] (i : E) :
    frobenius ω side 0 (gen (R := R) (ω ^ 0 ^ 2) side i) = 1 := by
  rw [frobenius_gen, pow_zero]

/-- For `N = 2` the Frobenius homomorphism is the embedding `Skein.ChekhovFock.squareHom` of the
algebra with parameter `ω ^ 4`. -/
theorem frobenius_two : frobenius (R := R) ω side 2 = squareHom ω side :=
  rfl

/-- For `N ≥ 1` the Frobenius homomorphism is injective. -/
theorem frobenius_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (frobenius (R := R) ω side N) :=
  QuantumTorus.injective_of_forall_e (frobenius (R := R) ω side N).toLinearMap (fun k => N • k)
    (fun k l h => by
      funext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, nsmul_eq_mul] at hi
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hN.ne') hi)
    (fun k => QuantumTorus.lift_e _ _ _ k)

/-! ### What fails -/

/-- The Frobenius homomorphism is not the map sending every generator to the generator of the
same edge: over a nontrivial ring, for `N = 2` the image `Z i ^ 2` of `Z i` is not `Z i`. -/
theorem frobenius_two_gen_ne [Nontrivial R] [DecidableEq E] (i : E) :
    frobenius ω side 2 (gen (R := R) (ω ^ 2 ^ 2) side i) ≠ gen ω side i := by
  intro h
  rw [coe_gen, frobenius_monomial, coe_gen] at h
  have h' := congrFun (monomial_injective ω side h) i
  simp at h'

end FrobeniusSanity

end ChekhovFock

end Skein

/-! ### A value on a real triangulation -/

namespace Skein

namespace ChekhovFock

namespace FrobeniusSanity

/-- **The once-punctured torus.**  In the ideal triangulation of the once-punctured torus, two
triangles with the side `l` of each on the edge `l`, every two edges bound two corners.  The
images of the generators of two consecutive edges under the Frobenius homomorphism, their `N`-th
powers, satisfy `F(Z (k + 1)) * F(Z k) = ω ^ (4 * N ^ 2) • (Z k ^ N * Z (k + 1) ^ N)`: the
relation of the generators for the parameter `ι = ω ^ N ^ 2`, on a triangulation where the
pairing of the two edges is not zero. -/
theorem frobenius_torus_gen_mul_gen {R : Type*} [CommRing R] (ω : Rˣ) (N : ℕ) (k : Fin 3) :
    frobenius ω (fun (_ : Fin 2) (l : Fin 3) => l) N
          (gen (R := R) (ω ^ N ^ 2) (fun (_ : Fin 2) (l : Fin 3) => l) (k + 1)) *
        frobenius ω (fun (_ : Fin 2) (l : Fin 3) => l) N
          (gen (R := R) (ω ^ N ^ 2) (fun (_ : Fin 2) (l : Fin 3) => l) k) =
      ((ω ^ (4 * N ^ 2) : Rˣ) : R) •
        ((gen ω (fun (_ : Fin 2) (l : Fin 3) => l) k :
            ChekhovFock R ω (fun (_ : Fin 2) (l : Fin 3) => l)) ^ N *
          (gen ω (fun (_ : Fin 2) (l : Fin 3) => l) (k + 1) :
            ChekhovFock R ω (fun (_ : Fin 2) (l : Fin 3) => l)) ^ N) := by
  have h : Surface.edgeForm (fun (_ : Fin 2) (l : Fin 3) => l) (Pi.single (k + 1) 1)
      (Pi.single k 1) = 2 := by
    rw [Surface.edgeForm_apply]
    fin_cases k <;> decide
  have hω : (ω ^ N ^ 2) ^ (2 * 2 : ℤ) = ω ^ (4 * N ^ 2) := by
    rw [show (2 * 2 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_mul, mul_comm]
  rw [gen_pow_mul_gen_pow, h, hω]

end FrobeniusSanity

end ChekhovFock

end Skein
