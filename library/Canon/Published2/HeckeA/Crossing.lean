import Canon.Braid.Positive
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Hecke.Basic

/-!
# Crossings in the Hecke algebra of type A

Let `s` be a unit of a commutative ring and `q = s ^ 2`.  The Hecke algebra `H_q(n)` has generators
`T i` with `T i ^ 2 = (q - 1) T i + q`.  In the skein algebra of braids the positive crossing `σ i`
satisfies `x⁻¹ σ - x σ⁻¹ = s - s⁻¹`, where the unit `x` records the framing; the two algebras are
isomorphic, and `σ i` corresponds to the multiple `x s⁻¹ T i` of the generator.

## Main definitions

* `Published2.HeckeA.crossing s x i`: the unit `x s⁻¹ T i` of the Hecke algebra.
* `Published2.HeckeA.crossingHom s x n`: the homomorphism from the braid group on `n` strands to the
  units of the Hecke algebra that sends each Artin generator to the crossing.
* `Published2.HeckeA.fullTwist s x n`: the image of the full twist of all strands.
-/

namespace Published2.HeckeA

variable {R : Type*} [CommRing R]

private theorem quadratic (s : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (↑s⁻¹ * ↑s⁻¹ : R) • (HeckeAlgebraB.T ((s : R) ^ 2 - 1) ((s : R) ^ 2) i *
        HeckeAlgebraB.T ((s : R) ^ 2 - 1) ((s : R) ^ 2) i) =
      (1 - ↑s⁻¹ * ↑s⁻¹ : R) • HeckeAlgebraB.T ((s : R) ^ 2 - 1) ((s : R) ^ 2) i + 1 := by
  have h : (↑s⁻¹ * ↑s⁻¹ : R) * (s : R) ^ 2 = 1 := by
    rw [sq, mul_mul_mul_comm, Units.inv_mul, one_mul]
  rw [HeckeAlgebraB.T_mul_self, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, smul_smul, h,
    one_smul, mul_sub, h, mul_one]

/-- The positive crossing of the strands `i` and `i + 1` in the Hecke algebra `H_q(n)`, `q = s ^ 2`,
over a commutative ring: the unit `σ = x s⁻¹ T i`, with inverse `x⁻¹ (s⁻¹ T i - (s - s⁻¹))`, so that
`x⁻¹ σ - x σ⁻¹ = s - s⁻¹`.  For `x = 1` it is the normalised generator `s⁻¹ T i`.

See more: aiston-morton-idempotents-hecke p.5
Convention: strands and generators are numbered from 0. -/
def crossing (s x : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n)ˣ where
  val := (x * ↑s⁻¹ : R) • HeckeAlgebraB.T _ _ i
  inv := (↑x⁻¹ : R) • ((↑s⁻¹ : R) • HeckeAlgebraB.T _ _ i - ((s : R) - ↑s⁻¹) • 1)
  val_inv := by
    have h := quadratic s i
    have hx : (x * ↑s⁻¹ : R) * ↑x⁻¹ = ↑s⁻¹ := by rw [mul_right_comm, Units.mul_inv, one_mul]
    rw [smul_mul_smul_comm, hx, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, smul_sub, smul_smul,
      smul_smul, h, mul_sub, Units.inv_mul]
    abel
  inv_val := by
    have h := quadratic s i
    have hx : (↑x⁻¹ : R) * (x * ↑s⁻¹ : R) = ↑s⁻¹ := Units.inv_mul_cancel_left x _
    rw [smul_mul_smul_comm, hx, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, smul_sub,
      smul_smul, smul_smul, h, mul_sub, Units.inv_mul]
    abel

/-- The homomorphism from the braid group on `n` strands to the units of the Hecke algebra `H_q(n)`,
`q = s ^ 2`, that sends every Artin generator `σ i` to the positive crossing `x s⁻¹ T i`.

See more: aiston-morton-idempotents-hecke p.5
Convention: for `x = 1` the generators go to the normalised generators `s⁻¹ T i`. -/
def crossingHom (s x : Rˣ) (n : ℕ) :
    Braid.BraidGroup n →* (HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n)ˣ :=
  Braid.BraidGroup.lift (crossing s x)
    (fun i j h => Units.ext <| by
      simp only [Units.val_mul, crossing, smul_mul_smul_comm, HeckeAlgebraB.T_comm _ _ i j h])
    (fun i j h => Units.ext <| by
      simp only [Units.val_mul, crossing, smul_mul_smul_comm, HeckeAlgebraB.T_braid _ _ i j h.symm])

/-- The full twist of all `n` strands in the Hecke algebra `H_q(n)`, `q = s ^ 2`: the image of the
square of the Garside element, that is of the braid `(σ_{n-1} ⋯ σ_1) ^ n`.

See more: birman-brendle-braids-survey p.57
Convention: the twist with the blackboard framing, in which every crossing is `x s⁻¹ T i`. -/
def fullTwist (s x : Rˣ) (n : ℕ) : (HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n)ˣ :=
  crossingHom s x n (Braid.garside n ^ 2)

end Published2.HeckeA
