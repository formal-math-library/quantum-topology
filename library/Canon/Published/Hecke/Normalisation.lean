/-
The isomorphism between the two normalisations of the Hecke algebra of type A.
-/
import Canon.Hecke.Tower
import Mathlib.Tactic.LinearCombination

/-!
# The two normalisations of the Hecke algebra of type `A`

The quadratic relation of the Hecke algebra is written either `(T - v ^ 2) (T + 1) = 0` or, more
symmetrically, `(H - v) (H + v⁻¹) = 0`. The two algebras are isomorphic: the generators differ by the
factor `v`.

* `Published.Hecke.scaleHom` is the map of Hecke algebras that multiplies every generator by a
  scalar.
* `Published.Hecke.normalisationEquiv` is the isomorphism `H i ↦ v⁻¹ T i`.
-/

noncomputable section

open HeckeAlgebraB

namespace Published.Hecke

variable {R : Type*} [CommRing R]

/-- The map from the Hecke algebra with quadratic relation `x ^ 2 = a x + b` to the one with the
relation `x ^ 2 = a' x + b'` that sends every generator to `c` times the generator with the same
index, for parameters with `a = c a'` and `b = c ^ 2 b'`. -/
def scaleHom {a b a' b' : R} (c : R) (ha : a = c * a') (hb : b = c ^ 2 * b') (n : ℕ) :
    HeckeAlgebraB R a b n →ₐ[R] HeckeAlgebraB R a' b' n :=
  lift a b (fun i => c • T a' b' i)
    (fun i => by
      rw [smul_mul_smul_comm, T_mul_self, ha, hb, smul_add, smul_smul, smul_smul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 2 <;> ring)
    (fun i j h => by
      simp only [smul_mul_assoc, mul_smul_comm, T_braid a' b' _ _ h])
    (fun i j h => by
      simp only [smul_mul_assoc, mul_smul_comm, T_comm a' b' _ _ h])

/-- The *change of normalisation* of the Hecke algebra of type `A` on `n` strands, for an
invertible parameter `v`: the isomorphism from the algebra with generators `H i` and quadratic
relation `(H i - v) (H i + v⁻¹) = 0`, that is `H i ^ 2 = (v - v⁻¹) H i + 1`, to the algebra with
generators `T i` and quadratic relation `(T i - v ^ 2) (T i + 1) = 0`, that is
`T i ^ 2 = (v ^ 2 - 1) T i + v ^ 2`, with `H i ↦ v⁻¹ T i`.

See more: aiston-morton-idempotents-hecke p.5
See more: elias-williamson-soergel-calculus p.14
See more: lusztig-hecke-unequal-parameters p.22
Convention: `v` is the parameter of the relation `(H - v) (H + v⁻¹) = 0`, the inverse of the one with `H = v T` and `T ^ 2 = (v ^ (-2) - 1) T + v ^ (-2)`. -/
def normalisationEquiv (v : Rˣ) (n : ℕ) :
    HeckeAlgebraB R ((v : R) - ↑v⁻¹) 1 n ≃ₐ[R]
      HeckeAlgebraB R ((v : R) ^ 2 - 1) ((v : R) ^ 2) n :=
  AlgEquiv.ofAlgHom
    (scaleHom (↑v⁻¹ : R) (by linear_combination (-v : R) * v.inv_mul)
      (by linear_combination (-1 - (v : R) * ↑v⁻¹) * v.inv_mul) n)
    (scaleHom (v : R) (by linear_combination v.mul_inv) (mul_one _).symm n)
    (algHom_ext _ _ fun i => by simp [scaleHom, lift_T, smul_smul])
    (algHom_ext _ _ fun i => by simp [scaleHom, lift_T, smul_smul])

end Published.Hecke
