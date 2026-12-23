/-
Tests for the Hecke algebra as a quotient of the Birman–Murakami–Wenzl algebra.
-/
import Canon.Published.BMW.HeckeEquiv
import Canon.Lemmas.Hecke.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for the Hecke algebra as a quotient of the Birman–Murakami–Wenzl algebra

* The isomorphism sends `T i` to the class of `g i`, and its inverse sends the class of `x` to the
  image of `x` under the Hecke quotient map.
* The quotient has rank `n !`, and the class of `g i` satisfies the quadratic relation.
* The class of `g i` is not the class of its inverse.
-/

namespace Published.BMW

namespace HeckeEquivSanity

open Module

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- Value. The isomorphism sends `T i` to the class of `g i`. -/
theorem heckeEquiv_T (i : Fin (n - 1)) :
    heckeEquiv a z n (HeckeAlgebraB.T (z : R) (-1) i) =
      (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.g a z i) :=
  ofHecke_T a z i

/-- Property. The inverse of the isomorphism is induced by the Hecke quotient map. -/
theorem heckeEquiv_symm_mk (x : BMWAlgebraB R a z n) :
    (heckeEquiv a z n).symm ((cupCapIdeal a z n).ringCon.mkₐ R x) = toHecke a z n x :=
  rfl

/-- Value. The quotient by the cup–cap ideal has rank `n !`. -/
theorem finrank_quotient [Nontrivial R] :
    finrank R (cupCapIdeal a z n).ringCon.Quotient = n.factorial := by
  rw [← (heckeEquiv a z n).toLinearEquiv.finrank_eq, HeckeAlgebraB.finrank_eq_factorial]

/-- Property. In the quotient the class of `g i` satisfies the quadratic relation
`g * g = z g - 1`. -/
theorem mk_g_mul_mk_g (i : Fin (n - 1)) :
    (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.g a z i) *
        (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.g a z i) =
      (z : R) • (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.g a z i) - 1 := by
  rw [← heckeEquiv_T, ← map_mul, HeckeAlgebraB.T_mul_self, map_add, map_smul, AlgEquiv.commutes,
    map_neg, map_one, sub_eq_add_neg]

/-- Property. In the quotient the class of `g i` is not the class of its inverse. -/
theorem mk_g_ne_mk_g_inv [Nontrivial R] (i : Fin (n - 1)) :
    (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.g a z i) ≠
      (cupCapIdeal a z n).ringCon.mkₐ R ↑(BMWAlgebraB.g a z i)⁻¹ := by
  intro h
  have h1 := congrArg (heckeEquiv a z n).symm h
  rw [heckeEquiv_symm_mk, heckeEquiv_symm_mk] at h1
  have h2 : HeckeAlgebraB.T (z : R) (-1) i * HeckeAlgebraB.T (z : R) (-1) i = 1 := by
    nth_rw 2 [← toHecke_g a z i]
    rw [h1, ← toHecke_g a z i, ← map_mul, Units.mul_inv, map_one]
  let f : HeckeAlgebraB R (z : R) (-1) n →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
    HeckeAlgebraB.lift _ _ (fun _ => !![0, -1; 1, (z : R)])
      (fun _ => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have h3 := congrFun (congrFun (congrArg f h2) 0) 1
  rw [map_mul, HeckeAlgebraB.lift_T, map_one] at h3
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h3

end HeckeEquivSanity

end Published.BMW
