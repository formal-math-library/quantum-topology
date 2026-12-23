import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourNullSkein
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Thickening
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# Curves on state spaces are killed by the colour `r - 1`

At a primitive `4r`-th root of unity the operator of a simple closed curve is killed by `S_(r-1)`,
so polynomials with the same values at the loops round at most `r - 2` strands give the same
operator.

## Main results

* `Canon.BHMVPlanar.aeval_flatLift_colour_eq_zero`
* `Canon.BHMVPlanar.aeval_flatLift_congr`
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {K : Type*} [Field K] {A : Kˣ} {r g : ℕ}

/-- The operator of a curve is killed by `S_(r-1)`. -/
theorem aeval_flatLift_colour_eq_zero (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (γ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)) :
    aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar g)
      (SkeinAlgebra.mk (StandardCollar.orientation g) K A γ.flatLift))
        (Chebyshev.S K ((r : ℤ) - 1)) = 0 := by
  have hne : A ^ 4 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h)
    omega
  have hmem := QuantumRep.aeval_flatLift_mem_nullSkeinIdeal (o := StandardCollar.orientation g)
    (R := K) (A := A) (fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => hne (by
      have e : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
      rw [zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add] at e
      simpa using e))
    (show 1 ≤ r by omega) hA.pow_eq_one (fun x hx => (mul_eq_zero.1 hx).resolve_left hrr) γ
  have h := (QuantumRep.mem_nullSkeinIdeal _ _ _).1 hmem (StandardCollar.surface g) [g]
    (StandardCollar.collar g) (StandardCollar.isBoundaryCollar g) id contMDiff_id
    Function.injective_id (isOrientationPreserving_id _)
  rw [aeval_algHom_apply]
  exact (congrArg _ (SkeinAlgebra.map_id_apply _).symm).trans h

/-- Polynomials equal at the values of the loops give the same operator in a curve. -/
theorem aeval_flatLift_congr (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0)
    (γ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g)) {P Q : K[X]}
    (h : ∀ j < r - 1,
      P.eval (Skein.Encircling.loopEigen A j) = Q.eval (Skein.Encircling.loopEigen A j)) :
    aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar g)
        (SkeinAlgebra.mk (StandardCollar.orientation g) K A γ.flatLift)) P =
      aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar g)
        (SkeinAlgebra.mk (StandardCollar.orientation g) K A γ.flatLift)) Q :=
  sub_eq_zero.1 (by
    rw [← map_sub]
    exact Skein.aeval_eq_zero_of_eval_loopEigen hA (by omega) (fun j hj => by simp [h j hj])
      (aeval_flatLift_colour_eq_zero hA hr hrr γ))

end Canon.BHMVPlanar

end
