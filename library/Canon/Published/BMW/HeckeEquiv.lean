/-
The Hecke algebra as a quotient of the Birman–Murakami–Wenzl algebra.
-/
import Canon.Published.BMW.HeckeQuotient
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The Hecke algebra as a quotient of the Birman–Murakami–Wenzl algebra

The quotient of the Birman–Murakami–Wenzl algebra by the ideal of the cup–cap generators `e i` is
the Hecke algebra of type `A` with quadratic relation `T i * T i = z T i - 1`:
`Published.BMW.heckeEquiv` is the isomorphism that sends `T i` to the class of the crossing `g i`.
-/

namespace Published.BMW

variable {R : Type*} [CommRing R] (a z : Rˣ) (n : ℕ)

/-- The Hecke quotient map sends the crossing `g i` to the generator `T i`. -/
theorem toHecke_g {n : ℕ} (i : Fin (n - 1)) :
    toHecke a z n (BMWAlgebraB.g a z i) = HeckeAlgebraB.T _ _ i :=
  BMWAlgebraB.lift_g ..

/-- The Hecke quotient map sends the cup–cap generator `e i` to zero. -/
theorem toHecke_e {n : ℕ} (i : Fin (n - 1)) : toHecke a z n (BMWAlgebraB.e a z i) = 0 :=
  BMWAlgebraB.lift_e ..

/-- The cup–cap ideal is contained in the kernel of the Hecke quotient map. -/
theorem cupCapIdeal_le_ker : cupCapIdeal a z n ≤ TwoSidedIdeal.ker (toHecke a z n) :=
  TwoSidedIdeal.span_le.2 (Set.range_subset_iff.2 fun i =>
    (TwoSidedIdeal.mem_ker _).2 (toHecke_e a z i))

/-- In the quotient by the cup–cap ideal the class of `e i` is zero. -/
theorem mk_e {n : ℕ} (i : Fin (n - 1)) :
    (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.e a z i) = 0 :=
  Quotient.sound' (TwoSidedIdeal.subset_span (Set.mem_range_self i))

/-- The algebra map from the Hecke algebra with quadratic relation `T i * T i = z T i - 1` to the
quotient of the Birman–Murakami–Wenzl algebra by its cup–cap ideal that sends `T i` to the class of
`g i`. -/
def ofHecke : HeckeAlgebraB R (z : R) (-1) n →ₐ[R] (cupCapIdeal a z n).ringCon.Quotient :=
  HeckeAlgebraB.lift _ _ (fun i => (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.g a z i))
    (fun i => by
      rw [← map_mul, BMWAlgebraB.g_mul_g, map_sub, map_smul, map_add, map_smul, mk_e, map_one]
      simp [sub_eq_add_neg])
    (fun i j h => by simp only [← map_mul, BMWAlgebraB.g_braid a z i j h])
    (fun i j h => by simp only [← map_mul, BMWAlgebraB.g_comm a z i j h])

/-- The map `ofHecke` sends `T i` to the class of `g i`. -/
theorem ofHecke_T {n : ℕ} (i : Fin (n - 1)) :
    ofHecke a z n (HeckeAlgebraB.T _ _ i) =
      (cupCapIdeal a z n).ringCon.mkₐ R (BMWAlgebraB.g a z i) :=
  HeckeAlgebraB.lift_T ..

/-- The *Hecke algebra as a quotient of the Birman–Murakami–Wenzl algebra*: the isomorphism from the
Hecke algebra with quadratic relation `T i * T i = z T i - 1` to the quotient of the
Birman–Murakami–Wenzl algebra by its cup–cap ideal that sends `T i` to the class of `g i`.  The
inverse is induced by the Hecke quotient map.

See more: goodman-hauschild-affine-bmw p.16
See more: zinno-krammer-representation p.6
Convention: the algebra is in Birman and Wenzl's form, with `g i + (g i)⁻¹ = z (1 + e i)`, so the quadratic relation of the quotient is `g i * g i = z g i - 1`. -/
def heckeEquiv :
    HeckeAlgebraB R (z : R) (-1) n ≃ₐ[R] (cupCapIdeal a z n).ringCon.Quotient :=
  AlgEquiv.ofAlgHom (ofHecke a z n)
    ((cupCapIdeal a z n).ringCon.liftₐ (toHecke a z n)
      (TwoSidedIdeal.ringCon_le_iff.1 (cupCapIdeal_le_ker a z n)))
    (RingCon.Quotient.hom_extₐ <| BMWAlgebraB.algHom_ext a z
      (fun i => (congrArg (ofHecke a z n) (toHecke_g a z i)).trans (ofHecke_T a z i))
      (fun i => (congrArg (ofHecke a z n) (toHecke_e a z i)).trans
        ((map_zero _).trans (mk_e a z i).symm)))
    (HeckeAlgebraB.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, ofHecke_T]
      exact toHecke_g a z i)

end Published.BMW
