/-
Tests for O_q(SL_n) as a quotient of the quantum matrix algebra.
-/
import Canon.Published2.QuantumMatrix.Quotient

/-!
# Tests for `O_q(SL_n)` as a quotient of the quantum matrix algebra

The isomorphism on the classes of the generators and of any element, its inverse, and the kernel of
the map onto `O_q(SL_n)`.
-/

namespace Published2.QuantumMatrix.QuotientSanity

open QuantumGroup

universe u

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- Value. The isomorphism sends the class of a generator to the generator in the same place. -/
theorem quotientEquiv_mk_gen (i j : Fin n) :
    quotientEquiv R q n (RingCon.mkₐ R _ (FRTBialgebra.gen _ i j)) = OqSL.x i j :=
  toOqSL_gen R q n i j

/-- Value. The isomorphism on the class of any element is the map onto `O_q(SL_n)`. -/
theorem quotientEquiv_mk (a : OqM R q n) :
    quotientEquiv R q n (RingCon.mkₐ R _ a) = toOqSL R q n a :=
  rfl

/-- Value. The inverse of the isomorphism on a generator of `O_q(SL_n)`. -/
theorem quotientEquiv_symm_x (i j : Fin n) :
    (quotientEquiv R q n).symm (OqSL.x i j) = RingCon.mkₐ R _ (FRTBialgebra.gen _ i j) :=
  (quotientEquiv R q n).symm_apply_eq.2 (quotientEquiv_mk_gen i j).symm

/-- Property. The isomorphism is determined by its values on the classes of the generators. -/
theorem quotientEquiv_unique (e : (detIdeal R q n).ringCon.Quotient ≃ₐ[R] (OqSL R q n).1)
    (h : ∀ i j, e (RingCon.mkₐ R _ (FRTBialgebra.gen _ i j)) = OqSL.x i j) :
    e = quotientEquiv R q n := by
  have h' : (e : (detIdeal R q n).ringCon.Quotient →ₐ[R] (OqSL R q n).1) =
      (quotientEquiv R q n : (detIdeal R q n).ringCon.Quotient →ₐ[R] (OqSL R q n).1) := by
    refine RingCon.Quotient.hom_extₐ (FRTBialgebra.hom_ext fun i j => ?_)
    exact (h i j).trans (quotientEquiv_mk_gen i j).symm
  exact AlgEquiv.ext fun a => DFunLike.congr_fun h' a

/-- Property. The ideal of `det_q - 1` is the kernel of the map onto `O_q(SL_n)`. -/
theorem mem_detIdeal_iff (a : OqM R q n) : a ∈ detIdeal R q n ↔ toOqSL R q n a = 0 := by
  rw [← quotientEquiv_mk, map_eq_zero_iff _ (quotientEquiv R q n).injective, TwoSidedIdeal.mem_iff]
  exact Quotient.eq''.symm

end Published2.QuantumMatrix.QuotientSanity
