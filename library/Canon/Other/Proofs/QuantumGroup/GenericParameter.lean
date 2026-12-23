import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The generic parameter

The field `ℚ(q)` is Mathlib's `RatFunc ℚ`. This file fixes its element `q` as a unit, the bar
automorphism `q ↦ q⁻¹` and the subring `ℤ[q, q⁻¹]`.
-/

noncomputable section

open Polynomial

namespace Canon

/-- The indeterminate `q` of `ℚ(q)`, as a unit.

-/
def qVar : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

@[simp] lemma coe_qVar : (qVar : RatFunc ℚ) = RatFunc.X := rfl

/-- Substitution of `q⁻¹` for the variable of a rational polynomial, as a ring homomorphism. -/
def evalInv : ℚ[X] →+* RatFunc ℚ := eval₂RingHom RatFunc.C (RatFunc.X)⁻¹

lemma evalInv_injective : Function.Injective evalInv := by
  let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  have h : Transcendental ℚ (RatFunc.X : RatFunc ℚ)⁻¹ := fun h =>
    RatFunc.transcendental_X (IsAlgebraic.inv_iff.1 h)
  have e : evalInv = (aeval (RatFunc.X : RatFunc ℚ)⁻¹).toRingHom :=
    Polynomial.ringHom_ext' (RingHom.ext_rat _ _) (by simp [evalInv])
  rw [e]
  exact transcendental_iff_injective.1 h

/-- Substitution of `q⁻¹` for `q` in a rational function, as a ring homomorphism. -/
def barHom : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom evalInv
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ evalInv_injective)

lemma barHom_C (c : ℚ) : barHom (RatFunc.C c) = RatFunc.C c := by
  rw [barHom, RatFunc.liftRingHom_C]
  simp [evalInv]

lemma barHom_X : barHom RatFunc.X = (RatFunc.X)⁻¹ := by
  rw [barHom, RatFunc.liftRingHom_X]
  simp [evalInv]

lemma barHom_barHom (x : RatFunc ℚ) : barHom (barHom x) = x := by
  have h : (barHom.comp barHom).comp (algebraMap ℚ[X] (RatFunc ℚ)) = algebraMap ℚ[X] _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [RatFunc.algebraMap_C]
    · simp [RatFunc.algebraMap_X, barHom_X]
  induction x using RatFunc.induction_on with
  | f p r _ =>
    rw [map_div₀, map_div₀]
    exact congrArg₂ (· / ·) (RingHom.congr_fun h p) (RingHom.congr_fun h r)

/-- The bar automorphism of `ℚ(q)`: the field automorphism that sends `q` to `q⁻¹`.

-/
def barQ : RatFunc ℚ ≃+* RatFunc ℚ :=
  RingEquiv.ofRingHom barHom barHom (RingHom.ext barHom_barHom) (RingHom.ext barHom_barHom)

@[simp] lemma barQ_barQ (x : RatFunc ℚ) : barQ (barQ x) = x := barHom_barHom x

@[simp] lemma barQ_X : barQ RatFunc.X = (RatFunc.X)⁻¹ := barHom_X

@[simp] lemma barQ_C (c : ℚ) : barQ (RatFunc.C c) = RatFunc.C c := barHom_C c

@[simp] lemma barQ_qVar_zpow (n : ℤ) :
    barQ ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = ((qVar ^ (-n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  simp [Units.val_zpow_eq_zpow_val]

/-- The ring map `ℤ[q, q⁻¹] → ℚ(q)` of Laurent polynomials into rational functions. -/
def integralLaurentHom : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar

@[simp] lemma integralLaurentHom_T (n : ℤ) :
    integralLaurentHom (LaurentPolynomial.T n) = ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
  LaurentPolynomial.eval₂_T _ _ n

lemma integralLaurentHom_injective : Function.Injective integralLaurentHom := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have hz : Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (qVar : RatFunc ℚ) p = 0 := by
    rw [← LaurentPolynomial.eval₂_toLaurent, hp]
    simp [integralLaurentHom] at hf ⊢
    simp [hf]
  have hq : algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) = 0 := by
    have e : (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
        Polynomial.eval₂RingHom (Int.castRingHom (RatFunc ℚ)) (qVar : RatFunc ℚ) :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
    exact (RingHom.congr_fun e p).trans hz
  have h0 : p = 0 :=
    (Polynomial.map_eq_zero_iff (Int.castRingHom ℚ).injective_int).1
      (RatFunc.algebraMap_injective ℚ (by rw [hq, map_zero]))
  rw [h0, map_zero] at hp
  exact ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero).1 hp.symm

lemma qVar_zpow_injective : Function.Injective fun n : ℤ => qVar ^ n := by
  intro m n h
  have h' := integralLaurentHom_injective (a₁ := LaurentPolynomial.T m)
    (a₂ := LaurentPolynomial.T n)
    (by rw [integralLaurentHom_T, integralLaurentHom_T]; exact congrArg Units.val h)
  exact (AddMonoidAlgebra.single_left_inj one_ne_zero).1 h'

/-- The subring `ℤ[q, q⁻¹]` of `ℚ(q)`.

-/
def integralLaurent : Subring (RatFunc ℚ) := integralLaurentHom.range

lemma qVar_zpow_mem_integralLaurent (n : ℤ) :
    ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ integralLaurent :=
  ⟨LaurentPolynomial.T n, integralLaurentHom_T n⟩

end Canon
