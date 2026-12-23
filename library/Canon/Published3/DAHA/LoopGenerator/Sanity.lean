/-
Tests of the generators of the genus two spherical DAHA.
-/
import Canon.DAHA.GenusTwo.Operators.Sanity
import Canon.Published3.DAHA.LoopGenerator

/-!
# Tests for the generators of the genus two spherical DAHA
-/

noncomputable section

open GenusTwoDAHA GenusTwoDAHA.OperatorTests

namespace Published3.GenusTwoDAHA

namespace LoopGeneratorTests

variable {K : Type*} [Field K] (u w : Kˣ)

/-- The unit polynomial, as a symmetric polynomial. -/
def unit : symmetricPolynomials K := ⟨1, one_mem_symmetricPolynomials⟩

/-- The sum `X k + (X k)⁻¹`, as a symmetric polynomial. -/
def sumInv (k : Fin 3) : symmetricPolynomials K := ⟨X k + (X k)⁻¹, add_inv_mem_symmetricPolynomials k⟩

/-- The generator acts on symmetric polynomials as the knot operator of the loop. -/
theorem loopGenerator_apply (l : Loop) (h : symmetricPolynomials K) :
    ((loopGenerator u w l : Module.End K (symmetricPolynomials K)) h : RatFun K) =
      knotOperator u w l h :=
  rfl

/-- The six generators generate the genus two spherical DAHA. -/
theorem adjoin_range_loopGenerator :
    Algebra.adjoin K (Set.range (loopGenerator u w)) = ⊤ := by
  have h : Set.range (loopGenerator u w) = ((↑) : sphericalDAHA u w → _) ⁻¹'
      {f | ∃ l : Loop, IsRestriction f (knotOperator u w l)} := by
    ext a
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l, fun _ => rfl⟩
    · rintro ⟨l, hl⟩
      exact ⟨l, Subtype.ext (LinearMap.ext fun h => Subtype.ext (hl h).symm)⟩
  rw [h]
  exact Algebra.adjoin_adjoin_coe_preimage

/-- The generator of `B_{ij}` sends `1` to `x_{ij} + x_{ij}⁻¹`. -/
theorem loopGenerator_B_one (k : Fin 3) {o : symmetricPolynomials K} (ho : (o : RatFun K) = 1) :
    ((loopGenerator u w (.B k) : Module.End K (symmetricPolynomials K)) o : RatFun K) =
      X k + (X k)⁻¹ := by
  rw [loopGenerator_apply, ho, knotOperator_B, mul_one]

theorem loopGenerator_B_unit (k : Fin 3) :
    (loopGenerator u w (.B k) : Module.End K (symmetricPolynomials K)) unit = sumInv k :=
  Subtype.ext (loopGenerator_B_one u w k rfl)

/-- The generator of an `A` loop multiplies `1` by `t^{1/2} + t^{-1/2}`. -/
theorem loopGenerator_A_unit (k : Fin 3) :
    (loopGenerator u w (.A k) : Module.End K (symmetricPolynomials K)) unit =
      ((w : K) ^ 2 + ((w : K) ^ 2)⁻¹) • unit :=
  Subtype.ext (by
    simp only [loopGenerator_apply, unit, knotOperator_A_one, Submodule.coe_smul, Algebra.smul_def,
      mul_one])

/-- The generator of `A_1` multiplies `x_{12} + x_{12}⁻¹` by
`q^{1/2} t^{1/2} + q^{-1/2} t^{-1/2}`. -/
theorem loopGenerator_A_sumInv :
    (loopGenerator u w (.A 0) : Module.End K (symmetricPolynomials K)) (sumInv 2) =
      ((u : K) ^ 2 * (w : K) ^ 2 + ((u : K) ^ 2 * (w : K) ^ 2)⁻¹) • sumInv 2 :=
  Subtype.ext (by
    simpa only [loopGenerator_apply, sumInv, Submodule.coe_smul, Algebra.smul_def, zero_add] using
      (knotOperator_A_eigen_each u w 0).2.1)

/-- The generators of disjoint loops `B_{ij}`, `B_{kl}` and `A_k`, `B_{ij}` commute. -/
theorem commute_loopGenerator (i k : Fin 3) :
    Commute (loopGenerator u w (.B i)) (loopGenerator u w (.B k)) ∧
      Commute (loopGenerator u w (.A k)) (loopGenerator u w (.B k)) :=
  ⟨Subtype.ext (LinearMap.ext fun h => Subtype.ext
      (mul_left_comm (X i + (X i)⁻¹) (X k + (X k)⁻¹) (h : RatFun K))),
    Subtype.ext (LinearMap.ext fun h => Subtype.ext ((isKnotOperator_A u w k).comm h))⟩

/-- The cubic relation between the generators of an `A` loop and a `B` loop that cross once, with
`s = q^{1/2}`. -/
theorem loopGenerator_cubic (k : Fin 3) :
    loopGenerator u w (.A k) * loopGenerator u w (.B (k + 1)) * loopGenerator u w (.B (k + 1)) -
        ((u : K) ^ 2 + ((u : K) ^ 2)⁻¹) • (loopGenerator u w (.B (k + 1)) *
          loopGenerator u w (.A k) * loopGenerator u w (.B (k + 1))) +
        loopGenerator u w (.B (k + 1)) * loopGenerator u w (.B (k + 1)) *
          loopGenerator u w (.A k) +
      ((u : K) ^ 2 - ((u : K) ^ 2)⁻¹) ^ 2 • loopGenerator u w (.A k) = 0 :=
  Subtype.ext (LinearMap.ext fun h => Subtype.ext ((isKnotOperator_A u w k).serre₂ h))

theorem sumInv_ne_zero (k : Fin 3) : (sumInv k : symmetricPolynomials K) ≠ 0 := fun e => by
  have e' : (X k + (X k)⁻¹ : RatFun K) = 0 := congrArg Subtype.val e
  have hx := X_ne_zero (K := K) k
  field_simp at e'
  have h : (MvPolynomial.X k : MvPolynomial (Fin 3) K) ^ 2 + 1 = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) (by simpa [X] using e')
  simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) h

/-- The generators of the two loops `A_1` and `B_{12}`, which cross once, do not commute at
`q = 16`, `t = 81`. -/
theorem not_commute_loopGenerator :
    ¬ Commute (loopGenerator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 3 three_ne_zero) (.A 0))
      (loopGenerator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 3 three_ne_zero) (.B 2)) := by
  intro h
  have h' := LinearMap.congr_fun (congrArg Subtype.val h.eq) unit
  simp only [MulMemClass.coe_mul, Module.End.mul_apply, loopGenerator_B_unit,
    loopGenerator_A_unit, map_smul, loopGenerator_A_sumInv] at h'
  have h'' := smul_left_injective ℚ (sumInv_ne_zero 2) h'
  norm_num at h''

end LoopGeneratorTests

end Published3.GenusTwoDAHA

end
