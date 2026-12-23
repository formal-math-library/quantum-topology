/-
Tests of the universal property of the algebra presented by the quantum Serre relations.
-/
import Mathlib.Data.Matrix.Basis
import Canon.Published3.QuantumGroup.SerreHalfLift
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.RationalLaurent

/-!
# The universal property of the negative half, tested

The lifted map takes its prescribed values on the generators and is the only such map; the
generators `E i` and `F i` of the quantum group lift to injective maps; for the type `A₂` matrix
units above the diagonal lift, and a pair of opposite matrix units does not.
-/

namespace Published3.SerreHalfSanity

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B]

/-- The lifted map sends the generator `θ_i` to the prescribed element. -/
theorem lift_theta (g : {g : I → B // ∀ i j, i ≠ j →
    qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (g i) (g j) = 0}) (i : I) :
    SerreHalf.lift C g (Export.SerreHalf.theta C i) = g.1 i :=
  congrFun (congrArg Subtype.val ((SerreHalf.lift C).left_inv g)) i

/-- An algebra map with the prescribed values on the generators is the lifted map. -/
theorem eq_lift (g : {g : I → B // ∀ i j, i ≠ j →
    qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (g i) (g j) = 0})
    (f : Export.SerreHalf C →ₐ[RatFunc ℚ] B) (hf : ∀ i, f (Export.SerreHalf.theta C i) = g.1 i) :
    f = SerreHalf.lift C g := by
  refine ((SerreHalf.lift C).apply_symm_apply f).symm.trans (congrArg _ (Subtype.ext ?_))
  exact funext hf

/-- The family that belongs to an algebra map consists of the images of the generators. -/
theorem lift_symm_apply (f : Export.SerreHalf C →ₐ[RatFunc ℚ] B) (i : I) :
    ((SerreHalf.lift C).symm f).1 i = f (Export.SerreHalf.theta C i) := by
  rw [← lift_theta C, Equiv.apply_symm_apply]

/-- The lifted map after the quotient map of the free algebra evaluates noncommutative polynomials
at the prescribed elements. -/
theorem lift_mk (g : {g : I → B // ∀ i j, i ≠ j →
    qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (g i) (g j) = 0})
    (x : FreeAlgebra (RatFunc ℚ) I) :
    SerreHalf.lift C g (Export.SerreHalf.mk C x) = FreeAlgebra.lift (RatFunc ℚ) g.1 x := by
  have h : (SerreHalf.lift C g).comp (Export.SerreHalf.mk C) = FreeAlgebra.lift (RatFunc ℚ) g.1 :=
    FreeAlgebra.hom_ext <| funext fun i =>
      (lift_theta C g i).trans (FreeAlgebra.lift_ι_apply g.1 i).symm
  exact DFunLike.congr_fun h x

/-- The generators `E i` of the quantum group lift to an injective algebra map `θ_i ↦ E i`. -/
theorem lift_E {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) :
    Function.Injective (SerreHalf.lift C ⟨Uq.E (RatFunc ℚ) (genericParameter ℚ) R,
      fun _ _ hij => Uq.qSerre_E hij⟩) := by
  have h := eq_lift C ⟨Uq.E (RatFunc ℚ) (genericParameter ℚ) R, fun _ _ hij => Uq.qSerre_E hij⟩
    (Uq.serreToE (RatFunc ℚ) (genericParameter ℚ) R)
    (Uq.serreToE_serreGen (RatFunc ℚ) (genericParameter ℚ) R)
  exact h ▸ Uq.serreToE_injective _ _ R

/-- The generators `F i` of the quantum group lift to an injective algebra map `θ_i ↦ F i`. -/
theorem lift_F {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) :
    Function.Injective (SerreHalf.lift C ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) R,
      fun _ _ hij => Uq.qSerre_F hij⟩) := by
  have h := eq_lift C ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) R, fun _ _ hij => Uq.qSerre_F hij⟩
    (Uq.serreToF (RatFunc ℚ) (genericParameter ℚ) R)
    (Uq.serreToF_serreGen (RatFunc ℚ) (genericParameter ℚ) R)
  exact h ▸ Uq.serreToF_injective _ _ R

/-- In type `A₂` the matrix units `e₀₁` and `e₁₂` lift to an algebra map, which sends `θ₀ θ₁` to
`e₀₂` and `θ₁ θ₀` to zero. -/
theorem exists_lift_matrixUnits :
    ∃ g : {g : Fin 2 → Matrix (Fin 3) (Fin 3) (RatFunc ℚ) // ∀ i j, i ≠ j →
        qSerre (RatFunc ℚ) (genericParameter ℚ ^ (CartanDatum.typeA 2).d i)
          ((CartanDatum.typeA 2).serreExp i j) (g i) (g j) = 0},
      g.1 0 = Matrix.single 0 1 1 ∧ g.1 1 = Matrix.single 1 2 1 ∧
      SerreHalf.lift (CartanDatum.typeA 2) g (Export.SerreHalf.theta (CartanDatum.typeA 2) 0 *
        Export.SerreHalf.theta (CartanDatum.typeA 2) 1) = Matrix.single 0 2 1 ∧
      SerreHalf.lift (CartanDatum.typeA 2) g (Export.SerreHalf.theta (CartanDatum.typeA 2) 1 *
        Export.SerreHalf.theta (CartanDatum.typeA 2) 0) = 0 := by
  have hg : ∀ i j : Fin 2, i ≠ j → qSerre (RatFunc ℚ)
      (genericParameter ℚ ^ (CartanDatum.typeA 2).d i) ((CartanDatum.typeA 2).serreExp i j)
      (Matrix.single i.castSucc i.succ (1 : RatFunc ℚ))
      (Matrix.single j.castSucc j.succ (1 : RatFunc ℚ)) = 0 := by
    intro i j hij
    have hn : (CartanDatum.typeA 2).serreExp i j = 2 := by
      revert i j
      decide
    rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [pow_two]
  refine ⟨⟨fun i => Matrix.single i.castSucc i.succ 1, hg⟩, rfl, rfl, ?_, ?_⟩
  · rw [map_mul, lift_theta, lift_theta]
    simp
  · rw [map_mul, lift_theta, lift_theta]
    simp

/-- In type `A₂` no algebra map sends `θ₀` and `θ₁` to the opposite matrix units `e₀₁` and `e₁₀`,
which break the quantum Serre relations. -/
theorem not_exists_opposite_matrixUnits :
    ¬ ∃ f : Export.SerreHalf (CartanDatum.typeA 2) →ₐ[RatFunc ℚ]
        Matrix (Fin 2) (Fin 2) (RatFunc ℚ),
      f (Export.SerreHalf.theta (CartanDatum.typeA 2) 0) = Matrix.single 0 1 1 ∧
      f (Export.SerreHalf.theta (CartanDatum.typeA 2) 1) = Matrix.single 1 0 1 := by
  rintro ⟨f, h0, h1⟩
  have h := ((SerreHalf.lift (CartanDatum.typeA 2)).symm f).2 0 1 (by decide)
  rw [lift_symm_apply, lift_symm_apply, h0, h1] at h
  have hn : (CartanDatum.typeA 2).serreExp 0 1 = 2 := by decide
  rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have h' := congrFun (congrFun h 0) 1
  have hd : (CartanDatum.typeA 2).d 0 = 1 := by decide
  simp only [Fin.isValue, hd, pow_one, pow_two] at h'
  simp [qBinomial_one_right] at h'
  exact qInt_ne_zero (genericParameter ℚ) (genericParameter_zpow_eq_one ℚ) two_ne_zero h'

end Published3.SerreHalfSanity
