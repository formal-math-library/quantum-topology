import Canon.Lemmas.Links.QuantumGroup.PlusMinus
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published.QuantumGroup.PBWBasis
import Canon.QuantumGroup.CartanSlTwo

/-!
# Tests for the PBW basis

The members of the basis of `f` are the PBW monomials.  The isomorphism `x ↦ x⁺` at `v = q⁻¹`
carries it to a basis of the positive part of the quantum group, whose members are the monomials
`E^(c)`.  The basis is orthogonal for Lusztig's form, so the coefficient of a monomial is the form
with this monomial, divided by its norm.  For quantum `𝔰𝔩₂` the coefficient of the second divided
power in the square of the generator is `q + q⁻¹`.  The first two root vectors of the longest word
`0, 1, 0` of type `A₂` are `θ_0` and `θ_0 θ_1 - q θ_1 θ_0`.
-/

namespace Published.QuantumGroup.PBWBasisSanity

open _root_.QuantumGroup

section Properties

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {w : List I} (hw : C.IsLongestWord w)

/-- The members of the basis of `f` are the PBW monomials. -/
theorem pbwBasis_apply (c : Fin w.length → ℕ) : pbwBasis hC hw c = pbwMonomial hC hw.1 c :=
  Module.Basis.mk_apply _ _ c

/-- The isomorphism `x ↦ x⁺` at `v = q⁻¹` carries the basis to the basis of the monomials `E^(c)` of
the positive part of the quantum group. -/
theorem map_pbwBasis_apply (c : Fin w.length → ℕ) :
    ((pbwBasis hC hw).map
      (plusEquiv (Or.inr rfl) (RootDatum.rootLattice C)).toLinearEquiv c : Uq (RatFunc ℚ) _ _) =
        Uq.posDividedMonomial (RatFunc ℚ) (genericParameter ℚ)⁻¹ C w c := by
  rw [Module.Basis.map_apply, pbwBasis_apply]
  exact toUqPos_pbwMonomial hC hw.1 c

/-- The coefficient of a monomial is Lusztig's form with this monomial, divided by its norm. -/
theorem coord_pbwBasis (c : Fin w.length → ℕ) (x : LusztigAlgebraB C) :
    (pbwBasis hC hw).coord c x = LusztigAlgebraB.form C (pbwMonomial hC hw.1 c) x /
      LusztigAlgebraB.form C (pbwMonomial hC hw.1 c) (pbwMonomial hC hw.1 c) := by
  have h : (pbwBasis hC hw).coord c =
      (LusztigAlgebraB.form C (pbwMonomial hC hw.1 c) (pbwMonomial hC hw.1 c))⁻¹ •
        LusztigAlgebraB.form C (pbwMonomial hC hw.1 c) := by
    refine (pbwBasis hC hw).ext fun c' => ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      LinearMap.smul_apply, pbwBasis_apply, smul_eq_mul]
    by_cases hc : c = c'
    · rw [if_pos hc.symm, ← hc, inv_mul_cancel₀ (form_pbwMonomial_self_ne_zero hC hw.1 c)]
    · rw [if_neg (Ne.symm hc), form_pbwMonomial hC hw.1 c c', if_neg hc, mul_zero]
  rw [h, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]

end Properties

section SlTwo

/-- The Cartan datum of `𝔰𝔩₂` is of finite type. -/
theorem isFiniteType_slTwo : CartanDatum.slTwo.IsFiniteType :=
  CartanDatum.isFiniteType_fin_one _

/-- The word of one letter is the longest word of `𝔰𝔩₂`. -/
theorem isLongestWord_slTwo : CartanDatum.slTwo.IsLongestWord [0] :=
  CartanDatum.isLongestWord_typeA_one

/-- For `𝔰𝔩₂` the members of the basis of `f` are the divided powers of `θ`. -/
theorem pbwBasis_slTwo (n : ℕ) : pbwBasis isFiniteType_slTwo isLongestWord_slTwo ![n] =
    dividedPowerB (genericParameter ℚ) (LusztigAlgebraB.theta _ 0) n := by
  have hd : CartanDatum.slTwo.d 0 = 1 := rfl
  have hθ : LusztigAlgebraB.toUqPos CartanDatum.slTwo (LusztigAlgebraB.theta _ 0) = _ :=
    LusztigAlgebraB.toUq_theta isFiniteType_slTwo 0
  rw [pbwBasis_apply]
  refine ((eq_pbwMonomial_iff _ _ _ _).mpr ?_).symm
  rw [map_dividedPower, hθ, ← dividedPower_inv]
  simp [Uq.posDividedMonomial, Uq.posRootVector, rootVectorE, hd]

/-- For `𝔰𝔩₂` the coefficient of the second divided power of `θ` in `θ ^ 2` is `q + q⁻¹`. -/
theorem coord_pbwBasis_slTwo : (pbwBasis isFiniteType_slTwo isLongestWord_slTwo).coord ![2]
    (LusztigAlgebraB.theta _ 0 ^ 2) = RatFunc.X + (RatFunc.X : RatFunc ℚ)⁻¹ := by
  have h2 : qFactorial (genericParameter ℚ) 2 = RatFunc.X + (RatFunc.X : RatFunc ℚ)⁻¹ := by
    simp [qFactorial_two]
  have h3 : qFactorial (genericParameter ℚ) 2 ≠ 0 :=
    qFactorial_ne_zero _ ratFuncX_zpow_eq_one 2
  have h : LusztigAlgebraB.theta CartanDatum.slTwo 0 ^ 2 = qFactorial (genericParameter ℚ) 2 •
      pbwBasis isFiniteType_slTwo isLongestWord_slTwo ![2] := by
    rw [pbwBasis_slTwo, dividedPowerB, smul_smul, Ring.mul_inverse_cancel _ h3.isUnit, one_smul]
  rw [h, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, h2]

end SlTwo

/-- For the longest word `0, 1, 0` of type `A₂`, the members of the basis of `f` with the exponents
`1, 0, 0` and `0, 1, 0` are `θ_0` and `θ_0 θ_1 - q θ_1 θ_0`. -/
theorem pbwBasis_typeA2 :
    pbwBasis (CartanDatum.isFiniteType_typeA 2) CartanDatum.isLongestWord_typeA_two ![1, 0, 0] =
      LusztigAlgebraB.theta _ 0 ∧
    pbwBasis (CartanDatum.isFiniteType_typeA 2) CartanDatum.isLongestWord_typeA_two ![0, 1, 0] =
      LusztigAlgebraB.theta _ 0 * LusztigAlgebraB.theta _ 1 -
        (RatFunc.X : RatFunc ℚ) • (LusztigAlgebraB.theta _ 1 * LusztigAlgebraB.theta _ 0) := by
  have hθ : ∀ i, LusztigAlgebraB.toUqPos (CartanDatum.typeA 2) (LusztigAlgebraB.theta _ i) = _ :=
    LusztigAlgebraB.toUq_theta (CartanDatum.isFiniteType_typeA 2)
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := rfl
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  refine ⟨(pbwBasis_apply _ _ _).trans ((eq_pbwMonomial_iff _ _ _ _).mpr ?_).symm,
    (pbwBasis_apply _ _ _).trans ((eq_pbwMonomial_iff _ _ _ _).mpr ?_).symm⟩
  · rw [hθ]
    simp [Uq.posDividedMonomial, Uq.posRootVector, rootVectorE, dividedPowerB, qFactorial, qInt]
  · rw [map_sub, map_smul, map_mul, map_mul, hθ, hθ]
    simp [Uq.posDividedMonomial, Uq.posRootVector, rootVectorE, braidSubst, dividedPowerB, h01, hd,
      qFactorial, Finset.sum_range_succ, qInt, sub_eq_add_neg]

end Published.QuantumGroup.PBWBasisSanity
