import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Modular
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.HopfLink
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Modular
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyNorm
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum

/-!
# The `SO(3)` category at odd level

For odd `k` the category `PSU(2)_k` is modular. Its simple objects are those of even weight up to
`k`, of dimension the weight of that colour at `q = exp (π i / (k + 2))`, and its dimension is the
inverse of the square of the normalising constant of the `SO(3)` state sum.

## Main definitions and results

* `Canon.Sl2Level.isModularCategory_integer_of_odd`
* `Canon.Sl2Level.integerClassEquiv`: the simple classes are the even weights.
* `Canon.Sl2Level.qdim_integerObj`, `Canon.Sl2Level.sphericalDim_integer_mul_eta_sq`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Finset

namespace Canon.Sl2Level

open LusztigSpecialisation
open CartanDatum (typeA)

variable {k : ℕ}

/-- The parameter at level `k` is `exp (π i / (k + 2))`. -/
theorem val_param (k : ℕ) : (param k : ℂ) = Complex.exp (Real.pi * Complex.I / (k + 2)) := by
  rw [param, NaturalModule.weightDenominator_A1, Units.val_pow_eq_pow_val, CartanDatum.levelRoot,
    Units.val_mk0, NaturalModule.weightDenominator_A1, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- Weights two and `x` have both `x + 2` and `x - 2` in their product when these are allowed. -/
theorem fusionVector_two_ne_zero {x c : ℕ} (hx : x ≤ k) (hc : c ≤ k)
    (h : c = x + 2 ∨ (c + 2 = x)) : fusionVector k 2 x c ≠ 0 := by
  rcases h with rfl | rfl <;>
  · simp only [fusionVector, stepVector]
    split_ifs <;> first | contradiction | omega

/-- The product of two simple objects does not depend on their order. -/
theorem fusionVector_comm (a b c : Fin (k + 1)) :
    fusionVector k a b c = fusionVector k b a c := by
  rw [← finrank_hom_tensor, ← finrank_hom_tensor,
    HomFinrank.finrank_hom_congr (Iso.refl _) (β_ (simpleObj k a) (simpleObj k b))]

/-- `PSU(2)_k` is modular at odd `k`. -/
theorem isModularCategory_integer_of_odd (hk : Odd k) :
    IsModularCategory ℂ (integer k).prop.FullSubcategory := by
  refine isModularCategory_integer fun a ha => ?_
  obtain ⟨m, rfl⟩ := hk
  have hm : (a : ℕ) ≤ m := by have := a.2; omega
  have ha : 0 < (a : ℕ) := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
  have h2 : 1 < (2 * m + 1) / 2 + 1 := by omega
  rcases Nat.lt_or_ge (a : ℕ) m with hlt | hge
  · refine ⟨⟨1, h2⟩, ⟨2 * a + 2, by omega⟩, ?_, ?_⟩
    · rw [fusionVector_comm]
      exact fusionVector_two_ne_zero (by simp [evenWeight]; omega) (by omega) (.inl rfl)
    · simp only [evenWeight]
      rintro ⟨t, ht⟩
      push_cast at ht
      have e : ((2 * m + 3 : ℕ) : ℤ) ∣ 2 * (a : ℕ) := ⟨-t, by push_cast; linarith⟩
      have := Int.le_of_dvd (by omega) e
      omega
  · refine ⟨⟨1, h2⟩, ⟨2 * a - 2, by omega⟩, ?_, ?_⟩
    · rw [fusionVector_comm]
      exact fusionVector_two_ne_zero (by simp [evenWeight]; omega) (by omega)
        (.inr (by simp [evenWeight]; omega))
    · simp only [evenWeight]
      rintro ⟨t, ht⟩
      rw [show (((2 * (a : ℕ) - 2 : ℕ)) : ℤ) = 2 * (a : ℕ) - 2 by omega] at ht
      push_cast at ht
      have e : ((2 * m + 3 : ℕ) : ℤ) ∣ 2 * (a : ℕ) + 2 := ⟨t, by push_cast; linarith⟩
      have := Int.le_of_dvd (by omega) e
      omega

/-- The classes of simple objects of `PSU(2)_k` are the even weights. -/
def integerClassEquiv (k : ℕ) :
    Fin (k / 2 + 1) ≃ SimpleClass (integer k).prop.FullSubcategory :=
  Equiv.ofBijective
    (fun b => @SimpleClass.mk _ _ _ (integerObj b) (isSplittingFamily_integerObj.simple b)) <| by
    have h := isSplittingFamily_integerObj (k := k)
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · by_contra hne
      have := h.simple a
      have := h.simple b
      obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 hab
      exact h.id_ne_zero a (by rw [← e.hom_inv_id, h.eq_zero a b hne e.hom, zero_comp])
    · obtain ⟨X, hX, rfl⟩ := c.mk_surjective
      obtain ⟨a, ⟨e⟩⟩ := h.exists_iso_of_simple X
      have := h.simple a
      exact ⟨a, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩

/-- The representative of an even weight is its simple object. -/
theorem rep_integerClassEquiv_iso (b : Fin (k / 2 + 1)) :
    Nonempty ((integerClassEquiv k b).rep ≅ integerObj b) := by
  have := isSplittingFamily_integerObj.simple b
  exact SimpleClass.rep_mk (integerObj b)

instance (k : ℕ) : HasScalarEnd_o ℂ (𝟙_ (Tilting k)) :=
  ⟨IsAdditiveSpherical.unit_bijective⟩

/-- The dimension of a Weyl module is a quantum integer. -/
theorem qdim_weyl (j : ℕ) (hj : j < k + 2) : qdim ℂ (weyl k j hj) = qNat (param k) (j + 1) := by
  have key : ∀ P : PivotalCategory (Tilting k), P = tiltingPivotal (param k) →
      letI := P
      qdim ℂ (weyl k j hj) = qNat (param k) (j + 1) := by
    rintro P rfl
    let _ := tiltingPivotal (param k)
    rw [qdim, ← catTrace_id, endScalar_eq_iff]
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext_ring ?_)))
    rw [← one_smul ℂ (𝟙 (weyl k j hj))]
    exact (catTrace_smul_id_weyl j _ (1 : ℂ)).trans
      ((one_mul (qNat (param k) (j + 1) : ℂ)).trans (mul_one (qNat (param k) (j + 1) : ℂ)).symm)
  exact key _ (pivotalCategory_eq k)

/-- The dimension of the simple object of weight `a`. -/
theorem qdim_simpleObj (a : Fin (k + 1)) : qdim ℂ (simpleObj k a) = qNat (param k) (a + 1) :=
  (NegligibleQuotient.qdim_functor_obj _).trans (qdim_weyl _ (Nat.lt_succ_of_lt a.2))

/-- The dimension of the simple object of weight `2 b` in `PSU(2)_k` is the weight of its colour
at `q = exp (π i / (k + 2))`. -/
theorem qdim_integerObj (b : Fin (k / 2 + 1)) :
    qdim ℂ (integerObj b) = colorWeight (param k) (2 * b) := by
  rw [qdim_fullSubcategory ℂ (integer k), colorWeight, qInt_natCast, pow_mul, neg_one_sq, one_pow,
    one_mul]
  exact qdim_simpleObj (k := k) ⟨2 * b, by omega⟩

/-- The dimension of a simple class of `PSU(2)_k`. -/
theorem qdim_rep_integerClassEquiv (b : Fin (k / 2 + 1)) :
    qdim ℂ (integerClassEquiv k b).rep = colorWeight (param k) (2 * b) := by
  rw [← qdim_integerObj, qdim_congr (rep_integerClassEquiv_iso b).some]

/-- The dimension of `PSU(2)_k` at odd `k` is `η'⁻²` for the normalising constant `η'` of the
`SO(3)` state sum at `r = k + 2`. -/
theorem sphericalDim_integer_mul_eta_sq (hk : Odd k) :
    haveI : Finite (SimpleClass (integer k).prop.FullSubcategory) :=
      Finite.of_equiv _ (integerClassEquiv k)
    sphericalDim ℂ (integer k).prop.FullSubcategory *
      so3TuraevViroEta (k + 2) (param k) ^ 2 = 1 := by
  have : Finite (SimpleClass (integer k).prop.FullSubcategory) :=
    Finite.of_equiv _ (integerClassEquiv k)
  rw [isSplittingFamily_integerObj.sphericalDim_eq]
  simp only [qdim_integerObj]
  obtain ⟨m, rfl⟩ := hk
  have hq : IsPrimitiveRoot ((param (2 * m + 1) : ℂ) ^ 2) (2 * m + 3) := by
    rw [← Units.val_pow_eq_pow_val, IsPrimitiveRoot.coe_units_iff]
    exact isPrimitiveRoot_levelParameter_sq (ℓ := 2 * m + 1 + 2) (Nat.succ_ne_zero _)
  have hd : (Complex.I * ((Real.sqrt ((2 * m + 3 : ℕ) : ℝ) : ℝ) : ℂ)) ^ 2 =
      -((2 * m + 3 : ℕ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  have hsum : (∑ b : Fin ((2 * m + 1) / 2 + 1), colorWeight (param (2 * m + 1)) (2 * b) ^ 2) =
      ∑ i ∈ range (m + 1), qInt (param (2 * m + 1)) ((2 * i + 1 : ℕ) : ℤ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range fun i => colorWeight (param (2 * m + 1)) (2 * i) ^ 2,
      show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    simp [colorWeight]
  rw [hsum, so3TuraevViroEta, div_pow, show 2 * m + 1 + 2 = 2 * m + 3 by omega, hd,
    mul_div_assoc', div_eq_one_iff_eq (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))), mul_comm]
  exact sq_mul_sum_odd_qInt_sq hq

end Canon.Sl2Level

end
