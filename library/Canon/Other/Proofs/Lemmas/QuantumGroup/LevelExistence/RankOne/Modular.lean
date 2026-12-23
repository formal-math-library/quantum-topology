import Canon.Other.Proofs.Category.Modular.Bundled
import Canon.Other.Proofs.Category.Ribbon.Subcategory
import Canon.Other.Proofs.Lemmas.Category.Modular.TwistCriterion
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tables
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Twist

/-!
# Non-degeneracy of `SU(2)_k` and `PSU(2)_k` from twists

By the balancing equation the simple objects of weights `a` and `b` do not centralise each other
when some weight `c` occurs in their product with `θ c ≠ θ a * θ b`. This is checked on weights,
and gives the modularity of `SU(2)_k` for `k = 1, 2, 4` and of `PSU(2)_k` for `k = 3, 5, 7, 9`.

## Main results

* `Canon.Sl2Level.not_centralizes_simpleObj`.
* `Canon.Sl2Level.isModularCategory`, `Canon.Sl2Level.isModularCategory_integer`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.Sl2Level

variable {k : ℕ}

/-- The simple objects have scalar endomorphisms. -/
instance hasScalarEnd_simpleObj (a : Fin (k + 1)) : HasScalarEnd_o ℂ (simpleObj k a) :=
  HasScalarEnd_o.of_finrank ℂ ((isSplittingFamily k).finrank_end_eq_one a)

/-- The twist scalar of the simple object of weight `a`. -/
theorem twistScalar_simpleObj (a : Fin (k + 1)) :
    twistScalar ℂ (simpleObj k a) = twistValue k a :=
  endScalar_eq_iff.2 (twist_simpleObj a)

/-- The simple object of weight zero is the unit. -/
theorem simpleObj_zero_iso_unit (k : ℕ) : Nonempty (simpleObj k 0 ≅ 𝟙_ (Sl2Level k)) :=
  ⟨(proj k).mapIso (ObjectProperty.isoMk _
    (LusztigSpecialisation.rankOneWeylZeroIso (param k)))⟩

/-- The twists of weights `a` and `b` multiply to that of `c` only if `4 (k + 2)` divides
`a (a + 2) + b (b + 2) - c (c + 2)`. -/
theorem dvd_of_twistValue_eq {a b c : ℕ} (h : twistValue k c = twistValue k a * twistValue k b) :
    (4 * ((k : ℤ) + 2)) ∣ a * (a + 2) + b * (b + 2) - c * (c + 2) := by
  rw [twistValue, twistValue, twistValue, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, ?_⟩
  have hk : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  field_simp at hn
  have key : ((a : ℂ) * (a + 2) + b * (b + 2) - c * (c + 2)) = 4 * (k + 2) * (-n) := by
    linear_combination -hn
  exact_mod_cast key

/-- Weights `a` and `b` whose product contains a weight with the wrong twist do not centralise
each other. -/
theorem not_centralizes_simpleObj (a b c : Fin (k + 1)) (hc : fusionVector k a b c ≠ 0)
    (ht : ¬ (4 * ((k : ℤ) + 2)) ∣
      ((a : ℕ) : ℤ) * ((a : ℕ) + 2) + (b : ℕ) * ((b : ℕ) + 2) - (c : ℕ) * ((c : ℕ) + 2)) :
    ¬ Centralizes (simpleObj k a) (simpleObj k b) := fun h => by
  obtain ⟨f, hf⟩ : ∃ f : simpleObj k c ⟶ simpleObj k a ⊗ simpleObj k b, f ≠ 0 := by
    by_contra! h0
    rw [← finrank_hom_tensor, Nat.cast_ne_zero] at hc
    exact hc ((finrank_zero_iff_forall_zero (K := ℂ)).2 h0)
  have e := twistScalar_eq_of_centralizes ℂ h hf
  rw [twistScalar_simpleObj, twistScalar_simpleObj, twistScalar_simpleObj] at e
  exact ht (dvd_of_twistValue_eq e)

/-- `SU(2)_k` is modular when every positive weight has such a partner. -/
theorem isModularCategory (h : ∀ a : Fin (k + 1), a ≠ 0 → ∃ b c : Fin (k + 1),
    fusionVector k a b c ≠ 0 ∧ ¬ (4 * ((k : ℤ) + 2)) ∣
      ((a : ℕ) : ℤ) * ((a : ℕ) + 2) + (b : ℕ) * ((b : ℕ) + 2) - (c : ℕ) * ((c : ℕ) + 2)) :
    IsModularCategory ℂ (Sl2Level k) :=
  isModularCategory_of_not_muegerCentre ℂ fun X _ hX hm => by
    obtain ⟨a, ⟨e⟩⟩ := (isSplittingFamily k).exists_iso_of_simple X
    obtain ⟨b, c, hc, ht⟩ := h a fun h0 =>
      hX ⟨e ≪≫ eqToIso (congrArg (simpleObj k) h0) ≪≫ (simpleObj_zero_iso_unit k).some⟩
    exact not_centralizes_simpleObj a b c hc ht
      (Centralizes.of_iso_left e (hm (simpleObj k b) trivial))

/-- The weight `2 b` as an index of the simple objects. -/
def evenWeight (b : Fin (k / 2 + 1)) : Fin (k + 1) := ⟨2 * b, by omega⟩

/-- The object of weight zero of `PSU(2)_k` is the unit. -/
theorem integerObj_zero_iso_unit (k : ℕ) :
    Nonempty (integerObj (0 : Fin (k / 2 + 1)) ≅ 𝟙_ (integer k).prop.FullSubcategory) :=
  ⟨(integer k).prop.isoMk (simpleObj_zero_iso_unit k).some⟩

/-- `PSU(2)_k` is modular when every positive even weight has such an even partner. -/
theorem isModularCategory_integer (h : ∀ a : Fin (k / 2 + 1), a ≠ 0 →
    ∃ (b : Fin (k / 2 + 1)) (c : Fin (k + 1)),
    fusionVector k (evenWeight a) (evenWeight b) c ≠ 0 ∧ ¬ (4 * ((k : ℤ) + 2)) ∣
      ((evenWeight a : ℕ) : ℤ) * ((evenWeight a : ℕ) + 2) +
        (evenWeight b : ℕ) * ((evenWeight b : ℕ) + 2) - (c : ℕ) * ((c : ℕ) + 2)) :
    IsModularCategory ℂ (integer k).prop.FullSubcategory :=
  isModularCategory_of_not_muegerCentre ℂ fun X _ hX hm => by
    obtain ⟨a, ⟨e⟩⟩ := isSplittingFamily_integerObj.exists_iso_of_simple X
    obtain ⟨b, c, hc, ht⟩ := h a fun h0 =>
      hX ⟨e ≪≫ eqToIso (congrArg integerObj h0) ≪≫ (integerObj_zero_iso_unit k).some⟩
    exact not_centralizes_simpleObj (evenWeight a) (evenWeight b) c hc ht
      ((centralizes_fullSubcategory_iff (integerObj a) (integerObj b)).1
        (Centralizes.of_iso_left e (hm (integerObj b) trivial)))

end Canon.Sl2Level

end
