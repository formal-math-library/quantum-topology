import Canon.CategoryTheory.Bicategory.Linear.Localization
import Canon.CategoryTheory.Bicategory.Linear.Localization.Sanity

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.LocalizationSanity

attribute [local instance] CategoryTheory.LocalizationSanity.natAddMonoidal

namespace QT.Witnesses.CategoryTheory.Bicategory.Linear.Localization

/-- The object `∗` of the `ℤ`-linearization `ℤA` of the one-object 2-category
`A = (ℕ, ≤, +)`; its 2-arrows are `ℤ`-linear combinations of the inequalities `m ≤ n`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.2. -/
def natLinearizationStar : Bicategory.Linearization ℤ NatTwoCat :=
  ⟨MonoidalSingleObj.star ℕ⟩

/-- In `ℤA` the basis 2-arrow `0 ⇒ 1` is non-zero, and so is its double: the hom-categories of
`ℤA` are genuinely `ℤ`-linear, not the 2-arrows of `A`. -/
theorem natLinearization_two_smul_ne_zero :
    (2 : ℤ) • (Free.embedding ℤ (MonoidalSingleObj.star ℕ ⟶ MonoidalSingleObj.star ℕ)).map
      (natTwoCell zero_le_one) ≠ 0 := by
  intro h
  have := congrArg (fun f : (natCell 0 ⟶ natCell 1) →₀ ℤ => f (natTwoCell zero_le_one)) h
  change ((2 : ℤ) • Finsupp.single (natTwoCell zero_le_one) (1 : ℤ) :
    (natCell 0 ⟶ natCell 1) →₀ ℤ) (natTwoCell zero_le_one) = 0 at this
  rw [Finsupp.smul_apply, Finsupp.single_eq_same] at this
  norm_num at this

/-- The object `∗` of the localization `A[S⁻¹]` of `A = (ℕ, ≤, +)` at the single
non-invertible 2-arrow `S = {0 ⇒ 1}`.
See more: Rouquier, 2-Kac–Moody algebras, §2.2.3. -/
def natLocalizationStar : Bicategory.Localization zeroToOneSet :=
  ⟨MonoidalSingleObj.star ℕ⟩

/-- In `A[S⁻¹]` the image of the 2-arrow `0 ⇒ 1`, not invertible in `A`, is invertible. -/
theorem natLocalization_isIso_map₂ :
    IsIso ((Bicategory.Localization.Q zeroToOneSet).map₂ (natTwoCell zero_le_one)) :=
  isIso_map₂_of_isLocalization (localization_Q_isLocalization zeroToOneSet) ⟨rfl, rfl⟩

end QT.Witnesses.CategoryTheory.Bicategory.Linear.Localization

