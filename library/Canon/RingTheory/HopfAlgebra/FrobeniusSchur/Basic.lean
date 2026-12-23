/-
Laws and uniqueness of the normalised integral of a semisimple bialgebra.
-/
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur

/-!
# The normalised integral

* `Hopf.isLeftIntegral_normalizedIntegral`, `Hopf.isRightIntegral_normalizedIntegral`,
  `Hopf.counit_normalizedIntegral`: the defining laws.
* `Hopf.eq_normalizedIntegral`, `Hopf.eq_normalizedIntegral_of_right`: a left or right integral
  of counit `1` is the normalised integral.
-/

open Coalgebra

namespace Hopf

variable (k H : Type*) [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]

/-- The normalised integral is a left integral. -/
theorem isLeftIntegral_normalizedIntegral : IsLeftIntegral k (normalizedIntegral k H) :=
  (exists_normalizedIntegral k H).choose_spec.1

/-- The normalised integral is a right integral. -/
theorem isRightIntegral_normalizedIntegral : IsRightIntegral k (normalizedIntegral k H) :=
  (exists_normalizedIntegral k H).choose_spec.2.1

/-- The counit of the normalised integral is `1`. -/
theorem counit_normalizedIntegral : counit (R := k) (normalizedIntegral k H) = 1 :=
  (exists_normalizedIntegral k H).choose_spec.2.2

variable {k H}

/-- A left integral of counit `1` is the normalised integral. -/
theorem eq_normalizedIntegral {Λ : H} (hΛ : IsLeftIntegral k Λ) (h1 : counit (R := k) Λ = 1) :
    Λ = normalizedIntegral k H := by
  have e₁ := hΛ (normalizedIntegral k H)
  have e₂ := isRightIntegral_normalizedIntegral k H Λ
  rw [counit_normalizedIntegral, one_smul] at e₁
  rw [h1, one_smul] at e₂
  exact e₁.symm.trans e₂

/-- A right integral of counit `1` is the normalised integral. -/
theorem eq_normalizedIntegral_of_right {Λ : H} (hΛ : IsRightIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) : Λ = normalizedIntegral k H := by
  have e₁ := hΛ (normalizedIntegral k H)
  have e₂ := isLeftIntegral_normalizedIntegral k H Λ
  rw [counit_normalizedIntegral, one_smul] at e₁
  rw [h1, one_smul] at e₂
  exact e₁.symm.trans e₂

end Hopf
