/-
Tests for the isometries of the Blanchfield forms of Seifert matrices.
-/
import Canon.Lemmas.Links.Alexander.FigureEightForm
import Canon.Published.Alexander.BlanchfieldIsometry

/-!
# Tests for the isometries of Blanchfield forms

The identity, inverses and composites of isometries are isometries, and so is the action of `T`.
Two Seifert matrices have isometric Blanchfield forms exactly when there is an isometry between
them.  For the figure-eight knot the action of `T - 1` is an automorphism of the Alexander module,
but no isometry.
-/

namespace Published.Alexander

namespace BlanchfieldIsometrySanity

open LaurentPolynomial

variable {n m k : ℕ} {V : Matrix (Fin n) (Fin n) ℤ} {W : Matrix (Fin m) (Fin m) ℤ}
  {U : Matrix (Fin k) (Fin k) ℤ}

/-- Link. The Blanchfield forms of two matrices are isometric exactly when there is an isometry. -/
theorem blanchfieldIsometric_iff :
    V.BlanchfieldIsometric W ↔
      ∃ φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] W.seifertModule, IsBlanchfieldIsometry φ :=
  Iff.rfl

/-- Property. The identity is an isometry. -/
theorem refl (hV : IsUnit (V - V.transpose).det) :
    IsBlanchfieldIsometry (LinearEquiv.refl ℤ[T;T⁻¹] V.seifertModule) :=
  fun _ _ _ _ hx hy => (blanchfieldValue_congr hV hx hy).symm

/-- Property. The inverse of an isometry is an isometry. -/
theorem symm {φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] W.seifertModule} (h : IsBlanchfieldIsometry φ) :
    IsBlanchfieldIsometry φ.symm :=
  fun x y x' y' hx hy => (h x' y' x y (φ.symm_apply_eq.1 hx).symm (φ.symm_apply_eq.1 hy).symm).symm

/-- Property. A composite of isometries is an isometry. -/
theorem trans {φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] W.seifertModule}
    {ψ : W.seifertModule ≃ₗ[ℤ[T;T⁻¹]] U.seifertModule} (h : IsBlanchfieldIsometry φ)
    (h' : IsBlanchfieldIsometry ψ) : IsBlanchfieldIsometry (φ.trans ψ) := by
  intro x y x' y' hx hy
  obtain ⟨x₁, hx₁⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk x))
  obtain ⟨y₁, hy₁⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk y))
  rw [← h x y x₁ y₁ hx₁.symm hy₁.symm]
  exact h' x₁ y₁ x' y' ((congrArg ψ hx₁).trans hx) ((congrArg ψ hy₁).trans hy)

/-- Example. The identity of the Alexander module of the figure-eight knot is an isometry. -/
theorem refl_figureEight :
    IsBlanchfieldIsometry (LinearEquiv.refl ℤ[T;T⁻¹] figureEight.seifertModule) :=
  refl (by simp [figureEight, Matrix.det_fin_two])

/-- Example. The action of a unit `u` of `Λ` with `u ū = 1`, such as `T`, is an isometry. -/
theorem smul_unit (hV : IsUnit (V - V.transpose).det) (u : ℤ[T;T⁻¹]ˣ)
    (hu : (u : ℤ[T;T⁻¹]) * invert (u : ℤ[T;T⁻¹]) = 1) :
    IsBlanchfieldIsometry (LinearEquiv.smulOfUnit u : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] _) := by
  intro x y x' y' hx hy
  rw [← blanchfieldValue_congr hV (x := (u : ℤ[T;T⁻¹]) • x) (y := (u : ℤ[T;T⁻¹]) • y) hx hy,
    blanchfieldValue_smul_smul, hu, one_smul]

/-- Example. The action of `T - 1` on the Alexander module of the figure-eight knot is an
automorphism that changes the sign of the Blanchfield form, so it is no isometry. -/
theorem not_isometry_subOne : ¬ IsBlanchfieldIsometry figureEight_subOne := fun h =>
  figureEight_value_ne_neg ((h (Pi.single 0 1) (Pi.single 0 1) _ _ rfl rfl).symm.trans
    (figureEight_value_subOne _ _))

end BlanchfieldIsometrySanity

end Published.Alexander
