/-
Tests for formal gauge transformations.
-/
import Canon.Lemmas.TensorCat.GradedPointSeries
import Canon.Lemmas.TensorCat.UnitSeries
import Canon.Published.TensorCat.FormalGauge

namespace Published.TensorCat

namespace FormalGauge

namespace Sanity

open CategoryTheory
open _root_.TensorCat _root_.TensorCat.FormalExt GradedPt UnitSeries
open scoped MonoidalCategory

universe v u

/-- The identities are the structure maps of a gauge transformation. -/
theorem exists_identity (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] :
    ∃ g : FormalGauge C, (∀ X Y : C, (g.tensor X Y).hom = 𝟙 (of (X ⊗ Y))) ∧
      g.unit.hom = 𝟙 (of (𝟙_ C)) :=
  ⟨⟨fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm, Iso.refl _, rfl⟩,
    fun _ _ => rfl, rfl⟩

/-- Every coefficient of the structure maps of a gauge transformation is natural. -/
theorem tensor_apply_naturality {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] (g : FormalGauge C) {X₁ X₂ Y₁ Y₂ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (n : ℕ) : (f₁ ⊗ₘ f₂) ≫ (g.tensor Y₁ Y₂).hom n = (g.tensor X₁ X₂).hom n ≫ (f₁ ⊗ₘ f₂) := by
  have h := congrFun (g.tensor_naturality f₁ f₂) n
  rwa [const_comp_apply, comp_const_apply] at h

/-! ### Gauge transformations of graded points, computed by power series -/

/-- Invertible power series with constant coefficient `1` that depend only on the degrees are the
structure maps of a gauge transformation of the category of graded points. -/
theorem exists_gauge_of_series {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (m : M → M → (PowerSeries k)ˣ) (e : (PowerSeries k)ˣ)
    (hm : ∀ a b, PowerSeries.constantCoeff (m a b : PowerSeries k) = 1)
    (he : PowerSeries.constantCoeff (e : PowerSeries k) = 1) :
    ∃ g : FormalGauge (GradedPt k deg),
      (∀ x y, series (g.tensor x y).hom = m (degree x) (degree y)) ∧ series g.unit.hom = e := by
  refine ⟨⟨fun x y => seriesIso rfl (m (degree x) (degree y)), fun x y => ?_,
    fun {x₁ x₂ y₁ y₂} f₁ f₂ => ?_, seriesIso rfl e, ?_⟩, fun x y => series_seriesIso_hom _ _,
    series_seriesIso_hom _ _⟩
  · rw [seriesIso_hom_zero, hm]
    rfl
  · apply series_ext
    rw [series_comp, series_comp, series_const, series_seriesIso_hom, series_seriesIso_hom,
      val_tensorHom]
    by_cases h₁ : degree x₁ = degree y₁
    · by_cases h₂ : degree x₂ = degree y₂
      · rw [h₁, h₂, mul_comm]
      · rw [val_eq_zero f₂ h₂, mul_zero, map_zero, zero_mul, mul_zero]
    · rw [val_eq_zero f₁ h₁, zero_mul, map_zero, zero_mul, mul_zero]
  · rw [seriesIso_hom_zero, he]
    rfl

/-- On the graded points over `ℕ` there is a gauge transformation with the power series
`(1 + X) ^ (a ^ 2 * b)` at the objects `a` and `b`, and `1 + X` at the unit object. -/
theorem exists_square :
    ∃ g : FormalGauge (GradedPt ℚ (MonoidHom.id (Multiplicative ℕ))),
      (∀ x y : Multiplicative ℕ, series (g.tensor x y).hom =
        (1 + PowerSeries.X) ^ (Multiplicative.toAdd x ^ 2 * Multiplicative.toAdd y)) ∧
      series g.unit.hom = 1 + PowerSeries.X := by
  obtain ⟨g, hg, he⟩ := exists_gauge_of_series (k := ℚ) (deg := MonoidHom.id (Multiplicative ℕ))
    (fun a b => onePlusX ℚ ^ (Multiplicative.toAdd a ^ 2 * Multiplicative.toAdd b)) (onePlusX ℚ)
    (fun a b => constantCoeff_onePlusX_pow _) constantCoeff_onePlusX
  exact ⟨g, fun a b => (hg _ _).trans (val_onePlusX_pow _), he⟩

/-- Structure maps have to be natural: if all points have the same degree, hence are isomorphic,
no gauge transformation has different power series at different pairs of objects. -/
theorem series_tensor_eq (g : FormalGauge (GradedPt ℚ (1 : Multiplicative ℕ →* Unit)))
    (x₁ x₂ y₁ y₂ : GradedPt ℚ (1 : Multiplicative ℕ →* Unit)) :
    series (g.tensor x₁ x₂).hom = series (g.tensor y₁ y₂).hom := by
  have h := congrArg series (g.tensor_naturality (scalarHom (x := x₁) (y := y₁) rfl 1)
    (scalarHom (x := x₂) (y := y₂) rfl 1))
  rw [series_comp, series_comp, series_const, val_tensorHom, val_scalarHom, val_scalarHom,
    one_mul, map_one, one_mul, mul_one] at h
  exact h.symm

/-- Structure maps have to be identities modulo `x`: on graded points, their power series have
constant coefficient `1`. -/
theorem constantCoeff_series_tensor {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (g : FormalGauge (GradedPt k deg)) (x y : GradedPt k deg) :
    PowerSeries.constantCoeff (series (g.tensor x y).hom) = 1 ∧
      PowerSeries.constantCoeff (series g.unit.hom) = 1 := by
  rw [constantCoeff_series, constantCoeff_series, g.tensor_zero, g.unit_zero]
  exact ⟨rfl, rfl⟩

end Sanity

end FormalGauge

end Published.TensorCat
