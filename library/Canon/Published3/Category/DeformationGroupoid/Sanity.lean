/-
Tests for the groupoid of formal deformations of a tensor category.
-/
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.Lemmas.TensorCat.GradedPointSeries
import Canon.Published.TensorCat.GaugeTransform.Sanity
import Canon.Published3.Category.DeformationGroupoid
import Canon.TensorCat.Deformation.Sanity

namespace Published3.FormalExtension.DeformationGroupoidSanity

open CategoryTheory TensorCat FormalExt
open scoped MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {D D' D'' : FormalDeformation C}

/-- Two formal deformations are equivalent exactly when there is an equivalence between them. -/
theorem nonempty_iff_isEquivalent : Nonempty (DeformationEquiv D D') ↔ D.IsEquivalent D' :=
  ⟨fun ⟨e⟩ => ⟨e.tensorIso, e.unitIso, e.constantTerm.2, e.constantTerm.1, e.naturality,
    e.associativity, e.left_unitality, e.right_unitality⟩,
    fun ⟨μ, ε, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨⟨μ, ε, ⟨h₂, h₁⟩, h₃, h₄, h₅, h₆⟩⟩⟩

/-- The structure maps of an equivalence are a formal gauge transformation. -/
theorem exists_formalGauge (e : DeformationEquiv D D') :
    ∃ g : Published.TensorCat.FormalGauge C, g.tensor = e.tensorIso ∧ g.unit = e.unitIso :=
  ⟨⟨e.tensorIso, e.constantTerm.2, e.naturality, e.unitIso, e.constantTerm.1⟩, rfl, rfl⟩

/-- The equivalences from `D` to `D'` are the formal gauge transformations that carry `D'` to
`D`. -/
theorem transform_eq_iff (g : Published.TensorCat.FormalGauge C) : g.transform D' = D ↔
    ∃ e : DeformationEquiv D D', e.tensorIso = g.tensor ∧ e.unitIso = g.unit := by
  rw [← Published.TensorCat.GaugeTransform.Sanity.isMonoidal_iff]
  constructor
  · rintro ⟨ha, hl, hr⟩
    refine ⟨⟨g.tensor, g.unit, ⟨g.unit_zero, g.tensor_zero⟩, g.tensor_naturality, fun X Y Z => ?_,
      fun X => ?_, fun X => ?_⟩, rfl, rfl⟩
    · rw [g.whiskerRight_tensor_assoc, ← ha X Y Z, g.whiskerLeft_tensor]
    · rw [hl, g.whiskerRight_tensor_assoc]
    · rw [hr, g.whiskerLeft_tensor_assoc]
  · rintro ⟨e, h₁, h₂⟩
    refine ⟨fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩
    · have h := e.associativity X Y Z
      rw [h₁, g.whiskerRight_tensor_assoc, g.whiskerLeft_tensor] at h
      exact h.symm
    · have h := e.left_unitality X
      rwa [h₁, h₂, g.whiskerRight_tensor_assoc] at h
    · have h := e.right_unitality X
      rwa [h₁, h₂, g.whiskerLeft_tensor_assoc] at h

/-- The category `C⟦x⟧`, with the tensor product of a formal deformation. -/
def Deformed (_ : FormalDeformation C) : Type u := FormalExt C

instance (D : FormalDeformation C) : Category.{v} (Deformed D) :=
  inferInstanceAs (Category.{v} (FormalExt C))

instance (D : FormalDeformation C) : MonoidalCategory (Deformed D) :=
  FormalDeformation.Sanity.monoidalCategory D

/-- The identity functor of `C⟦x⟧`, between the tensor categories of two formal deformations. -/
def identity (D D' : FormalDeformation C) : Deformed D ⥤ Deformed D' := 𝟭 (FormalExt C)

/-- The structure maps of an equivalence make the identity functor a monoidal functor. -/
def toCoreMonoidal (e : DeformationEquiv D D') : (identity D D').CoreMonoidal where
  εIso := e.unitIso
  μIso X Y := e.tensorIso X Y
  μIso_hom_natural_left f X' :=
    natural_whiskerRight (fun X Y => (e.tensorIso X Y).hom) e.naturality f X'
  μIso_hom_natural_right X' f :=
    natural_whiskerLeft (fun X Y => (e.tensorIso X Y).hom) e.naturality X' f
  associativity := e.associativity
  left_unitality := e.left_unitality
  right_unitality := e.right_unitality

/-- Every monoidal structure on the identity functor whose structure maps have identities as
constant terms comes from exactly one equivalence. -/
theorem existsUnique_toCoreMonoidal_eq (m : (identity D D').CoreMonoidal)
    (hε : m.εIso.hom 0 = 𝟙 (𝟙_ C)) (hμ : ∀ X Y : C, (m.μIso X Y).hom 0 = 𝟙 (X ⊗ Y)) :
    ∃! e : DeformationEquiv D D', toCoreMonoidal e = m := by
  refine ⟨⟨m.μIso, m.εIso, ⟨hε, hμ⟩, fun {X₁ X₂ Y₁ Y₂} f g => ?_, m.associativity, m.left_unitality,
    m.right_unitality⟩, rfl, ?_⟩
  · have h₁ : whiskerRight (const f) X₂ ≫ (m.μIso Y₁ X₂).hom =
        (m.μIso X₁ X₂).hom ≫ whiskerRight (const f) X₂ :=
      m.μIso_hom_natural_left (const f : of X₁ ⟶ of Y₁) (of X₂)
    have h₂ : whiskerLeft Y₁ (const g) ≫ (m.μIso Y₁ Y₂).hom =
        (m.μIso Y₁ X₂).hom ≫ whiskerLeft Y₁ (const g) :=
      m.μIso_hom_natural_right (of Y₁) (const g : of X₂ ⟶ of Y₂)
    rw [MonoidalCategory.tensorHom_def, const_comp, ← whiskerRight_const, ← whiskerLeft_const]
    exact (Category.assoc _ _ _).trans ((congrArg _ h₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))))
  · intro e he
    subst he
    rfl

/-- The linear terms of the structure maps of a composite are the sums of those of the two
equivalences. -/
theorem comp_one (e : DeformationEquiv D D') (f : DeformationEquiv D' D'') (X Y : C) :
    (((deformationGroupoid C).comp e f).tensorIso X Y).hom 1 =
        (e.tensorIso X Y).hom 1 + (f.tensorIso X Y).hom 1 ∧
      ((deformationGroupoid C).comp e f).unitIso.hom 1 = e.unitIso.hom 1 + f.unitIso.hom 1 := by
  constructor
  · change ((f.tensorIso X Y).hom ≫ (e.tensorIso X Y).hom) 1 = _
    rw [comp_apply_one, e.constantTerm.2, f.constantTerm.2]
    exact congrArg₂ _ (Category.id_comp _) (Category.comp_id _)
  · change (f.unitIso.hom ≫ e.unitIso.hom) 1 = _
    rw [comp_apply_one, e.constantTerm.1, f.constantTerm.1]
    exact congrArg₂ _ (Category.id_comp _) (Category.comp_id _)

/-- The linear terms of the structure maps of an inverse are the negatives. -/
theorem inv_one (e : DeformationEquiv D D') (X Y : C) :
    (((deformationGroupoid C).inv e).tensorIso X Y).hom 1 = -(e.tensorIso X Y).hom 1 ∧
      ((deformationGroupoid C).inv e).unitIso.hom 1 = -e.unitIso.hom 1 := by
  have h := comp_one e ((deformationGroupoid C).inv e) X Y
  have h' := (deformationGroupoid C).comp_inv e
  have h₁ := congrArg (fun t => (DeformationEquiv.tensorIso t X Y).hom 1) h'
  have h₂ := congrArg (fun t => (DeformationEquiv.unitIso t).hom 1) h'
  exact ⟨eq_neg_of_add_eq_zero_right (h.1.symm.trans h₁),
    eq_neg_of_add_eq_zero_right (h.2.symm.trans h₂)⟩

end General

section Point

open GradedPt

variable (D : FormalDeformation (GradedPt ℚ (MonoidHom.id Unit)))

/-- On one-dimensional spaces an equivalence of a formal deformation with itself is determined by a
power series, its structure map on the unit object. -/
theorem eq_of_series_eq {e f : DeformationEquiv D D}
    (h : series e.unitIso.hom = series f.unitIso.hom) : e = f := by
  have key (e : DeformationEquiv D D) (X Y : GradedPt ℚ (MonoidHom.id Unit)) :
      series e.unitIso.hom * series (e.tensorIso X Y).hom = 1 := by
    have h := congrArg series (e.left_unitality Y)
    rw [series_comp, series_comp, series_whiskerRight, ← mul_assoc] at h
    exact (seriesUnit (D.leftUnitor Y)).isUnit.mul_right_cancel (h.symm.trans (one_mul _).symm)
  refine DeformationEquiv.ext (funext₂ fun X Y => Iso.ext (series_ext ?_)) (Iso.ext (series_ext h))
  exact (seriesUnit e.unitIso).isUnit.mul_left_cancel
    ((key e X Y).trans ((key f X Y).symm.trans (congrArg (· * _) h.symm)))

/-- The power series that occur are those with constant term `1`. -/
theorem exists_series_eq_iff (u : (PowerSeries ℚ)ˣ) :
    (∃ e : DeformationEquiv D D, series e.unitIso.hom = u) ↔
      PowerSeries.constantCoeff u.val = 1 := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun hu => ?_⟩
  · rw [← he, constantCoeff_series, e.constantTerm.1, val_id]
  have hu' : PowerSeries.constantCoeff (u⁻¹).val = 1 := by
    have h := congrArg PowerSeries.constantCoeff u.mul_inv
    rwa [map_mul, hu, one_mul, map_one] at h
  refine ⟨⟨fun X Y => seriesIso rfl u⁻¹, seriesIso rfl u, ⟨?_, fun X Y => ?_⟩, fun f g => ?_,
    fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩, series_seriesIso_hom _ _⟩
  · rw [seriesIso_hom_zero, hu]
    rfl
  · rw [seriesIso_hom_zero, hu']
    rfl
  · apply series_ext
    rw [series_comp, series_comp, series_seriesIso_hom, series_seriesIso_hom, mul_comm]
  · apply series_ext
    rw [series_comp, series_comp, series_comp, series_comp, series_whiskerRight, series_whiskerLeft]
    simp only [series_seriesIso_hom]
    ring
  · apply series_ext
    rw [series_comp, series_comp, series_whiskerRight, series_seriesIso_hom, series_seriesIso_hom,
      u.mul_inv_cancel_left]
  · apply series_ext
    rw [series_comp, series_comp, series_whiskerLeft, series_seriesIso_hom, series_seriesIso_hom,
      u.mul_inv_cancel_left]

/-- In the groupoid a formal deformation of the category of one-dimensional spaces has more than one
automorphism. -/
theorem exists_ne : ∃ e f : (deformationGroupoid (GradedPt ℚ (MonoidHom.id Unit))).Hom D D,
    e ≠ f := by
  have h : IsUnit (1 + PowerSeries.X : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨e, he⟩ := (exists_series_eq_iff D h.unit).2 (by simp)
  obtain ⟨f, hf⟩ := (exists_series_eq_iff D 1).2 (by simp)
  refine ⟨e, f, fun hef => ?_⟩
  rw [hef, hf] at he
  have h₁ := congrArg (PowerSeries.coeff 1) he
  simp at h₁

end Point

end Published3.FormalExtension.DeformationGroupoidSanity
