/-
Tests for gauge transforms of formal deformations.
-/
import Canon.Published.TensorCat.FormalGauge.Sanity
import Canon.Published.TensorCat.GaugeTransform
import Canon.TensorCat.Deformation.Sanity

namespace Published.TensorCat

namespace GaugeTransform

namespace Sanity

open CategoryTheory FormalGauge
open _root_.TensorCat _root_.TensorCat.FormalExt
open scoped MonoidalCategory

universe v u

/-! ### The group of gauge transformations -/

section Group

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Composition of gauge transformations is associative. -/
theorem trans_assoc (g h k : FormalGauge C) : (g.trans h).trans k = g.trans (h.trans k) := by
  ext X Y
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _

/-- The gauge transformation whose structure maps are identities. -/
def refl (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] : FormalGauge C where
  tensor _ _ := Iso.refl _
  tensor_zero _ _ := rfl
  tensor_naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  unit := Iso.refl _
  unit_zero := rfl

/-- Identities are neutral for the composition of gauge transformations. -/
theorem refl_trans_trans_refl (g : FormalGauge C) :
    (refl C).trans g = g ∧ g.trans (refl C) = g := by
  constructor
  · ext X Y
    · exact Category.id_comp _
    · exact Category.id_comp _
  · ext X Y
    · exact Category.comp_id _
    · exact Category.comp_id _

/-- Every gauge transformation has an inverse. -/
theorem trans_symm_symm_trans (g : FormalGauge C) :
    g.trans g.symm = refl C ∧ g.symm.trans g = refl C := by
  constructor
  · ext X Y
    · exact Iso.hom_inv_id _
    · exact Iso.hom_inv_id _
  · ext X Y
    · exact Iso.inv_hom_id _
    · exact Iso.inv_hom_id _

end Group

/-! ### The action on formal deformations -/

section Action

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- A formal deformation is determined by its associator and its unitors. -/
theorem deformation_ext {D D' : FormalDeformation C}
    (ha : ∀ X Y Z : C, (D.assoc X Y Z).hom = (D'.assoc X Y Z).hom)
    (hl : ∀ X : C, (D.leftUnitor X).hom = (D'.leftUnitor X).hom)
    (hr : ∀ X : C, (D.rightUnitor X).hom = (D'.rightUnitor X).hom) : D = D' := by
  have h₁ : D.assoc = D'.assoc := by
    funext X Y Z
    exact Iso.ext (ha X Y Z)
  have h₂ : D.leftUnitor = D'.leftUnitor := by
    funext X
    exact Iso.ext (hl X)
  have h₃ : D.rightUnitor = D'.rightUnitor := by
    funext X
    exact Iso.ext (hr X)
  cases D
  cases D'
  cases h₁
  cases h₂
  cases h₃
  rfl

/-- `g` consists of the structure maps of a monoidal functor from `D` to `D'` whose underlying
functor is the identity: the hexagon and the two squares of a monoidal functor. -/
def IsMonoidal (g : FormalGauge C) (D D' : FormalDeformation C) : Prop :=
  (∀ X Y Z : C, (D.assoc X Y Z).hom ≫ (g.tensor X (Y ⊗ Z)).hom ≫
      FormalExt.whiskerLeft X (g.tensor Y Z).hom =
    (g.tensor (X ⊗ Y) Z).hom ≫ FormalExt.whiskerRight (g.tensor X Y).hom Z ≫
      (D'.assoc X Y Z).hom) ∧
  (∀ X : C, (D.leftUnitor X).hom = (g.tensor (𝟙_ C) X).hom ≫
    FormalExt.whiskerRight g.unit.hom X ≫ (D'.leftUnitor X).hom) ∧
  ∀ X : C, (D.rightUnitor X).hom = (g.tensor X (𝟙_ C)).hom ≫
    FormalExt.whiskerLeft X g.unit.hom ≫ (D'.rightUnitor X).hom

/-- The gauge transform of `D` by `g` is the only formal deformation to which the identity
functor with the structure maps `g` is monoidal from `D`. -/
theorem isMonoidal_iff (g : FormalGauge C) (D D' : FormalDeformation C) :
    IsMonoidal g D D' ↔ g.transform D = D' := by
  constructor
  · rintro ⟨ha, hl, hr⟩
    refine deformation_ext (fun X Y Z => ?_) (fun X => ?_) fun X => ?_
    · rw [← cancel_epi (g.tensorLeft X Y Z).hom]
      exact (Category.assoc _ _ _).trans ((g.tensor_transformAssoc D X Y Z).trans
        ((ha X Y Z).trans (Category.assoc _ _ _).symm))
    · exact (Iso.inv_comp_eq (g.unitTensor X)).2 ((hl X).trans (Category.assoc _ _ _).symm)
    · exact (Iso.inv_comp_eq (g.tensorUnit X)).2 ((hr X).trans (Category.assoc _ _ _).symm)
  · rintro rfl
    refine ⟨fun X Y Z => (g.tensor_transformAssoc D X Y Z).symm, fun X => ?_, fun X => ?_⟩
    · exact (Iso.hom_inv_id_assoc (g.unitTensor X) _).symm.trans (Category.assoc _ _ _)
    · exact (Iso.hom_inv_id_assoc (g.tensorUnit X) _).symm.trans (Category.assoc _ _ _)

/-- The identity gauge transformation changes no formal deformation. -/
theorem transform_refl (D : FormalDeformation C) : (refl C).transform D = D := by
  refine (isMonoidal_iff _ _ _).1 ⟨fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩
  · change _ ≫ 𝟙 _ ≫ FormalExt.whiskerLeft X (𝟙 (of (Y ⊗ Z))) =
      𝟙 _ ≫ FormalExt.whiskerRight (𝟙 (of (X ⊗ Y))) Z ≫ _
    simp only [FormalExt.whiskerLeft_id, FormalExt.whiskerRight_id, Category.id_comp,
      Category.comp_id]
  · change _ = 𝟙 _ ≫ FormalExt.whiskerRight (𝟙 (of (𝟙_ C))) X ≫ _
    simp only [FormalExt.whiskerRight_id, Category.id_comp]
  · change _ = 𝟙 _ ≫ FormalExt.whiskerLeft X (𝟙 (of (𝟙_ C))) ≫ _
    simp only [FormalExt.whiskerLeft_id, Category.id_comp]

/-- Gauge transformations act on formal deformations: the composite of `g` and `h` acts as `g`
followed by `h`. -/
theorem transform_trans (g h : FormalGauge C) (D : FormalDeformation C) :
    (g.trans h).transform D = h.transform (g.transform D) := by
  obtain ⟨ha, hl, hr⟩ := (isMonoidal_iff g D _).2 rfl
  obtain ⟨ha', hl', hr'⟩ := (isMonoidal_iff h (g.transform D) _).2 rfl
  refine (isMonoidal_iff _ _ _).1 ⟨fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩
  · change _ ≫ ((g.tensor X (Y ⊗ Z)).hom ≫ (h.tensor X (Y ⊗ Z)).hom) ≫
        FormalExt.whiskerLeft X ((g.tensor Y Z).hom ≫ (h.tensor Y Z).hom) =
      ((g.tensor (X ⊗ Y) Z).hom ≫ (h.tensor (X ⊗ Y) Z).hom) ≫
        FormalExt.whiskerRight ((g.tensor X Y).hom ≫ (h.tensor X Y).hom) Z ≫ _
    rw [FormalExt.whiskerLeft_comp, FormalExt.whiskerRight_comp]
    simp only [Category.assoc]
    rw [← h.whiskerLeft_tensor_assoc, reassoc_of% ha X Y Z, ← h.whiskerRight_tensor_assoc,
      ha' X Y Z]
  · change _ = ((g.tensor (𝟙_ C) X).hom ≫ (h.tensor (𝟙_ C) X).hom) ≫
      FormalExt.whiskerRight (g.unit.hom ≫ h.unit.hom) X ≫ _
    rw [FormalExt.whiskerRight_comp]
    simp only [Category.assoc]
    rw [← h.whiskerRight_tensor_assoc, hl X, hl' X]
  · change _ = ((g.tensor X (𝟙_ C)).hom ≫ (h.tensor X (𝟙_ C)).hom) ≫
      FormalExt.whiskerLeft X (g.unit.hom ≫ h.unit.hom) ≫ _
    rw [FormalExt.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← h.whiskerLeft_tensor_assoc, hr X, hr' X]

/-- Two formal deformations are equivalent exactly when one is a gauge transform of the other. -/
theorem isEquivalent_iff (D D' : FormalDeformation C) :
    D.IsEquivalent D' ↔ ∃ g : FormalGauge C, g.transform D = D' := by
  constructor
  · intro h
    obtain ⟨μ, ε, hμ, hε, hnat, ha, hl, hr⟩ := FormalDeformation.Sanity.isEquivalent_symm h
    refine ⟨⟨μ, hμ, hnat, ε, hε⟩, (isMonoidal_iff _ _ _).1 ⟨fun X Y Z => ?_, fun X => ?_,
      fun X => ?_⟩⟩
    · change _ ≫ (μ X (Y ⊗ Z)).hom ≫ FormalExt.whiskerLeft X (μ Y Z).hom =
        (μ (X ⊗ Y) Z).hom ≫ FormalExt.whiskerRight (μ X Y).hom Z ≫ _
      have h₁ := natural_whiskerRight (fun X Y => (μ X Y).hom) hnat (μ X Y).hom Z
      have h₂ := natural_whiskerLeft (fun X Y => (μ X Y).hom) hnat X (μ Y Z).hom
      rw [← h₂, ← ha X Y Z, reassoc_of% h₁]
    · change _ = (μ (𝟙_ C) X).hom ≫ FormalExt.whiskerRight ε.hom X ≫ _
      have h₁ := natural_whiskerRight (fun X Y => (μ X Y).hom) hnat ε.hom X
      rw [hl X, reassoc_of% h₁]
    · change _ = (μ X (𝟙_ C)).hom ≫ FormalExt.whiskerLeft X ε.hom ≫ _
      have h₁ := natural_whiskerLeft (fun X Y => (μ X Y).hom) hnat X ε.hom
      rw [hr X, reassoc_of% h₁]
  · rintro ⟨g, rfl⟩
    obtain ⟨ha, hl, hr⟩ := (isMonoidal_iff g D _).2 rfl
    refine FormalDeformation.Sanity.isEquivalent_symm ⟨g.tensor, g.unit, g.tensor_zero,
      g.unit_zero, g.tensor_naturality, fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩
    · rw [whiskerRight_tensor_assoc, ← ha X Y Z, whiskerLeft_tensor]
    · rw [whiskerRight_tensor_assoc, ← hl X]
    · rw [whiskerLeft_tensor_assoc, ← hr X]

/-- The linear terms of the associators of a formal deformation and of its gauge transform
differ by the coboundary of the linear term `φ` of the gauge transformation: `b = a + δ φ` with
`(δ φ) X Y Z = X ◁ φ Y Z - φ (X ⊗ Y) Z + φ X (Y ⊗ Z) - φ X Y ▷ Z` up to associators. -/
theorem transform_assoc_one (g : FormalGauge C) (D : FormalDeformation C) (X Y Z : C) :
    ((g.transform D).assoc X Y Z).hom 1 = (D.assoc X Y Z).hom 1 +
      ((α_ X Y Z).hom ≫ X ◁ (g.tensor Y Z).hom 1 - (g.tensor (X ⊗ Y) Z).hom 1 ≫ (α_ X Y Z).hom +
        (α_ X Y Z).hom ≫ (g.tensor X (Y ⊗ Z)).hom 1 -
          (g.tensor X Y).hom 1 ▷ Z ≫ (α_ X Y Z).hom) := by
  have h := congrFun (((isMonoidal_iff g D _).2 rfl).1 X Y Z) 1
  rw [comp_apply_one, comp_apply_one, comp_apply_one, comp_apply_one, comp_apply_zero,
    comp_apply_zero] at h
  simp only [FormalExt.whiskerRight, FormalExt.whiskerLeft, g.tensor_zero,
    D.assoc_zero, (g.transform D).assoc_zero, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
    Preadditive.comp_add] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← neg_eq_zero, ← h]
  abel

end Action

/-! ### Gauge transforms of graded points, computed by power series -/

section Graded

open GradedPt UnitSeries

/-- The associator of the gauge transform of a formal deformation of graded points, in power
series. -/
theorem series_transform_assoc {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (g : FormalGauge (GradedPt k deg)) (D : FormalDeformation (GradedPt k deg))
    (x y z : GradedPt k deg) :
    series (g.tensor (x ⊗ y) z).hom * series (g.tensor x y).hom *
        series ((g.transform D).assoc x y z).hom =
      series (D.assoc x y z).hom * series (g.tensor x (y ⊗ z)).hom *
        series (g.tensor y z).hom := by
  have h := congrArg series (((isMonoidal_iff g D _).2 rfl).1 x y z)
  rw [series_comp, series_comp, series_comp, series_comp, series_whiskerLeft,
    series_whiskerRight, ← mul_assoc, ← mul_assoc] at h
  exact h.symm

/-- The structure maps of a composite of gauge transformations of graded points, in power
series. -/
theorem series_trans {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M] {deg : O →* M}
    (g h : FormalGauge (GradedPt k deg)) (x y : GradedPt k deg) :
    series ((g.trans h).tensor x y).hom = series (g.tensor x y).hom * series (h.tensor x y).hom ∧
      series (g.trans h).unit.hom = series g.unit.hom * series h.unit.hom :=
  ⟨series_comp _ _, series_comp _ _⟩

/-- The unitors of the gauge transform of a formal deformation of graded points, in power
series. -/
theorem series_transform_leftUnitor {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (g : FormalGauge (GradedPt k deg)) (D : FormalDeformation (GradedPt k deg))
    (x : GradedPt k deg) :
    series (g.tensor (𝟙_ (GradedPt k deg)) x).hom * series g.unit.hom *
      series ((g.transform D).leftUnitor x).hom = series (D.leftUnitor x).hom := by
  have h := congrArg series (((isMonoidal_iff g D _).2 rfl).2.1 x)
  rw [series_comp, series_comp, series_whiskerRight, ← mul_assoc] at h
  exact h.symm

/-- On the graded points over `ℕ`, the gauge transformation with the power series
`(1 + X) ^ (a ^ 2 * b)` at the objects `a` and `b` transforms the trivial deformation into one
whose associator at `a`, `b`, `c` has the power series `(1 + X) ^ (-2 * a * b * c)`. -/
theorem series_transform_square (g : FormalGauge (GradedPt ℚ (MonoidHom.id (Multiplicative ℕ))))
    (hg : ∀ x y : Multiplicative ℕ, series (g.tensor x y).hom =
      (1 + PowerSeries.X) ^ (Multiplicative.toAdd x ^ 2 * Multiplicative.toAdd y))
    (x y z : Multiplicative ℕ) :
    (1 + PowerSeries.X) ^
        (2 * Multiplicative.toAdd x * Multiplicative.toAdd y * Multiplicative.toAdd z) *
      series ((g.transform (FormalDeformation.trivial _)).assoc x y z).hom = 1 := by
  have h := series_transform_assoc g (FormalDeformation.trivial _) x y z
  have h₀ : series ((FormalDeformation.trivial
      (GradedPt ℚ (MonoidHom.id (Multiplicative ℕ)))).assoc x y z).hom = 1 :=
    FormalDeformation.Sanity.series_trivial_assoc _ _ _
  have h₁ := hg (x * y) z
  have h₂ := hg x (y * z)
  rw [toAdd_mul] at h₁ h₂
  change series (g.tensor (x * y) z).hom * _ * _ = _ * series (g.tensor x (y * z)).hom * _ at h
  rw [h₀, one_mul, h₁, h₂, hg, hg, ← pow_add, ← pow_add] at h
  have hu : IsUnit ((1 + PowerSeries.X : PowerSeries ℚ) ^
      (Multiplicative.toAdd x ^ 2 * (Multiplicative.toAdd y + Multiplicative.toAdd z) +
        Multiplicative.toAdd y ^ 2 * Multiplicative.toAdd z)) := (onePlusX ℚ).isUnit.pow _
  apply hu.mul_left_cancel
  rw [mul_one, ← mul_assoc, ← pow_add]
  refine Eq.trans ?_ h
  congr 2
  ring

/-- On the graded points over `ℕ` the trivial deformation has a gauge transform that differs from
it. -/
theorem exists_transform_trivial_ne :
    ∃ g : FormalGauge (GradedPt ℚ (MonoidHom.id (Multiplicative ℕ))),
      g.transform (FormalDeformation.trivial _) ≠ FormalDeformation.trivial _ := by
  obtain ⟨g, hg, -⟩ := FormalGauge.Sanity.exists_square
  refine ⟨g, fun h => ?_⟩
  have h₁ := series_transform_square g hg (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1)
  have h₀ : series ((FormalDeformation.trivial
      (GradedPt ℚ (MonoidHom.id (Multiplicative ℕ)))).assoc (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).hom = 1 :=
    FormalDeformation.Sanity.series_trivial_assoc _ _ _
  rw [h, h₀, mul_one] at h₁
  have h₂ := congrArg (PowerSeries.coeff 1) h₁
  norm_num [pow_two, mul_add, PowerSeries.coeff_one, PowerSeries.coeff_one_X] at h₂

/-- Not every formal deformation is a gauge transform of the trivial one. -/
theorem exists_ne_transform_trivial :
    ∃ D : FormalDeformation (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ)))),
      ∀ g : FormalGauge _, g.transform (FormalDeformation.trivial _) ≠ D := by
  obtain ⟨D, hD⟩ := FormalDeformation.Sanity.exists_not_isEquivalent_trivial
  exact ⟨D, fun g hg => hD (FormalDeformation.Sanity.isEquivalent_symm
    ((isEquivalent_iff _ _).2 ⟨g, hg⟩))⟩

end Graded

end Sanity

end GaugeTransform

end Published.TensorCat
