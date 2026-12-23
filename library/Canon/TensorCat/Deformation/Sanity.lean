/-
Tests for formal deformations of monoidal categories.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Canon.TensorCat.Deformation
import Canon.Lemmas.TensorCat.GradedPointSeries
import Canon.Lemmas.TensorCat.NaturalSeries
import Canon.Lemmas.TensorCat.UnitSeries

namespace TensorCat

namespace FormalDeformation

namespace Sanity

open CategoryTheory FormalExt GradedPt UnitSeries
open scoped MonoidalCategory

universe v u

/-! ### The trivial deformation and first properties -/

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The associator of the trivial deformation has the associator of `C` as constant term and
no further terms. -/
theorem trivial_assoc_hom (X Y Z : C) (n : ℕ) :
    ((trivial C).assoc X Y Z).hom n = if n = 0 then (α_ X Y Z).hom else 0 := rfl

/-- The left unitor of the trivial deformation has no terms of positive degree. -/
theorem trivial_leftUnitor_hom (X : C) (n : ℕ) :
    ((trivial C).leftUnitor X).hom n = if n = 0 then (λ_ X).hom else 0 := rfl

/-- The right unitor of the trivial deformation has no terms of positive degree. -/
theorem trivial_rightUnitor_hom (X : C) (n : ℕ) :
    ((trivial C).rightUnitor X).hom n = if n = 0 then (ρ_ X).hom else 0 := rfl

/-- The constant term of the inverse of a deformed associator is the inverse associator. -/
theorem assoc_inv_zero (D : FormalDeformation C) (X Y Z : C) :
    (D.assoc X Y Z).inv 0 = (α_ X Y Z).inv := by
  have h := iso_inv_hom_zero (D.assoc X Y Z)
  rw [D.assoc_zero] at h
  rw [← cancel_mono (α_ X Y Z).hom, h, Iso.inv_hom_id]

/-- The linear term of the deformed associator is a 3-cocycle: the part of degree one of the
pentagon identity. -/
theorem assoc_one_cocycle (D : FormalDeformation C) (W X Y Z : C) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (D.assoc X Y Z).hom 1 +
        (α_ W X Y).hom ▷ Z ≫ (D.assoc W (X ⊗ Y) Z).hom 1 ≫ W ◁ (α_ X Y Z).hom +
        (D.assoc W X Y).hom 1 ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (D.assoc W X (Y ⊗ Z)).hom 1 +
        (D.assoc (W ⊗ X) Y Z).hom 1 ≫ (α_ W X (Y ⊗ Z)).hom := by
  have h := congrFun (D.pentagon W X Y Z) 1
  rw [comp_apply_one, comp_apply_one, comp_apply_one, comp_apply_zero] at h
  simp only [FormalExt.whiskerRight, FormalExt.whiskerLeft, D.assoc_zero] at h
  rw [← h]
  simp only [Preadditive.comp_add]

/-- Every formal deformation is equivalent to itself. -/
theorem isEquivalent_refl (D : FormalDeformation C) : D.IsEquivalent D := by
  refine ⟨fun X Y => Iso.refl _, Iso.refl _, fun X Y => rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ Y₁ Y₂ f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro X Y Z
    simp only [Iso.refl_hom, FormalExt.whiskerRight_id, FormalExt.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  · intro X
    simp only [Iso.refl_hom, FormalExt.whiskerRight_id, Category.id_comp]
  · intro X
    simp only [Iso.refl_hom, FormalExt.whiskerLeft_id, Category.id_comp]

/-- Equivalence of formal deformations is symmetric. -/
theorem isEquivalent_symm {D D' : FormalDeformation C} (h : D.IsEquivalent D') :
    D'.IsEquivalent D := by
  obtain ⟨μ, ε, hμ, hε, hnat, hassoc, hl, hr⟩ := h
  have hnat' : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      const (MonoidalCategoryStruct.tensorHom f g) ≫ (μ Y₁ Y₂).inv =
        (μ X₁ X₂).inv ≫ const (MonoidalCategoryStruct.tensorHom f g) := by
    intro X₁ X₂ Y₁ Y₂ f g
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hnat f g, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have natR := fun {X Y : C} (f : of X ⟶ of Y) (Z : C) =>
    natural_whiskerRight (fun X Y => (μ X Y).inv) hnat' f Z
  have natL := fun (X : C) {Y Z : C} (f : of Y ⟶ of Z) =>
    natural_whiskerLeft (fun X Y => (μ X Y).inv) hnat' X f
  refine ⟨fun X Y => (μ X Y).symm, ε.symm, fun X Y => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iso_inv_zero_of_hom_zero (μ X Y) (hμ X Y)
  · exact iso_inv_zero_of_hom_zero ε hε
  · intro X₁ X₂ Y₁ Y₂ f g
    exact hnat' f g
  · intro X Y Z
    simp only [Iso.symm_hom]
    have h1 := hassoc X Y Z
    have e1 : (μ (X ⊗ Y) Z).inv ≫ FormalExt.whiskerRight (μ X Y).inv Z =
        ((whiskerRightIso (μ X Y) Z) ≪≫ μ (X ⊗ Y) Z).inv := rfl
    have e2 : (μ X (Y ⊗ Z)).inv ≫ FormalExt.whiskerLeft X (μ Y Z).inv =
        ((whiskerLeftIso X (μ Y Z)) ≪≫ μ X (Y ⊗ Z)).inv := rfl
    rw [← Category.assoc, natR, natL, e1, e2, Iso.inv_comp_eq, ← Category.assoc,
      Iso.eq_comp_inv]
    simpa [whiskerRightIso, whiskerLeftIso] using h1.symm
  · intro X
    simp only [Iso.symm_hom]
    have h1 := hl X
    have e1 : (μ (𝟙_ C) X).inv ≫ FormalExt.whiskerRight ε.inv X =
        ((whiskerRightIso ε X) ≪≫ μ (𝟙_ C) X).inv := rfl
    rw [← Category.assoc, natR, e1, Iso.eq_inv_comp]
    simpa [whiskerRightIso] using h1.symm
  · intro X
    simp only [Iso.symm_hom]
    have h1 := hr X
    have e1 : (μ X (𝟙_ C)).inv ≫ FormalExt.whiskerLeft X ε.inv =
        ((whiskerLeftIso X ε) ≪≫ μ X (𝟙_ C)).inv := rfl
    rw [← Category.assoc, natL, e1, Iso.eq_inv_comp]
    simpa [whiskerLeftIso] using h1.symm

/-- Equivalence of formal deformations is transitive. -/
theorem isEquivalent_trans {D D' D'' : FormalDeformation C} (h : D.IsEquivalent D')
    (h' : D'.IsEquivalent D'') : D.IsEquivalent D'' := by
  obtain ⟨μ, ε, hμ, hε, hnat, hassoc, hl, hr⟩ := h
  obtain ⟨μ', ε', hμ', hε', hnat', hassoc', hl', hr'⟩ := h'
  have natR : ∀ {X Y : C} (f : of X ⟶ of Y) (Z : C) {W : FormalExt C} (g : of (Y ⊗ Z) ⟶ W),
      FormalExt.whiskerRight f Z ≫ (μ' Y Z).hom ≫ g =
        (μ' X Z).hom ≫ FormalExt.whiskerRight f Z ≫ g := by
    intro X Y f Z W g
    rw [← Category.assoc, natural_whiskerRight (fun X Y => (μ' X Y).hom) hnat' f Z,
      Category.assoc]
  have natL : ∀ (X : C) {Y Z : C} (f : of Y ⟶ of Z) {W : FormalExt C} (g : of (X ⊗ Z) ⟶ W),
      FormalExt.whiskerLeft X f ≫ (μ' X Z).hom ≫ g =
        (μ' X Y).hom ≫ FormalExt.whiskerLeft X f ≫ g := by
    intro X Y Z f W g
    rw [← Category.assoc, natural_whiskerLeft (fun X Y => (μ' X Y).hom) hnat' X f,
      Category.assoc]
  refine ⟨fun X Y => μ' X Y ≪≫ μ X Y, ε' ≪≫ ε, fun X Y => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Iso.trans_hom]
    rw [comp_apply_zero, hμ, hμ']
    exact Category.comp_id _
  · simp only [Iso.trans_hom]
    rw [comp_apply_zero, hε, hε']
    exact Category.comp_id _
  · intro X₁ X₂ Y₁ Y₂ f g
    simp only [Iso.trans_hom]
    rw [← Category.assoc, hnat' f g, Category.assoc, hnat f g, Category.assoc]
  · intro X Y Z
    have hassoc_r' : ∀ {W : FormalExt C} (g : of (X ⊗ (Y ⊗ Z)) ⟶ W),
        FormalExt.whiskerRight (μ' X Y).hom Z ≫ (μ' (X ⊗ Y) Z).hom ≫ (D'.assoc X Y Z).hom ≫ g =
          (D''.assoc X Y Z).hom ≫ FormalExt.whiskerLeft X (μ' Y Z).hom ≫
            (μ' X (Y ⊗ Z)).hom ≫ g := by
      intro W g
      have := congrArg (fun t => t ≫ g) (hassoc' X Y Z)
      simpa only [Category.assoc] using this
    simp only [Iso.trans_hom, FormalExt.whiskerRight_comp, FormalExt.whiskerLeft_comp,
      Category.assoc]
    rw [natR, hassoc X Y Z, hassoc_r', natL X (μ Y Z).hom]
  · intro X
    simp only [Iso.trans_hom, FormalExt.whiskerRight_comp, Category.assoc]
    rw [hl' X, hl X, natR ε.hom X]
  · intro X
    simp only [Iso.trans_hom, FormalExt.whiskerLeft_comp, Category.assoc]
    rw [hr' X, hr X, natL X ε.hom]

/-- Equivalent formal deformations have cohomologous linear terms: the linear terms of their
associators differ by the coboundary of the linear term `m` of the gauge, which is natural. -/
theorem isEquivalent_assoc_one {D D' : FormalDeformation C} (h : D.IsEquivalent D') :
    ∃ m : ∀ X Y : C, (X ⊗ Y ⟶ X ⊗ Y),
      (∀ (X₁ X₂ Y₁ Y₂ : C) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
        (f ⊗ₘ g) ≫ m Y₁ Y₂ = m X₁ X₂ ≫ (f ⊗ₘ g)) ∧
      ∀ X Y Z : C,
        m X Y ▷ Z ≫ (α_ X Y Z).hom + m (X ⊗ Y) Z ≫ (α_ X Y Z).hom + (D.assoc X Y Z).hom 1 =
          (D'.assoc X Y Z).hom 1 + (α_ X Y Z).hom ≫ X ◁ m Y Z +
            (α_ X Y Z).hom ≫ m X (Y ⊗ Z) := by
  obtain ⟨μ, ε, hμ, -, hnat, hassoc, -, -⟩ := h
  refine ⟨fun X Y => (μ X Y).hom 1, fun X₁ X₂ Y₁ Y₂ f g => ?_, fun X Y Z => ?_⟩
  · rw [← const_comp_apply, ← comp_const_apply, hnat]
  have h1 := congrFun (hassoc X Y Z) 1
  rw [comp_apply_one, comp_apply_one, comp_apply_one, comp_apply_one, comp_apply_zero,
    comp_apply_zero] at h1
  simp only [FormalExt.whiskerRight, FormalExt.whiskerLeft, hμ, D.assoc_zero, D'.assoc_zero,
    MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h1
  rw [Preadditive.comp_add] at h1
  calc (μ X Y).hom 1 ▷ Z ≫ (α_ X Y Z).hom + (μ (X ⊗ Y) Z).hom 1 ≫ (α_ X Y Z).hom +
        (D.assoc X Y Z).hom 1
      = (D.assoc X Y Z).hom 1 + (μ (X ⊗ Y) Z).hom 1 ≫ (α_ X Y Z).hom +
          (μ X Y).hom 1 ▷ Z ≫ (α_ X Y Z).hom := by abel
    _ = (α_ X Y Z).hom ≫ (μ X (Y ⊗ Z)).hom 1 + (α_ X Y Z).hom ≫ X ◁ (μ Y Z).hom 1 +
          (D'.assoc X Y Z).hom 1 := h1
    _ = _ := by abel

/-- Every preadditive monoidal category has a formal deformation with undeformed associator
whose unitors are the geometric series `λ + λ x + λ x² + …` and `ρ + ρ x + ρ x² + …`. -/
theorem exists_geometric_unitors (C : Type u) [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] :
    ∃ D : FormalDeformation C,
      (∀ (X Y Z : C) (n : ℕ), (D.assoc X Y Z).hom n = if n = 0 then (α_ X Y Z).hom else 0) ∧
      (∀ (X : C) (n : ℕ), (D.leftUnitor X).hom n = (λ_ X).hom) ∧
      ∀ (X : C) (n : ℕ), (D.rightUnitor X).hom n = (ρ_ X).hom :=
  ⟨{ assoc := fun X Y Z => constIso (α_ X Y Z)
     leftUnitor := fun X => sequenceIso (λ_ X)
     rightUnitor := fun X => sequenceIso (ρ_ X)
     assoc_naturality := fun f₁ f₂ f₃ => by
       simp only [constIso, ← const_comp, MonoidalCategory.associator_naturality]
     leftUnitor_naturality := fun f =>
       sequenceIso_naturality _ _ _ _ (MonoidalCategory.leftUnitor_naturality f)
     rightUnitor_naturality := fun f =>
       sequenceIso_naturality _ _ _ _ (MonoidalCategory.rightUnitor_naturality f)
     pentagon := fun W X Y Z => by
       simp only [constIso, whiskerLeft_const, whiskerRight_const, ← const_comp,
         MonoidalCategory.pentagon]
     triangle := fun X Y => by
       funext n
       rw [constIso, const_comp_apply]
       exact MonoidalCategory.triangle X Y },
    fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A formal deformation with undeformed associator and geometric series as unitors is
equivalent to the trivial deformation: the gauge is the identity on tensor products and
`1 - x` on the unit object. -/
theorem geometric_unitors_isEquivalent_trivial (D : FormalDeformation C)
    (ha : ∀ (X Y Z : C) (n : ℕ), (D.assoc X Y Z).hom n = if n = 0 then (α_ X Y Z).hom else 0)
    (hl : ∀ (X : C) (n : ℕ), (D.leftUnitor X).hom n = (λ_ X).hom)
    (hr : ∀ (X : C) (n : ℕ), (D.rightUnitor X).hom n = (ρ_ X).hom) :
    D.IsEquivalent (trivial C) := by
  refine ⟨fun X Y => Iso.refl _, (sequenceIso (Iso.refl (𝟙_ C))).symm, fun X Y => rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · intro X₁ X₂ Y₁ Y₂ f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro X Y Z
    simp only [Iso.refl_hom, FormalExt.whiskerRight_id, FormalExt.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    funext n
    exact ha X Y Z n
  · intro X
    simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
    have e : (D.leftUnitor X).hom =
        FormalExt.whiskerRight (sequenceIso (Iso.refl (𝟙_ C))).hom X ≫
          ((trivial C).leftUnitor X).hom := by
      funext n
      change _ = (FormalExt.whiskerRight (sequenceIso (Iso.refl (𝟙_ C))).hom X ≫
        const (λ_ X).hom) n
      rw [comp_const_apply, hl]
      simp [FormalExt.whiskerRight, sequenceIso_hom_apply]
    rw [e, ← Category.assoc, ← FormalExt.whiskerRight_comp, Iso.inv_hom_id,
      FormalExt.whiskerRight_id, Category.id_comp]
  · intro X
    simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp]
    have e : (D.rightUnitor X).hom =
        FormalExt.whiskerLeft X (sequenceIso (Iso.refl (𝟙_ C))).hom ≫
          ((trivial C).rightUnitor X).hom := by
      funext n
      change _ = (FormalExt.whiskerLeft X (sequenceIso (Iso.refl (𝟙_ C))).hom ≫
        const (ρ_ X).hom) n
      rw [comp_const_apply, hr]
      simp [FormalExt.whiskerLeft, sequenceIso_hom_apply]
    rw [e, ← Category.assoc, ← FormalExt.whiskerLeft_comp, Iso.inv_hom_id,
      FormalExt.whiskerLeft_id, Category.id_comp]

/-! ### The deformed tensor category -/

/-- A formal deformation makes the formal extension a monoidal category: the tensor product
of objects is that of `C`, series are tensored with objects coefficientwise, and the
constraints are the deformed ones. -/
@[reducible] def monoidalCategory (D : FormalDeformation C) :
    MonoidalCategory (FormalExt C) where
  tensorObj X Y := of (X.as ⊗ Y.as)
  whiskerLeft X Y₁ Y₂ f := FormalExt.whiskerLeft X.as (Y := Y₁.as) (Z := Y₂.as) f
  whiskerRight {X₁ X₂} f Y := FormalExt.whiskerRight (X := X₁.as) (Y := X₂.as) f Y.as
  tensorUnit := of (𝟙_ C)
  associator X Y Z := D.assoc X.as Y.as Z.as
  leftUnitor X := D.leftUnitor X.as
  rightUnitor X := D.rightUnitor X.as
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    change FormalExt.whiskerRight (𝟙 (of X.as)) Y.as ≫ FormalExt.whiskerLeft X.as (𝟙 (of Y.as)) =
      𝟙 (of (X.as ⊗ Y.as))
    rw [FormalExt.whiskerRight_id, FormalExt.whiskerLeft_id, Category.id_comp]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ :=
    FormalExt.tensor_comp (X₁ := X₁.as) (Y₁ := Y₁.as) (Z₁ := Z₁.as) (X₂ := X₂.as) (Y₂ := Y₂.as)
      (Z₂ := Z₂.as) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := FormalExt.whiskerLeft_id X.as Y.as
  id_whiskerRight X Y := FormalExt.whiskerRight_id X.as Y.as
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ :=
    FormalExt.assoc_naturality_series (fun X Y Z => (D.assoc X Y Z).hom) D.assoc_naturality
      (X₁ := X₁.as) (X₂ := X₂.as) (X₃ := X₃.as) (Y₁ := Y₁.as) (Y₂ := Y₂.as) (Y₃ := Y₃.as)
      f₁ f₂ f₃
  leftUnitor_naturality {X Y} f :=
    series_naturality (A := 𝟙_ C ⊗ X.as) (A' := X.as) (B := 𝟙_ C ⊗ Y.as) (B' := Y.as)
      (D.leftUnitor X.as).hom (D.leftUnitor Y.as).hom
      (FormalExt.whiskerLeft (𝟙_ C) (Y := X.as) (Z := Y.as) f) f
      (fun i => D.leftUnitor_naturality (f i))
  rightUnitor_naturality {X Y} f :=
    series_naturality (A := X.as ⊗ 𝟙_ C) (A' := X.as) (B := Y.as ⊗ 𝟙_ C) (B' := Y.as)
      (D.rightUnitor X.as).hom (D.rightUnitor Y.as).hom
      (FormalExt.whiskerRight (X := X.as) (Y := Y.as) f (𝟙_ C)) f
      (fun i => D.rightUnitor_naturality (f i))
  pentagon W X Y Z := D.pentagon W.as X.as Y.as Z.as
  triangle X Y := D.triangle X.as Y.as

/-- In the monoidal category of a formal deformation the associator is the deformed one, and
modulo `x` it is the associator of `C`. -/
theorem monoidalCategory_associator (D : FormalDeformation C) (X Y Z : C) :
    (monoidalCategory D).associator (of X) (of Y) (of Z) = D.assoc X Y Z ∧
      ((monoidalCategory D).associator (of X) (of Y) (of Z)).hom 0 = (α_ X Y Z).hom :=
  ⟨rfl, D.assoc_zero X Y Z⟩

/-- In the monoidal category of a formal deformation the unitors are the deformed ones, and
modulo `x` they are the unitors of `C`. -/
theorem monoidalCategory_unitors (D : FormalDeformation C) (X : C) :
    ((monoidalCategory D).leftUnitor (of X)).hom 0 = (λ_ X).hom ∧
      ((monoidalCategory D).rightUnitor (of X)).hom 0 = (ρ_ X).hom :=
  ⟨D.leftUnitor_zero X, D.rightUnitor_zero X⟩

/-- In the monoidal category of a formal deformation the tensor product of two constant
series is the constant series of the tensor product in `C`. -/
theorem monoidalCategory_tensorHom_const (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (monoidalCategory D).tensorHom (const f) (const g) =
      const (MonoidalCategoryStruct.tensorHom f g) := by
  change FormalExt.whiskerRight (const f) X₂ ≫ FormalExt.whiskerLeft Y₁ (const g) = _
  rw [whiskerRight_const, whiskerLeft_const, ← const_comp, ← MonoidalCategory.tensorHom_def]

/-- The tensor product of two series in the monoidal category of a formal deformation is the
Cauchy product of the tensor products of their coefficients. -/
theorem monoidalCategory_tensorHom_apply (D : FormalDeformation C) {X₁ Y₁ X₂ Y₂ : C}
    (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) (n : ℕ) :
    (monoidalCategory D).tensorHom f g n =
      ∑ p ∈ Finset.antidiagonal n, MonoidalCategoryStruct.tensorHom (f p.1) (g p.2) := by
  change (FormalExt.whiskerRight f X₂ ≫ FormalExt.whiskerLeft Y₁ g) n = _
  rw [FormalExt.comp_apply]
  apply Finset.sum_congr rfl
  intro p _
  exact (MonoidalCategory.tensorHom_def (f p.1) (g p.2)).symm

/-! ### Equivalences as monoidal functors -/

/-- Two formal deformations are equivalent exactly when the identity functor of the formal
extension is a monoidal functor, in the sense of Mathlib, from the one deformed monoidal category to
the other, with structure maps that are identities modulo `x`. -/
theorem isEquivalent_iff_exists_monoidal (D D' : FormalDeformation C) :
    D.IsEquivalent D' ↔
      ∃ m : @Functor.Monoidal (FormalExt C) _ (monoidalCategory D) (FormalExt C) _
          (monoidalCategory D') (𝟭 (FormalExt C)),
        (@Functor.LaxMonoidal.ε _ _ (monoidalCategory D) _ _ (monoidalCategory D')
          (𝟭 (FormalExt C)) m.toLaxMonoidal : of (𝟙_ C) ⟶ of (𝟙_ C)) 0 = 𝟙 (𝟙_ C) ∧
        ∀ X Y : C, (@Functor.LaxMonoidal.μ _ _ (monoidalCategory D) _ _ (monoidalCategory D')
          (𝟭 (FormalExt C)) m.toLaxMonoidal (of X) (of Y) : of (X ⊗ Y) ⟶ of (X ⊗ Y)) 0 =
            𝟙 (X ⊗ Y) := by
  constructor
  · rintro ⟨μ, ε, hμ, hε, hnat, hassoc, hl, hr⟩
    let h : @Functor.CoreMonoidal (FormalExt C) _ (monoidalCategory D) (FormalExt C) _
        (monoidalCategory D') (𝟭 (FormalExt C)) :=
      @Functor.CoreMonoidal.mk (FormalExt C) _ (monoidalCategory D) (FormalExt C) _
        (monoidalCategory D') (𝟭 (FormalExt C)) ε (fun X Y => μ X.as Y.as)
        (fun {X Y} f X' => natural_whiskerRight (fun X Y => (μ X Y).hom) hnat
          (X := X.as) (Y := Y.as) f X'.as)
        (fun {X Y} X' f => natural_whiskerLeft (fun X Y => (μ X Y).hom) hnat X'.as
          (Y := X.as) (Z := Y.as) f)
        (fun X Y Z => hassoc X.as Y.as Z.as) (fun X => hl X.as) (fun X => hr X.as)
    exact ⟨@Functor.CoreMonoidal.toMonoidal _ _ (monoidalCategory D) _ _ (monoidalCategory D') _ h,
      hε, hμ⟩
  · rintro ⟨m, hε, hμ⟩
    refine ⟨fun X Y => @Functor.Monoidal.μIso _ _ (monoidalCategory D) _ _ (monoidalCategory D')
        (𝟭 (FormalExt C)) m (of X) (of Y),
      @Functor.Monoidal.εIso _ _ (monoidalCategory D) _ _ (monoidalCategory D')
        (𝟭 (FormalExt C)) m, hμ, hε, fun {X₁ X₂ Y₁ Y₂} f g => ?_, fun X Y Z => ?_, fun X => ?_,
      fun X => ?_⟩
    · have h := @Functor.LaxMonoidal.μ_natural _ _ (monoidalCategory D) _ _ (monoidalCategory D')
        (𝟭 (FormalExt C)) m.toLaxMonoidal _ _ _ _ (const f) (const g)
      exact (congrArg (· ≫ _) (monoidalCategory_tensorHom_const D' f g).symm).trans
        (h.trans (congrArg (_ ≫ ·) (monoidalCategory_tensorHom_const D f g)))
    · exact @Functor.LaxMonoidal.associativity _ _ (monoidalCategory D) _ _ (monoidalCategory D')
        (𝟭 (FormalExt C)) m.toLaxMonoidal (of X) (of Y) (of Z)
    · exact @Functor.LaxMonoidal.left_unitality _ _ (monoidalCategory D) _ _ (monoidalCategory D')
        (𝟭 (FormalExt C)) m.toLaxMonoidal (of X)
    · exact @Functor.LaxMonoidal.right_unitality _ _ (monoidalCategory D) _ _ (monoidalCategory D')
        (𝟭 (FormalExt C)) m.toLaxMonoidal (of X)

/-! ### The constant series as a strict monoidal inclusion -/

/-- The inclusion of `C` in its formal extension: a morphism goes to its constant series. -/
@[reducible] def constFunctor (C : Type u) [Category.{v} C] [Preadditive C] :
    C ⥤ FormalExt C where
  obj X := of X
  map f := const f
  map_id _ := rfl
  map_comp f g := const_comp f g

/-- The constant series are a strict monoidal inclusion of `C` in the formal extension with the
monoidal structure of the formal deformation `D`: the inclusion functor has a monoidal
structure whose unit and tensor comparison morphisms are identities. -/
def IsStrictInclusion (D : FormalDeformation C) : Prop :=
  ∃ m : @Functor.Monoidal C _ _ (FormalExt C) _ (monoidalCategory D) (constFunctor C),
    @Functor.LaxMonoidal.ε C _ _ (FormalExt C) _ (monoidalCategory D) (constFunctor C)
        m.toLaxMonoidal = 𝟙 (of (𝟙_ C)) ∧
      ∀ X Y : C, @Functor.LaxMonoidal.μ C _ _ (FormalExt C) _ (monoidalCategory D)
        (constFunctor C) m.toLaxMonoidal X Y = 𝟙 (of (X ⊗ Y))

/-- For the trivial deformation the constant series are a strict monoidal inclusion of `C` in
the deformed formal extension. -/
theorem trivial_isStrictInclusion (C : Type u) [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] : IsStrictInclusion (trivial C) := by
  let _ := monoidalCategory (trivial C)
  let h : (constFunctor C).CoreMonoidal :=
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => by
        change FormalExt.whiskerRight (const f) X' ≫ 𝟙 _ = 𝟙 _ ≫ const (f ▷ X')
        rw [Category.comp_id, Category.id_comp, whiskerRight_const]
      μIso_hom_natural_right := fun {X Y} X' f => by
        change FormalExt.whiskerLeft X' (const f) ≫ 𝟙 _ = 𝟙 _ ≫ const (X' ◁ f)
        rw [Category.comp_id, Category.id_comp, whiskerLeft_const]
      associativity := fun X Y Z => by
        change FormalExt.whiskerRight (𝟙 (of (X ⊗ Y))) Z ≫ 𝟙 _ ≫ const (α_ X Y Z).hom =
          const (α_ X Y Z).hom ≫ FormalExt.whiskerLeft X (𝟙 (of (Y ⊗ Z))) ≫ 𝟙 _
        rw [FormalExt.whiskerRight_id, FormalExt.whiskerLeft_id, Category.id_comp,
          Category.id_comp, Category.comp_id, Category.comp_id]
      left_unitality := fun X => by
        change const (λ_ X).hom = FormalExt.whiskerRight (𝟙 (of (𝟙_ C))) X ≫ 𝟙 _ ≫
          const (λ_ X).hom
        rw [FormalExt.whiskerRight_id, Category.id_comp, Category.id_comp]
      right_unitality := fun X => by
        change const (ρ_ X).hom = FormalExt.whiskerLeft X (𝟙 (of (𝟙_ C))) ≫ 𝟙 _ ≫
          const (ρ_ X).hom
        rw [FormalExt.whiskerLeft_id, Category.id_comp, Category.id_comp] }
  exact ⟨h.toMonoidal, rfl, fun X Y => rfl⟩

/-- Only the constraints of the trivial deformation make the constant series a strict monoidal
inclusion: a formal deformation with this property has the associator and the unitors of the
trivial deformation. -/
theorem eq_trivial_of_isStrictInclusion (D : FormalDeformation C) (h : IsStrictInclusion D) :
    (∀ X Y Z : C, (D.assoc X Y Z).hom = ((trivial C).assoc X Y Z).hom) ∧
      (∀ X : C, (D.leftUnitor X).hom = ((trivial C).leftUnitor X).hom) ∧
      ∀ X : C, (D.rightUnitor X).hom = ((trivial C).rightUnitor X).hom := by
  obtain ⟨m, hε, hμ⟩ := h
  refine ⟨fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩
  · have h1 := @Functor.LaxMonoidal.associativity C _ _ (FormalExt C) _ (monoidalCategory D)
      (constFunctor C) m.toLaxMonoidal X Y Z
    rw [hμ, hμ, hμ, hμ] at h1
    change FormalExt.whiskerRight (𝟙 (of (X ⊗ Y))) Z ≫ 𝟙 _ ≫ const (α_ X Y Z).hom =
      (D.assoc X Y Z).hom ≫ FormalExt.whiskerLeft X (𝟙 (of (Y ⊗ Z))) ≫ 𝟙 _ at h1
    rw [FormalExt.whiskerRight_id, FormalExt.whiskerLeft_id, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id] at h1
    exact h1.symm
  · have h1 := @Functor.LaxMonoidal.left_unitality C _ _ (FormalExt C) _ (monoidalCategory D)
      (constFunctor C) m.toLaxMonoidal X
    rw [hε, hμ] at h1
    change (D.leftUnitor X).hom = FormalExt.whiskerRight (𝟙 (of (𝟙_ C))) X ≫ 𝟙 _ ≫
      const (λ_ X).hom at h1
    rw [FormalExt.whiskerRight_id, Category.id_comp, Category.id_comp] at h1
    exact h1
  · have h1 := @Functor.LaxMonoidal.right_unitality C _ _ (FormalExt C) _ (monoidalCategory D)
      (constFunctor C) m.toLaxMonoidal X
    rw [hε, hμ] at h1
    change (D.rightUnitor X).hom = FormalExt.whiskerLeft X (𝟙 (of (𝟙_ C))) ≫ 𝟙 _ ≫
      const (ρ_ X).hom at h1
    rw [FormalExt.whiskerLeft_id, Category.id_comp, Category.id_comp] at h1
    exact h1

end General

/-! ### Vector spaces: a deformation of the unitors -/

/-- The category of vector spaces over `ℚ` has a formal deformation that differs from the
trivial one (its left unitor at the unit object has a linear term) and is equivalent to
it. -/
theorem moduleCat_exists_ne_trivial :
    ∃ D : FormalDeformation (ModuleCat.{0} ℚ),
      (D.leftUnitor (𝟙_ (ModuleCat.{0} ℚ))).hom 1 ≠ 0 ∧
      ((trivial (ModuleCat.{0} ℚ)).leftUnitor (𝟙_ (ModuleCat.{0} ℚ))).hom 1 = 0 ∧
      D.IsEquivalent (trivial (ModuleCat.{0} ℚ)) := by
  obtain ⟨D, ha, hl, hr⟩ := exists_geometric_unitors (ModuleCat.{0} ℚ)
  refine ⟨D, ?_, rfl, geometric_unitors_isEquivalent_trivial D ha hl hr⟩
  rw [hl]
  intro h
  have h2 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    rw [← (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv_hom_id, h, Limits.comp_zero]
  have h3 := congrArg (fun f => f.hom (1 : ℚ)) h2
  simp at h3
  exact one_ne_zero (α := ℚ) h3

/-- Strictness of the inclusion is not invariant under equivalence: the category of vector
spaces over `ℚ` has a formal deformation that is equivalent to the trivial one and for which
the constant series are not a strict monoidal inclusion. -/
theorem moduleCat_exists_not_isStrictInclusion :
    ∃ D : FormalDeformation (ModuleCat.{0} ℚ),
      D.IsEquivalent (trivial (ModuleCat.{0} ℚ)) ∧ ¬ IsStrictInclusion D := by
  obtain ⟨D, h1, h0, he⟩ := moduleCat_exists_ne_trivial
  refine ⟨D, he, fun h => h1 ?_⟩
  rw [(eq_trivial_of_isStrictInclusion D h).2.1 (𝟙_ (ModuleCat.{0} ℚ))]
  exact h0

/-! ### Deformations of graded points, computed by power series -/

/-- In the category of graded points the associator of the trivial deformation has power
series `1`. -/
theorem series_trivial_assoc {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (x y z : GradedPt k deg) :
    series ((trivial (GradedPt k deg)).assoc x y z).hom = 1 := by
  change series (const (α_ x y z).hom) = 1
  rw [series_const, val_associator_hom, map_one]

/-- In the category of graded points the left unitor of the trivial deformation has power
series `1`. -/
theorem series_trivial_leftUnitor {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (x : GradedPt k deg) :
    series ((trivial (GradedPt k deg)).leftUnitor x).hom = 1 := by
  change series (const (λ_ x).hom) = 1
  rw [series_const, val_leftUnitor_hom, map_one]

/-- In the category of graded points the right unitor of the trivial deformation has power
series `1`. -/
theorem series_trivial_rightUnitor {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (x : GradedPt k deg) :
    series ((trivial (GradedPt k deg)).rightUnitor x).hom = 1 := by
  change series (const (ρ_ x).hom) = 1
  rw [series_const, val_rightUnitor_hom, map_one]

/-- The power series of the associator of a deformation of graded points has constant
coefficient `1`. -/
theorem constantCoeff_series_assoc {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (D : FormalDeformation (GradedPt k deg)) (x y z : GradedPt k deg) :
    PowerSeries.constantCoeff (series (D.assoc x y z).hom) = 1 := by
  rw [constantCoeff_series, D.assoc_zero, val_associator_hom]

/-- The power series of the unitors of a deformation of graded points have constant
coefficient `1`. -/
theorem constantCoeff_series_unitors {k : Type} [CommRing k] {O M : Type} [Monoid O]
    [Monoid M] {deg : O →* M} (D : FormalDeformation (GradedPt k deg)) (x : GradedPt k deg) :
    PowerSeries.constantCoeff (series (D.leftUnitor x).hom) = 1 ∧
      PowerSeries.constantCoeff (series (D.rightUnitor x).hom) = 1 := by
  rw [constantCoeff_series, constantCoeff_series, D.leftUnitor_zero, D.rightUnitor_zero,
    val_leftUnitor_hom, val_rightUnitor_hom]
  exact ⟨rfl, rfl⟩

/-- The pentagon identity of a deformation of graded points is the cocycle identity for the
power series of its associator. -/
theorem series_assoc_cocycle {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (D : FormalDeformation (GradedPt k deg)) (w x y z : GradedPt k deg) :
    series (D.assoc w x y).hom * series (D.assoc w (x ⊗ y) z).hom * series (D.assoc x y z).hom =
      series (D.assoc (w ⊗ x) y z).hom * series (D.assoc w x (y ⊗ z)).hom := by
  have h := congrArg series (D.pentagon w x y z)
  rw [series_comp, series_comp, series_comp, series_whiskerLeft, series_whiskerRight] at h
  rw [← h, mul_assoc]

/-- The triangle identity of a deformation of graded points, in power series. -/
theorem series_assoc_triangle {k : Type} [CommRing k] {O M : Type} [Monoid O] [Monoid M]
    {deg : O →* M} (D : FormalDeformation (GradedPt k deg)) (x y : GradedPt k deg) :
    series (D.assoc x (𝟙_ (GradedPt k deg)) y).hom * series (D.leftUnitor y).hom =
      series (D.rightUnitor x).hom := by
  have h := congrArg series (D.triangle x y)
  rw [series_comp, series_whiskerLeft, series_whiskerRight] at h
  exact h

/-- Conversely, power series with constant coefficient `1` that depend only on the degrees
of the objects and satisfy the cocycle and triangle identities are the constraints of a
formal deformation of graded points. -/
theorem exists_deformation_of_series {k : Type} [CommRing k] {O M : Type} [Monoid O]
    [Monoid M] {deg : O →* M}
    (a : GradedPt k deg → GradedPt k deg → GradedPt k deg → (PowerSeries k)ˣ)
    (l r : GradedPt k deg → (PowerSeries k)ˣ)
    (ha : ∀ x y z, PowerSeries.constantCoeff (a x y z : PowerSeries k) = 1)
    (hl : ∀ x, PowerSeries.constantCoeff (l x : PowerSeries k) = 1)
    (hr : ∀ x, PowerSeries.constantCoeff (r x : PowerSeries k) = 1)
    (hanat : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : GradedPt k deg, degree x₁ = degree y₁ →
      degree x₂ = degree y₂ → degree x₃ = degree y₃ → a x₁ x₂ x₃ = a y₁ y₂ y₃)
    (hlnat : ∀ x y : GradedPt k deg, degree x = degree y → l x = l y)
    (hrnat : ∀ x y : GradedPt k deg, degree x = degree y → r x = r y)
    (hpent : ∀ w x y z : GradedPt k deg,
      a w x y * a w (x ⊗ y) z * a x y z = a (w ⊗ x) y z * a w x (y ⊗ z))
    (htri : ∀ x y : GradedPt k deg, a x (𝟙_ (GradedPt k deg)) y * l y = r x) :
    ∃ D : FormalDeformation (GradedPt k deg),
      (∀ x y z, series (D.assoc x y z).hom = a x y z) ∧
      (∀ x, series (D.leftUnitor x).hom = l x) ∧ ∀ x, series (D.rightUnitor x).hom = r x :=
  ⟨{ assoc := assocIso a
     leftUnitor := leftUnitorIso l
     rightUnitor := rightUnitorIso r
     assoc_zero := fun x y z => assocIso_hom_zero a x y z (ha x y z)
     leftUnitor_zero := fun x => leftUnitorIso_hom_zero l x (hl x)
     rightUnitor_zero := fun x => rightUnitorIso_hom_zero r x (hr x)
     assoc_naturality := fun f₁ f₂ f₃ => assocIso_naturality a hanat f₁ f₂ f₃
     leftUnitor_naturality := fun f => leftUnitorIso_naturality l hlnat f
     rightUnitor_naturality := fun f => rightUnitorIso_naturality r hrnat f
     pentagon := assocIso_pentagon a hpent
     triangle := assocIso_triangle a l r htri },
    series_assocIso_hom a, series_leftUnitorIso_hom l, series_rightUnitorIso_hom r⟩

/-- Every family of power series `m` with constant coefficient `1`, indexed by pairs of degrees, is
a gauge: some formal deformation of the graded points is equivalent to the trivial one through `m`.
Its unitors are the inverses of `m 1 a` and `m a 1` at an object of degree `a`, so they may vary
with the object. -/
theorem exists_isEquivalent_trivial_of_gauge {O M : Type} [Monoid O] [Monoid M] {deg : O →* M}
    (m : M → M → (PowerSeries ℚ)ˣ)
    (hm : ∀ a b, PowerSeries.constantCoeff (m a b : PowerSeries ℚ) = 1) :
    ∃ D : FormalDeformation (GradedPt ℚ deg), D.IsEquivalent (trivial (GradedPt ℚ deg)) ∧
      ∀ x, series (D.leftUnitor x).hom * m 1 (degree x) = 1 ∧
        series (D.rightUnitor x).hom * m (degree x) 1 = 1 := by
  have hinv (u : (PowerSeries ℚ)ˣ) (hu : PowerSeries.constantCoeff (u : PowerSeries ℚ) = 1) :
      PowerSeries.constantCoeff ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 := by
    have h := congrArg PowerSeries.constantCoeff u.mul_inv
    rwa [map_mul, hu, one_mul, map_one] at h
  have hcocycle {G : Type} [CommGroup G] (a b c d e f g h i j : G) :
      a * b * (c * d)⁻¹ * (e * f * (b * g)⁻¹) * (h * i * (a * e)⁻¹) =
        h * j * (d * g)⁻¹ * (i * f * (c * j)⁻¹) :=
    Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
  obtain ⟨D, ha, hl, hr⟩ := exists_deformation_of_series (k := ℚ) (deg := deg)
    (fun x y z => m (degree y) (degree z) * m (degree x) (degree y * degree z) *
      (m (degree x) (degree y) * m (degree x * degree y) (degree z))⁻¹)
    (fun x => (m 1 (degree x))⁻¹) (fun x => (m (degree x) 1)⁻¹)
    (fun x y z => by
      simp only [Units.val_mul, mul_inv, map_mul, hm, hinv _ (hm _ _), mul_one])
    (fun x => hinv _ (hm _ _)) (fun x => hinv _ (hm _ _))
    (fun x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃ => by simp only [h₁, h₂, h₃])
    (fun x y h => by simp only [h]) (fun x y h => by simp only [h])
    (fun w x y z => by
      simp only [degree_tensorObj, mul_assoc (G := M)]
      exact hcocycle _ _ _ _ _ _ _ _ _ _)
    (fun x y => by
      simp only [degree_tensorUnit, one_mul, mul_one]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel))
  refine ⟨D, ⟨fun x y => seriesIso rfl (m (degree x) (degree y)), Iso.refl _, fun x y => ?_, rfl,
    fun {x₁ x₂ y₁ y₂} f g => series_ext ?_, fun x y z => series_ext ?_,
    fun x => series_ext ?_, fun x => series_ext ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · rw [seriesIso_hom_zero, hm]
    rfl
  · rw [series_comp, series_comp, series_const, series_seriesIso_hom, series_seriesIso_hom,
      val_tensorHom]
    by_cases h₁ : degree x₁ = degree y₁
    · by_cases h₂ : degree x₂ = degree y₂
      · rw [h₁, h₂, mul_comm]
      · rw [val_eq_zero g h₂]
        simp
    · rw [val_eq_zero f h₁]
      simp
  · rw [series_comp, series_comp, series_comp, series_comp, series_whiskerRight,
      series_whiskerLeft, series_seriesIso_hom, series_seriesIso_hom, series_seriesIso_hom,
      series_seriesIso_hom, series_trivial_assoc, ha, one_mul, degree_tensorObj, degree_tensorObj,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val
      (Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel))
  · rw [series_comp, series_comp, series_whiskerRight, series_trivial_leftUnitor,
      series_seriesIso_hom, Iso.refl_hom, series_id, hl, one_mul, degree_tensorUnit, Units.mul_inv]
  · rw [series_comp, series_comp, series_whiskerLeft, series_trivial_rightUnitor,
      series_seriesIso_hom, Iso.refl_hom, series_id, hr, one_mul, degree_tensorUnit, Units.mul_inv]
  · rw [hl, Units.inv_mul]
  · rw [hr, Units.inv_mul]

/-! ### One object: every deformation is trivial -/

/-- With a single object (graded points over the trivial monoid) the associator of every
formal deformation is undeformed. -/
theorem unit_series_assoc (D : FormalDeformation (GradedPt ℚ (MonoidHom.id Unit)))
    (x y z : GradedPt ℚ (MonoidHom.id Unit)) : series (D.assoc x y z).hom = 1 := by
  have h := series_assoc_cocycle D x x x x
  have e : ∀ p q r : GradedPt ℚ (MonoidHom.id Unit),
      series (D.assoc p q r).hom = series (D.assoc x x x).hom := by
    intro p q r
    rw [obj_eq p x, obj_eq q x, obj_eq r x]
  rw [e x (x ⊗ x) x, e (x ⊗ x) x x, e x x (x ⊗ x)] at h
  rw [e x y z]
  have hu := series_hom_mul_inv (D.assoc x x x)
  calc series (D.assoc x x x).hom
      = series (D.assoc x x x).hom * series (D.assoc x x x).hom * series (D.assoc x x x).hom *
          (series (D.assoc x x x).inv * series (D.assoc x x x).inv) := by
        linear_combination (-(series (D.assoc x x x).hom * series (D.assoc x x x).hom *
          series (D.assoc x x x).inv) - series (D.assoc x x x).hom) * hu
    _ = series (D.assoc x x x).hom * series (D.assoc x x x).hom *
          (series (D.assoc x x x).inv * series (D.assoc x x x).inv) := by rw [h]
    _ = 1 := by
        linear_combination (series (D.assoc x x x).hom * series (D.assoc x x x).inv + 1) * hu

/-- With a single object the two unitors of a formal deformation have the same power
series. -/
theorem unit_series_unitors (D : FormalDeformation (GradedPt ℚ (MonoidHom.id Unit)))
    (x y : GradedPt ℚ (MonoidHom.id Unit)) :
    series (D.leftUnitor x).hom = series (D.rightUnitor y).hom := by
  have h := series_assoc_triangle D y x
  rw [unit_series_assoc, one_mul] at h
  exact h

/-- With a single object every formal deformation is equivalent to the trivial one. -/
theorem unit_isEquivalent_trivial (D : FormalDeformation (GradedPt ℚ (MonoidHom.id Unit))) :
    D.IsEquivalent (trivial (GradedPt ℚ (MonoidHom.id Unit))) := by
  refine ⟨fun X Y => Iso.refl _,
    seriesIso rfl (seriesUnit (D.leftUnitor (𝟙_ (GradedPt ℚ (MonoidHom.id Unit)))))⁻¹,
    fun X Y => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · apply GradedPt.hom_ext
    rw [← constantCoeff_series, series_seriesIso_hom]
    have h1 := (constantCoeff_series_unitors D (𝟙_ (GradedPt ℚ (MonoidHom.id Unit)))).1
    have h2 := congrArg PowerSeries.constantCoeff
      (series_hom_mul_inv (D.leftUnitor (𝟙_ (GradedPt ℚ (MonoidHom.id Unit)))))
    rw [map_mul, h1, one_mul, map_one] at h2
    exact h2
  · intro X₁ X₂ Y₁ Y₂ f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro X Y Z
    apply series_ext
    simp only [Iso.refl_hom, FormalExt.whiskerRight_id, FormalExt.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    rw [unit_series_assoc, series_trivial_assoc]
  · intro X
    apply series_ext
    rw [series_comp, series_comp, series_whiskerRight, series_seriesIso_hom,
      series_trivial_leftUnitor, Iso.refl_hom, series_id, one_mul,
      obj_eq X (𝟙_ (GradedPt ℚ (MonoidHom.id Unit)))]
    exact (series_inv_mul_hom (D.leftUnitor (𝟙_ (GradedPt ℚ (MonoidHom.id Unit))))).symm
  · intro X
    apply series_ext
    rw [series_comp, series_comp, series_whiskerLeft, series_seriesIso_hom,
      series_trivial_rightUnitor, Iso.refl_hom, series_id, one_mul,
      ← unit_series_unitors D (𝟙_ (GradedPt ℚ (MonoidHom.id Unit))) X]
    exact (series_inv_mul_hom (D.leftUnitor (𝟙_ (GradedPt ℚ (MonoidHom.id Unit))))).symm

/-! ### One degree: isomorphic objects have the same associators -/

/-- If all objects are isomorphic (graded points of a single degree, over any monoid of objects),
the associator of every formal deformation is undeformed. -/
theorem series_assoc_eq_one_of_subsingleton {O : Type} [Monoid O]
    (D : FormalDeformation (GradedPt ℚ (1 : O →* Unit))) (x y z : GradedPt ℚ (1 : O →* Unit)) :
    series (D.assoc x y z).hom = 1 :=
  series_eq_one_of_natural D.assoc_naturality x y z (D.pentagon x x x x)

/-! ### A deformation that is not equivalent to the trivial one -/

/-- The graded points over `ℕ³` have a formal deformation whose associator has the power
series `(1 + X) ^ (a₁ b₂ c₃)` at the objects `a`, `b`, `c`, with undeformed unitors. -/
theorem cube_exists :
    ∃ D : FormalDeformation (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ)))),
      (∀ x y z, series (D.assoc x y z).hom = (1 + PowerSeries.X) ^ cubeExp x y z) ∧
      (∀ x, series (D.leftUnitor x).hom = 1) ∧ ∀ x, series (D.rightUnitor x).hom = 1 := by
  obtain ⟨D, h1, h2, h3⟩ := exists_deformation_of_series
    (k := ℚ) (deg := MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ)))
    (fun x y z => cubeSeries ℚ x y z) (fun _ => 1) (fun _ => 1)
    (fun x y z => constantCoeff_cubeSeries x y z) (fun _ => by simp) (fun _ => by simp)
    (fun x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃ => by
      have e₁ : x₁ = y₁ := h₁
      have e₂ : x₂ = y₂ := h₂
      have e₃ : x₃ = y₃ := h₃
      rw [e₁, e₂, e₃])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun w x y z => cubeSeries_pentagon w x y z)
    (fun x y => by
      rw [mul_one]
      exact cubeSeries_one_mid x y)
  exact ⟨D, fun x y z => (h1 x y z).trans (val_cubeSeries x y z), fun x => by rw [h2]; rfl,
    fun x => by rw [h3]; rfl⟩

/-- A formal deformation of the graded points over `ℕ³` whose associator has the power
series `(1 + X) ^ (a₁ b₂ c₃)` is not equivalent to the trivial deformation. -/
theorem cube_not_isEquivalent_trivial
    (D : FormalDeformation (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ)))))
    (hD : ∀ x y z, series (D.assoc x y z).hom = (1 + PowerSeries.X) ^ cubeExp x y z) :
    ¬ D.IsEquivalent (trivial (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ))))) := by
  rintro ⟨μ, ε, -, -, -, hassoc, -, -⟩
  have key : ∀ x y z : GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ))),
      series (μ x y).hom * series (μ (x ⊗ y) z).hom * (1 + PowerSeries.X) ^ cubeExp x y z =
        series (μ y z).hom * series (μ x (y ⊗ z)).hom := by
    intro x y z
    have h := congrArg series (hassoc x y z)
    rw [series_comp, series_comp, series_comp, series_comp, series_whiskerLeft,
      series_whiskerRight, series_trivial_assoc, hD, one_mul, ← mul_assoc] at h
    exact h
  refine cubeSeries_not_coboundary (k := ℚ) (fun x y => seriesUnit (μ x y)) ?_
  intro x y z
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, val_cubeSeries]
  exact key x y z

/-- Gauges are natural, so pulling the cube deformation back along a surjective grading does
not trivialise it: on graded points whose degrees exhaust `ℕ³`, a deformation with associator
`(1 + X) ^ (a₁ b₂ c₃)` in the degrees is not equivalent to the trivial one. -/
theorem cube_pullback_not_isEquivalent_trivial {O : Type} [Monoid O]
    (deg : O →* Multiplicative (ℕ × ℕ × ℕ)) (hdeg : Function.Surjective deg)
    (D : FormalDeformation (GradedPt ℚ deg))
    (hD : ∀ x y z, series (D.assoc x y z).hom =
      (1 + PowerSeries.X) ^ cubeExp (degree x) (degree y) (degree z)) :
    ¬ D.IsEquivalent (trivial (GradedPt ℚ deg)) := by
  rintro ⟨μ, ε, -, -, hnat, hassoc, -, -⟩
  have hμ : ∀ {x₁ x₂ y₁ y₂ : GradedPt ℚ deg}, degree x₁ = degree y₁ → degree x₂ = degree y₂ →
      seriesUnit (μ x₁ x₂) = seriesUnit (μ y₁ y₂) := by
    intro x₁ x₂ y₁ y₂ h₁ h₂
    have h := congrArg series (hnat (scalarHom h₁ 1) (scalarHom h₂ 1))
    rw [series_comp, series_comp, series_const, val_tensorHom, val_scalarHom, val_scalarHom,
      one_mul, map_one, one_mul, mul_one] at h
    exact Units.ext h.symm
  obtain ⟨s, hs⟩ : ∃ s : Multiplicative (ℕ × ℕ × ℕ) → GradedPt ℚ deg, ∀ a, degree (s a) = a :=
    ⟨fun a => (hdeg a).choose, fun a => (hdeg a).choose_spec⟩
  refine cubeSeries_not_coboundary (k := ℚ) (fun a b => seriesUnit (μ (s a) (s b))) ?_
  intro a b c
  have h := congrArg series (hassoc (s a) (s b) (s c))
  rw [series_comp, series_comp, series_comp, series_comp, series_whiskerLeft,
    series_whiskerRight, series_trivial_assoc, hD, one_mul, ← mul_assoc, hs, hs, hs] at h
  rw [hμ (x₁ := s (a * b)) (x₂ := s c) (y₁ := s a ⊗ s b) (y₂ := s c)
      (by rw [hs, degree_tensorObj, hs, hs]) rfl,
    hμ (x₁ := s a) (x₂ := s (b * c)) (y₁ := s a) (y₂ := s b ⊗ s c)
      rfl (by rw [hs, degree_tensorObj, hs, hs])]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, val_cubeSeries]
  exact h

/-- Not every formal deformation is equivalent to the trivial one. -/
theorem exists_not_isEquivalent_trivial :
    ∃ D : FormalDeformation (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ)))),
      ¬ D.IsEquivalent (trivial (GradedPt ℚ (MonoidHom.id (Multiplicative (ℕ × ℕ × ℕ))))) := by
  obtain ⟨D, hD, -, -⟩ := cube_exists
  exact ⟨D, cube_not_isEquivalent_trivial D hD⟩

/-- Some preadditive monoidal category has a formal deformation that is not equivalent to
its trivial deformation. -/
theorem exists_category_not_isEquivalent_trivial :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (D : FormalDeformation C), ¬ D.IsEquivalent (trivial C) := by
  obtain ⟨D, hD⟩ := exists_not_isEquivalent_trivial
  exact ⟨_, _, _, _, _, D, hD⟩

end Sanity

end FormalDeformation

end TensorCat
