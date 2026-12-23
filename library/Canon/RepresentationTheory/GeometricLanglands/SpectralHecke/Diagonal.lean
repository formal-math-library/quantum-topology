import Canon.RepresentationTheory.GeometricLanglands.Satake.Action
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe w u v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory hiding tensorHom_def
open MonoidalCategory BraidedCategory Limits

namespace AlgebraicGeometry

section Prod

variable (𝒟 : Type u₁) [Category.{v₁} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]
  (ℰ : Type u₂) [Category.{v₂} ℰ] [MonoidalCategory ℰ] [BraidedCategory ℰ]

/-- The componentwise braiding of `𝒟 × ℰ`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
scoped instance prodBraidedCategory : BraidedCategory (𝒟 × ℰ) where
  braiding X Y := Iso.prod (β_ X.1 Y.1) (β_ X.2 Y.2)
  braiding_naturality_right X _ _ f :=
    Prod.ext (braiding_naturality_right X.1 f.1) (braiding_naturality_right X.2 f.2)
  braiding_naturality_left f Z :=
    Prod.ext (braiding_naturality_left f.1 Z.1) (braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z :=
    Prod.ext (hexagon_forward X.1 Y.1 Z.1) (hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z :=
    Prod.ext (hexagon_reverse X.1 Y.1 Z.1) (hexagon_reverse X.2 Y.2 Z.2)

end Prod

/-- In a symmetric `𝒟` the tensor product `⊗ : 𝒟 × 𝒟 ⥤ 𝒟` is a braided functor.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
scoped instance tensorBraided (𝒟 : Type u₁) [Category.{v₁} 𝒟] [MonoidalCategory 𝒟]
    [SymmetricCategory 𝒟] : (MonoidalCategory.tensor 𝒟).Braided where
  braided X Y := by
    obtain ⟨X₁, X₂⟩ := X
    obtain ⟨Y₁, Y₂⟩ := Y
    have h : tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
        (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
      calc _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ (β_ X₁ Y₁).hom ▷ X₂ ▷ Y₂ ⊗≫
            Y₁ ◁ X₁ ◁ (β_ X₂ Y₂).hom ⊗≫ 𝟙 _ := by
              rw [tensorHom_def]; simp only [tensorμ]; monoidal
        _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ (β_ X₁ Y₁).hom ▷ X₂ ▷ Y₂ ⊗≫
            Y₁ ◁ X₁ ◁ (β_ X₂ Y₂).hom ⊗≫ Y₁ ◁ ((β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom) ▷ X₂ ⊗≫
              𝟙 _ := by
              rw [SymmetricCategory.symmetry]; monoidal
        _ = _ := by
              simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom]; monoidal
    exact h

section Braided

variable (𝒟 : Type u₁) [Category.{v₁} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]
  (P : Type u) [DecidableEq P]

/-- A factorization category over the discrete Ran space of `P` with values in a
braided `𝒟` (the strict, monoidal carrier; compare the lax `SSet.FactorizationCategory`): for
every finite `S ⊆ P` a category `C_S`, for disjoint `S`, `T` with `S ∪ T = U` an isomorphism
`C_S ⊗ C_T ≅ C_U`, and `C_∅ ≅ Vect`, associative, unital and commutative.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
structure MonoidalFactorizationCategory where
  /-- The category `C_S` over `S`. -/
  obj : Finset P → 𝒟
  /-- The factorization isomorphism `C_S ⊗ C_T ≅ C_{S ∪ T}`. -/
  fact (S T U : Finset P) (h : Disjoint S T) (hU : S ∪ T = U) : obj S ⊗ obj T ≅ obj U
  /-- `C_∅ ≅ Vect`. -/
  emptyIso : obj ∅ ≅ 𝟙_ 𝒟
  /-- Associativity: factorizing `C_{S ∪ T ∪ W}` as `(C_S ⊗ C_T) ⊗ C_W` or as
  `C_S ⊗ (C_T ⊗ C_W)` agrees through the associator. -/
  fact_assoc (S T W : Finset P) (hST : Disjoint S T) (hSW : Disjoint S W) (hTW : Disjoint T W) :
    (fact S T _ hST rfl).hom ▷ obj W ≫
        (fact (S ∪ T) W _ (Finset.disjoint_union_left.2 ⟨hSW, hTW⟩) rfl).hom =
      (α_ (obj S) (obj T) (obj W)).hom ≫ obj S ◁ (fact T W _ hTW rfl).hom ≫
        (fact S (T ∪ W) _ (Finset.disjoint_union_right.2 ⟨hST, hSW⟩)
          (Finset.union_assoc S T W).symm).hom
  /-- Unitality: the factorization `C_∅ ⊗ C_S ≅ C_S` is `C_∅ ≅ Vect` followed by the left
  unitor. -/
  fact_unit (S : Finset P) :
    (fact ∅ S S (Finset.disjoint_empty_left S) (Finset.empty_union S)).hom =
      emptyIso.hom ▷ obj S ≫ (λ_ (obj S)).hom
  /-- Commutativity: the factorization `C_S ⊗ C_T ≅ C_U` is the braiding followed by the
  factorization `C_T ⊗ C_S ≅ C_U`. -/
  fact_comm (S T U : Finset P) (h : Disjoint S T) (hU : S ∪ T = U) :
    (fact S T U h hU).hom =
      (β_ (obj S) (obj T)).hom ≫ (fact T S U h.symm ((Finset.union_comm T S).trans hU)).hom

namespace MonoidalFactorizationCategory

variable {𝒟 P}

/-- A morphism of factorization categories: a family `C_S → D_S` compatible with the
factorization isomorphisms and with `C_∅ ≅ Vect`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[ext]
structure Hom (C D : MonoidalFactorizationCategory 𝒟 P) where
  /-- The component `C_S → D_S`. -/
  app (S : Finset P) : C.obj S ⟶ D.obj S
  /-- Compatibility with the factorization isomorphisms. -/
  fact_app (S T U : Finset P) (h : Disjoint S T) (hU : S ∪ T = U) :
    (C.fact S T U h hU).hom ≫ app U = (app S ⊗ₘ app T) ≫ (D.fact S T U h hU).hom
  /-- Compatibility with `C_∅ ≅ Vect` and `D_∅ ≅ Vect`. -/
  app_emptyIso : app ∅ ≫ D.emptyIso.hom = C.emptyIso.hom

attribute [reassoc] Hom.fact_app Hom.app_emptyIso

/-- Factorization categories and their morphisms form a category (`FactCat`, its
1-categorical shadow).
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
instance : Category (MonoidalFactorizationCategory 𝒟 P) where
  Hom := Hom
  id C := ⟨fun _ => 𝟙 _, fun _ _ _ _ _ => by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp], by
    simp only [Category.id_comp]⟩
  comp f g := ⟨fun S => f.app S ≫ g.app S, fun S T U h hU => by
    rw [f.fact_app_assoc, g.fact_app, tensorHom_comp_tensorHom_assoc], by
    rw [Category.assoc, g.app_emptyIso, f.app_emptyIso]⟩

/-- Morphisms of factorization categories are equal when their components are.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[ext]
theorem hom_ext {C D : MonoidalFactorizationCategory 𝒟 P} {f g : C ⟶ D}
    (h : ∀ S, Hom.app f S = Hom.app g S) : f = g :=
  Hom.ext (funext h)

/-- The components of the identity.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem id_app (C : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (𝟙 C) S = 𝟙 (C.obj S) :=
  rfl

/-- The components of a composite.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp, reassoc]
theorem comp_app {C D E : MonoidalFactorizationCategory 𝒟 P} (f : C ⟶ D) (g : D ⟶ E)
    (S : Finset P) : Hom.app (f ≫ g) S = Hom.app f S ≫ Hom.app g S :=
  rfl

/-- An isomorphism of factorization categories from isomorphisms `C_S ≅ D_S` compatible
with factorization and with `C_∅ ≅ Vect`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simps]
def isoMk {C D : MonoidalFactorizationCategory 𝒟 P} (e : ∀ S, C.obj S ≅ D.obj S)
    (he : ∀ S T U h hU, (C.fact S T U h hU).hom ≫ (e U).hom =
      ((e S).hom ⊗ₘ (e T).hom) ≫ (D.fact S T U h hU).hom)
    (he₀ : (e ∅).hom ≫ D.emptyIso.hom = C.emptyIso.hom) : C ≅ D where
  hom := ⟨fun S => (e S).hom, he, he₀⟩
  inv := ⟨fun S => (e S).inv, fun S T U h hU => by
    rw [← cancel_epi ((e S).hom ⊗ₘ (e T).hom), ← reassoc_of% (he S T U h hU),
      Iso.hom_inv_id, Category.comp_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
      Iso.hom_inv_id, id_tensorHom_id, Category.id_comp], by
    rw [← he₀, Iso.inv_hom_id_assoc]⟩
  hom_inv_id := by ext S; exact (e S).hom_inv_id
  inv_hom_id := by ext S; exact (e S).inv_hom_id

/-- The image `S ↦ F(C_S)` of a factorization category under a braided monoidal functor
`F`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
def map {ℰ : Type u₂} [Category.{v₂} ℰ] [MonoidalCategory ℰ] [BraidedCategory ℰ] (F : 𝒟 ⥤ ℰ)
    [F.Braided] (C : MonoidalFactorizationCategory 𝒟 P) : MonoidalFactorizationCategory ℰ P where
  obj S := F.obj (C.obj S)
  fact S T U h hU := Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (C.fact S T U h hU)
  emptyIso := F.mapIso C.emptyIso ≪≫ (Functor.Monoidal.εIso F).symm
  fact_assoc S T W hST hSW hTW := by
    have h := congrArg F.map (C.fact_assoc S T W hST hSW hTW)
    simp only [Functor.map_comp] at h
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc, h, Functor.LaxMonoidal.associativity_assoc]
  fact_unit S := by
    have key : Functor.OplaxMonoidal.η F ▷ F.obj (C.obj S) ≫ (λ_ (F.obj (C.obj S))).hom =
        Functor.LaxMonoidal.μ F _ _ ≫ F.map (λ_ (C.obj S)).hom := by
      rw [Functor.LaxMonoidal.left_unitality F (C.obj S), ← comp_whiskerRight_assoc,
        Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.εIso_inv, C.fact_unit, Functor.map_comp, comp_whiskerRight, Category.assoc,
      key, Functor.LaxMonoidal.μ_natural_left_assoc]
  fact_comm S T U h hU := by
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom]
    rw [C.fact_comm S T U h hU, F.map_comp, Functor.LaxBraided.braided_assoc]

/-- The pair `S ↦ (C_S, D_S)`, a factorization category with values in `𝒟 × ℰ`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
def prod {ℰ : Type u₂} [Category.{v₂} ℰ] [MonoidalCategory ℰ] [BraidedCategory ℰ]
    (C : MonoidalFactorizationCategory 𝒟 P) (D : MonoidalFactorizationCategory ℰ P) :
    MonoidalFactorizationCategory (𝒟 × ℰ) P where
  obj S := (C.obj S, D.obj S)
  fact S T U h hU := Iso.prod (C.fact S T U h hU) (D.fact S T U h hU)
  emptyIso := Iso.prod C.emptyIso D.emptyIso
  fact_assoc S T W hST hSW hTW :=
    Prod.ext (C.fact_assoc S T W hST hSW hTW) (D.fact_assoc S T W hST hSW hTW)
  fact_unit S := Prod.ext (C.fact_unit S) (D.fact_unit S)
  fact_comm S T U h hU := Prod.ext (C.fact_comm S T U h hU) (D.fact_comm S T U h hU)

/-- The unit of `FactCat`: the constant factorization category `S ↦ Vect`, with
`Vect ⊗ Vect ≅ Vect` the unitor (the strict-carrier counterpart of
`SSet.UnitalFactorizationCategory.vect`).
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
abbrev unit : MonoidalFactorizationCategory 𝒟 P where
  obj _ := 𝟙_ 𝒟
  fact _ _ _ _ _ := λ_ (𝟙_ 𝒟)
  emptyIso := Iso.refl _
  fact_assoc _ _ _ _ _ _ := by monoidal_coherence
  fact_unit _ := by simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
  fact_comm _ _ _ _ _ := by rw [braiding_leftUnitor, unitors_equal]

end MonoidalFactorizationCategory

end Braided

namespace MonoidalFactorizationCategory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] [MonoidalCategory 𝒟] [SymmetricCategory 𝒟]
  {P : Type u} [DecidableEq P]

/-- The tensor product in the symmetric monoidal (2-)category `FactCat`:
`(C ⊗ D)_S = C_S ⊗ D_S`, with factorization isomorphisms
`(C_S ⊗ D_S) ⊗ (C_T ⊗ D_T) ≅ (C_S ⊗ C_T) ⊗ (D_S ⊗ D_T) ≅ C_U ⊗ D_U`: the image of `(C, D)`
under the braided monoidal functor `⊗ : 𝒟 × 𝒟 ⥤ 𝒟`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
abbrev tensor (C D : MonoidalFactorizationCategory 𝒟 P) : MonoidalFactorizationCategory 𝒟 P where
  __ := (C.prod D).map (MonoidalCategory.tensor 𝒟)
  obj S := C.obj S ⊗ D.obj S

/-- `(C ⊗ D)_S = C_S ⊗ D_S`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem tensor_obj (C D : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    (C.tensor D).obj S = (C.obj S ⊗ D.obj S) :=
  rfl

/-- The factorization isomorphism of `C ⊗ D` is the middle interchange followed by those
of `C` and `D`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
theorem tensor_fact_hom (C D : MonoidalFactorizationCategory 𝒟 P) (S T U : Finset P)
    (h : Disjoint S T) (hU : S ∪ T = U) :
    ((C.tensor D).fact S T U h hU).hom = tensorμ (C.obj S) (D.obj S) (C.obj T) (D.obj T) ≫
      ((C.fact S T U h hU).hom ⊗ₘ (D.fact S T U h hU).hom) :=
  rfl

/-- `(C ⊗ D)_∅ ≅ Vect ⊗ Vect ≅ Vect`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
theorem tensor_emptyIso_hom (C D : MonoidalFactorizationCategory 𝒟 P) :
    (C.tensor D).emptyIso.hom = (C.emptyIso.hom ⊗ₘ D.emptyIso.hom) ≫ (λ_ (𝟙_ 𝒟)).hom :=
  rfl

/-- The tensor product `f ⊗ g` of morphisms of factorization categories, componentwise.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
def tensorHom {C₁ C₂ D₁ D₂ : MonoidalFactorizationCategory 𝒟 P} (f : C₁ ⟶ D₁) (g : C₂ ⟶ D₂) :
    C₁.tensor C₂ ⟶ D₁.tensor D₂ :=
  ⟨fun S => Hom.app f S ⊗ₘ Hom.app g S, fun S T U h hU => by
    rw [tensor_fact_hom, tensor_fact_hom, Category.assoc, tensorHom_comp_tensorHom, f.fact_app,
      g.fact_app, ← tensorHom_comp_tensorHom, tensorμ_natural_assoc], by
    rw [tensor_emptyIso_hom, tensor_emptyIso_hom, tensorHom_comp_tensorHom_assoc, f.app_emptyIso,
      g.app_emptyIso]⟩

/-- The components of `f ⊗ g`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem tensorHom_app {C₁ C₂ D₁ D₂ : MonoidalFactorizationCategory 𝒟 P} (f : C₁ ⟶ D₁)
    (g : C₂ ⟶ D₂) (S : Finset P) : Hom.app (tensorHom f g) S = Hom.app f S ⊗ₘ Hom.app g S :=
  rfl

/-- The associator `(C ⊗ D) ⊗ E ≅ C ⊗ (D ⊗ E)` of `FactCat`, objectwise that of `𝒟`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
def associator (C D E : MonoidalFactorizationCategory 𝒟 P) :
    (C.tensor D).tensor E ≅ C.tensor (D.tensor E) :=
  isoMk (fun S => α_ (C.obj S) (D.obj S) (E.obj S))
    (fun S T U h hU => by
      rw [tensor_fact_hom, tensor_fact_hom, tensor_fact_hom, tensor_fact_hom,
        ← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc, associator_naturality,
        associator_monoidal_assoc, ← whiskerLeft_comp_tensorHom])
    (by
      rw [tensor_emptyIso_hom, tensor_emptyIso_hom, tensor_emptyIso_hom, tensor_emptyIso_hom]
      monoidal)

/-- The left unitor `1 ⊗ C ≅ C` of `FactCat`, objectwise that of `𝒟`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
def leftUnitor (C : MonoidalFactorizationCategory 𝒟 P) : unit.tensor C ≅ C :=
  isoMk (fun S => λ_ (C.obj S))
    (fun S T U h hU => by
      rw [tensor_fact_hom, tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]
      exact (leftUnitor_monoidal_assoc _ _ _).symm)
    (by
      rw [tensor_emptyIso_hom, ← leftUnitor_naturality]
      simp only [Iso.refl_hom, id_tensorHom])

/-- The right unitor `C ⊗ 1 ≅ C` of `FactCat`, objectwise that of `𝒟`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
def rightUnitor (C : MonoidalFactorizationCategory 𝒟 P) : C.tensor unit ≅ C :=
  isoMk (fun S => ρ_ (C.obj S))
    (fun S T U h hU => by
      rw [tensor_fact_hom, tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality]
      exact (rightUnitor_monoidal_assoc _ _ _).symm)
    (by
      rw [tensor_emptyIso_hom]
      change (ρ_ (C.obj ∅)).hom ≫ C.emptyIso.hom = (C.emptyIso.hom ⊗ₘ 𝟙 (𝟙_ 𝒟)) ≫ (λ_ (𝟙_ 𝒟)).hom
      rw [tensorHom_id, unitors_equal, rightUnitor_naturality])

/-- The braiding `C ⊗ D ≅ D ⊗ C` of `FactCat`, objectwise that of `𝒟`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
def braiding (C D : MonoidalFactorizationCategory 𝒟 P) : C.tensor D ≅ D.tensor C :=
  isoMk (fun S => β_ (C.obj S) (D.obj S))
    (fun S T U h hU => by
      have key : ∀ X₁ X₂ Y₁ Y₂ : 𝒟, tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
          ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := fun X₁ X₂ Y₁ Y₂ => by
        calc _ = 𝟙 _ ⊗≫ X₁ ◁ ((β_ X₂ Y₁).hom ≫ (β_ Y₁ X₂).hom) ▷ Y₂ ⊗≫
              (β_ X₁ X₂).hom ▷ Y₁ ▷ Y₂ ⊗≫ X₂ ◁ X₁ ◁ (β_ Y₁ Y₂).hom ⊗≫
                X₂ ◁ (β_ X₁ Y₂).hom ▷ Y₁ ⊗≫ 𝟙 _ := by
                simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom]
                monoidal
          _ = 𝟙 _ ⊗≫ (β_ X₁ X₂).hom ▷ Y₁ ▷ Y₂ ⊗≫
              X₂ ◁ X₁ ◁ (β_ Y₁ Y₂).hom ⊗≫ X₂ ◁ (β_ X₁ Y₂).hom ▷ Y₁ ⊗≫ 𝟙 _ := by
                rw [SymmetricCategory.symmetry]; monoidal
          _ = _ := by
                rw [tensorHom_def]; simp only [tensorμ]; monoidal
      rw [tensor_fact_hom, tensor_fact_hom, Category.assoc, braiding_naturality,
        reassoc_of% (key (C.obj S) (D.obj S) (C.obj T) (D.obj T))])
    (by
      rw [tensor_emptyIso_hom, tensor_emptyIso_hom, ← braiding_naturality_assoc,
        braiding_leftUnitor, ← unitors_equal])

/-- The tensor product, unit and constraints of `FactCat`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
instance : MonoidalCategoryStruct (MonoidalFactorizationCategory 𝒟 P) where
  tensorObj := tensor
  whiskerLeft C _ _ g := tensorHom (𝟙 C) g
  whiskerRight f D := tensorHom f (𝟙 D)
  tensorHom := tensorHom
  tensorUnit := unit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The components of `f ⊗ g` (notation form).
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem tensorHom_app' {C₁ C₂ D₁ D₂ : MonoidalFactorizationCategory 𝒟 P} (f : C₁ ⟶ D₁)
    (g : C₂ ⟶ D₂) (S : Finset P) : Hom.app (f ⊗ₘ g) S = Hom.app f S ⊗ₘ Hom.app g S :=
  rfl

/-- The components of `C ◁ g`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem whiskerLeft_app (C : MonoidalFactorizationCategory 𝒟 P)
    {D E : MonoidalFactorizationCategory 𝒟 P} (g : D ⟶ E) (S : Finset P) :
    Hom.app (C ◁ g) S = C.obj S ◁ Hom.app g S :=
  id_tensorHom _ _

/-- The components of `f ▷ E`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem whiskerRight_app {C D : MonoidalFactorizationCategory 𝒟 P} (f : C ⟶ D)
    (E : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (f ▷ E) S = Hom.app f S ▷ E.obj S :=
  tensorHom_id _ _

/-- The components of the associator.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem associator_hom_app (C D E : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (α_ C D E).hom S = (α_ (C.obj S) (D.obj S) (E.obj S)).hom :=
  rfl

/-- The components of the inverse associator.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem associator_inv_app (C D E : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (α_ C D E).inv S = (α_ (C.obj S) (D.obj S) (E.obj S)).inv :=
  rfl

/-- The components of the left unitor.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem leftUnitor_hom_app (C : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (λ_ C).hom S = (λ_ (C.obj S)).hom :=
  rfl

/-- The components of the inverse left unitor.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem leftUnitor_inv_app (C : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (λ_ C).inv S = (λ_ (C.obj S)).inv :=
  rfl

/-- The components of the right unitor.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem rightUnitor_hom_app (C : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (ρ_ C).hom S = (ρ_ (C.obj S)).hom :=
  rfl

/-- The components of the inverse right unitor.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem rightUnitor_inv_app (C : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (ρ_ C).inv S = (ρ_ (C.obj S)).inv :=
  rfl

/-- The symmetric monoidal structure of `FactCat` (monoidal part): `⊗`, the constant `Vect` and
the objectwise constraints of `𝒟`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
instance : MonoidalCategory (MonoidalFactorizationCategory 𝒟 P) where
  tensorHom_def f g := by
    ext S; simp only [comp_app, tensorHom_app', whiskerLeft_app, whiskerRight_app]
    exact tensorHom_def _ _
  id_tensorHom_id C D := by
    ext S; simp only [tensorHom_app', id_app]; exact id_tensorHom_id _ _
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext S; simp only [comp_app, tensorHom_app']; exact tensorHom_comp_tensorHom _ _ _ _
  whiskerLeft_id C D := by
    ext S; simp only [whiskerLeft_app, id_app]; exact whiskerLeft_id _ _
  id_whiskerRight C D := by
    ext S; simp only [whiskerRight_app, id_app]; exact id_whiskerRight _ _
  associator_naturality f₁ f₂ f₃ := by
    ext S; simp only [comp_app, tensorHom_app', associator_hom_app]
    exact associator_naturality _ _ _
  leftUnitor_naturality f := by
    ext S; simp only [comp_app, whiskerLeft_app, leftUnitor_hom_app]
    exact leftUnitor_naturality _
  rightUnitor_naturality f := by
    ext S; simp only [comp_app, whiskerRight_app, rightUnitor_hom_app]
    exact rightUnitor_naturality _
  pentagon W X Y Z := by
    ext S; simp only [comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app]
    exact pentagon _ _ _ _
  triangle X Y := by
    ext S
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
      leftUnitor_hom_app, rightUnitor_hom_app]
    exact triangle _ _

/-- The components of the braiding.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem braiding_hom_app' (C D : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (braiding C D).hom S = (β_ (C.obj S) (D.obj S)).hom :=
  rfl

/-- The symmetric monoidal structure of `FactCat`: the objectwise braiding of `𝒟`.
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
instance : SymmetricCategory (MonoidalFactorizationCategory 𝒟 P) where
  braiding := braiding
  braiding_naturality_right C _ _ f := by
    ext S; simp only [comp_app, whiskerLeft_app, whiskerRight_app, braiding_hom_app']
    exact braiding_naturality_right _ _
  braiding_naturality_left f E := by
    ext S; simp only [comp_app, whiskerLeft_app, whiskerRight_app, braiding_hom_app']
    exact braiding_naturality_left _ _
  hexagon_forward C D E := by
    ext S
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, braiding_hom_app',
      associator_hom_app]
    exact hexagon_forward _ _ _
  hexagon_reverse C D E := by
    ext S
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, braiding_hom_app',
      associator_inv_app]
    exact hexagon_reverse _ _ _
  symmetry C D := by
    ext S; simp only [comp_app, braiding_hom_app', id_app]
    exact SymmetricCategory.symmetry _ _

/-- The components of the braiding of `FactCat` (notation form).
See more: glc-ii-kac-moody-fle, §B.11.1.
Catalogue: rt-con-symmetric-monoidal-category-factorization-categories. -/
@[simp]
theorem braiding_hom_app (C D : MonoidalFactorizationCategory 𝒟 P) (S : Finset P) :
    Hom.app (β_ C D).hom S = (β_ (C.obj S) (D.obj S)).hom :=
  rfl

end MonoidalFactorizationCategory

namespace RanSpace

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]
  {J : Type u₂} [Category.{v₂} J]

/-- The cocone `ins_α ⊗ ins_β : A α ⊗ A β → C_Ran ⊗ C_Ran` over `J × J`.
See more: agkrrv-restricted-variation, §11.1.5, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-unit-object-c-ran. -/
@[simps]
def tensorCocone {A : J ⥤ 𝒟} (c : Cocone A) : Cocone (A.prod A ⋙ MonoidalCategory.tensor 𝒟) where
  pt := c.pt ⊗ c.pt
  ι := { app := fun p => c.ι.app p.1 ⊗ₘ c.ι.app p.2 }

variable [MonoidalCategory J] [SymmetricCategory J]

/-- The external product `A α ⊗ A β → A (α ⊔ β)` of the right-lax symmetric monoidal
functor (11.1), its tensorator `μ` as a natural transformation over `J × J`.
See more: agkrrv-restricted-variation, §11.1.5, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-unit-object-c-ran. -/
@[simps]
def laxExt (A : J ⥤ 𝒟) [A.LaxBraided] :
    A.prod A ⋙ MonoidalCategory.tensor 𝒟 ⟶ MonoidalCategory.tensor J ⋙ A where
  app p := Functor.LaxMonoidal.μ A p.1 p.2
  naturality _ _ f := Functor.LaxMonoidal.μ_natural A f.1 f.2

/-- The symmetric monoidal operation `⋆` on `C_Ran`: the map `C_Ran ⊗ C_Ran → C_Ran` induced by
`ins_{α₁} V₁ ⋆ ins_{α₂} V₂ = ins_{α₁ ⊔ α₂}(V₁ ⊠ V₂)`, for the right-lax symmetric monoidal
structure of (11.1) (`α₁ ⊔ α₂ = α₁ ⊗ α₂` in `J`, `⊠` the tensorator of `A`).
See more: agkrrv-restricted-variation, §11.1.5, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-unit-object-c-ran. -/
def star (A : J ⥤ 𝒟) [A.LaxBraided] (c : Cocone A) (hc : IsColimit (tensorCocone c)) :
    c.pt ⊗ c.pt ⟶ c.pt :=
  hc.desc
    { pt := c.pt
      ι :=
        { app := fun p => (laxExt A).app p ≫ c.ι.app ((MonoidalCategory.tensor J).obj p)
          naturality := fun p q f => by
            rw [(laxExt A).naturality_assoc, Functor.comp_map, c.w]
            exact (Category.comp_id _).symm } }

/-- The unit object `1_{C_Ran} = ins_{∅→∅}(e)`: the unit `ε : Vect → A(∅ → ∅)` of the right-lax
structure followed by `ins` at the unit `∅ → ∅` of `J`.
See more: agkrrv-restricted-variation, §11.1.5, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-unit-object-c-ran. -/
def starUnit (A : J ⥤ 𝒟) [A.LaxBraided] (c : Cocone A) : 𝟙_ 𝒟 ⟶ c.pt :=
  Functor.LaxMonoidal.ε A ≫ c.ι.app (𝟙_ J)

end RanSpace

end AlgebraicGeometry

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) {BG gG H : C} {z : BG ⟶ gG} {s₁ s₂ : H ⟶ BG}

/-- The diagonal functor `Rep(Ǧ) → IndCoh((pt ×_ǧ pt)/Ǧ)` to the local spectral Hecke category, the
pushforward `Δ_*` along the diagonal `Δ : pt/Ǧ → (pt ×_ǧ pt)/Ǧ = pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ`, for the point
`z : pt/Ǧ → ǧ/Ǧ`. In Lean it is `F.pushShriek`, the !-pushforward `Δ_!`, because
`ShriekSheafFormalism` has no `*`-pushforward. It stands for `Δ_*` because `Δ` is a closed
embedding, hence proper, so `Δ_! = Δ_*`; that identification is not formalized here.
See more: gaitsgory-outline-gl2, §4.6.2.
Catalogue: rt-con-diagonal-monoidal-functor-rep-indcoh-loc-x. -/
def heckeDiagonal (hS : IsPullback s₁ s₂ z z) : F.D BG ⥤ F.SphericalSpec hS :=
  F.pushShriek (hS.lift (𝟙 BG) (𝟙 BG) rfl)

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] [HasPullbacks 𝒮] {Glob MerM MonFree MerP : 𝒮}

/-- The fibre product (12.29) of `LS^{mer,glob}_{M̌,x}` and `LS^{mon-free Ǧ}_{P̌⁻,x}` over
`LS^{mer}_{M̌,x}`, for `g : LS^{mer,glob}_{M̌,x} → LS^{mer}_{M̌,x}` and the composite
`LS^{mon-free Ǧ}_{P̌⁻,x} −m→ LS^{mer}_{P̌⁻,x} −q→ LS^{mer}_{M̌,x}`.
See more: glc-iii-parabolic-induction, §12.5.5.
Catalogue: rt-con-fiber-product-ls-mer-glob-m-x-ls-mer-m-x-ls-mon-free-p-x-alg. -/
abbrev merGlobMonFreeFiberProduct (g : Glob ⟶ MerM) (m : MonFree ⟶ MerP) (q : MerP ⟶ MerM) : 𝒮 :=
  pullback g (m ≫ q)

/-- The map (12.30) `LS_M̌ ×_{LS^{reg}_{M̌,x}} LS^{reg}_{P̌⁻,x} →` (12.29), induced by
`LS_M̌ → LS^{mer,glob}_{M̌,x}`, `LS^{reg}_{P̌⁻,x} → LS^{mon-free Ǧ}_{P̌⁻,x}` and
`LS^{reg}_{M̌,x} → LS^{mer}_{M̌,x}`.
See more: glc-iii-parabolic-induction, §12.5.5.
Catalogue: rt-con-fiber-product-ls-mer-glob-m-x-ls-mer-m-x-ls-mon-free-p-x-alg. -/
def toMerGlobMonFreeFiberProduct {LS RegM RegP : 𝒮} (g : Glob ⟶ MerM) (m : MonFree ⟶ MerP)
    (q : MerP ⟶ MerM) (ev : LS ⟶ RegM) (r : RegP ⟶ RegM) (glob : LS ⟶ Glob)
    (j : RegP ⟶ MonFree) (i : RegM ⟶ MerM) (hg : ev ≫ i = glob ≫ g) (hj : r ≫ i = j ≫ m ≫ q) :
    pullback ev r ⟶ pullback g (m ≫ q) :=
  pullback.map ev r g (m ≫ q) glob j i hg hj

end AlgebraicGeometry
