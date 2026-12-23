/-
Exterior products at words, in the values of a model and of its image.
-/
import Canon.Lemmas.StatementNotions.Functional.Diagonal
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.WordCells

/-!
# Exterior products at words

The homomorphism given by a model in linear categories has at words the pure tensors as exterior
products, and their identifications along the structure 1-cells are those of the Deligne product.
For a model `φ` elsewhere and a homomorphism `Z` to linear categories, the exterior products of the
composite at words are those of `Z` at the values, up to the unit constraint of `Z`.

## Main results

* `BordismPresentation.WordCells.extMap_hom`, `extAssoc_hom`, `extBraid_hom`, `extUnit_hom`: the
  identifications for a model in linear categories.
* `BordismPresentation.WordCells.extMap_comp`, `extAssoc_comp`, `extBraid_comp`, `extUnit_comp`:
  those of a composite.
-/

open CategoryTheory Bicategory
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open StatementNotions.Functional (linear image ext extHom extMap extAssoc extBraid extUnit unitIso
  generator tensorFunctor)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₂ v₂ u₂ w v u' u

noncomputable section

namespace BordismPresentation.WordCells

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u'} k)

section Cores

variable {C C₀ C₁ C₂ C₃ D D' D₁ D₂ E E' : FinSemisimpleLinCat.{w, v, u'} k}

/-- An isomorphism to the identity is natural in isomorphisms. -/
theorem mapIso_appIso {J : D ⟶ D} (j : J ≅ 𝟙 D) {p q : D} (f : p ≅ q) :
    J.functor.mapIso f ≪≫ appIso j q = appIso j p ≪≫ f :=
  Iso.ext (NatTrans.naturality j.hom f.hom)

/-- The component of a square at an object, after identities are removed from its legs. -/
theorem square_core {β : C ⟶ C₀} {T : C ⟶ D} {T' : C₀ ⟶ D'} {J : D ⟶ D} {J' : D' ⟶ D'}
    {b : D ⟶ D'} (j : J ≅ 𝟙 D) (j' : J' ≅ 𝟙 D') (u₁ : β ≫ T' ≫ J' ≅ (T ≫ J) ≫ b)
    (u : β ≫ T' ≅ T ≫ b)
    (h : u₁.hom ≫ (T ◁ j.hom ≫ (ρ_ T).hom) ▷ b = β ◁ (T' ◁ j'.hom ≫ (ρ_ T').hom) ≫ u.hom)
    {p : C} {p' : C₀} (q : β.functor.obj p ≅ p') :
    ((appIso u₁ p).symm ≪≫ (T' ≫ J').functor.mapIso q) ≪≫ appIso j' (T'.functor.obj p') =
      b.functor.mapIso (appIso j (T.functor.obj p)) ≪≫ (appIso u p).symm ≪≫
        T'.functor.mapIso q := by
  have h₁ : appIso u₁ p ≪≫ b.functor.mapIso (appIso j (T.functor.obj p)) =
      appIso j' (T'.functor.obj (β.functor.obj p)) ≪≫ appIso u p := by
    have h₂ : (appIso u₁ p).hom ≫ b.functor.map ((appIso j (T.functor.obj p)).hom ≫ 𝟙 _) =
        ((appIso j' (T'.functor.obj (β.functor.obj p))).hom ≫ 𝟙 _) ≫ (appIso u p).hom :=
      congrArg (fun t => NatTrans.app t p) h
    ext
    simpa using h₂
  have h₂ : (T' ≫ J').functor.mapIso q ≪≫ appIso j' (T'.functor.obj p') =
      appIso j' (T'.functor.obj (β.functor.obj p)) ≪≫ T'.functor.mapIso q :=
    mapIso_appIso j' (T'.functor.mapIso q)
  rw [Iso.trans_assoc, h₂, ← Iso.trans_assoc, ← Iso.trans_assoc]
  refine congrArg (· ≪≫ T'.functor.mapIso q) (Iso.ext ?_)
  rw [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Iso.trans_hom, ← Iso.trans_assoc, h₁]
  simp

/-- The component of an associativity cell at pure tensors, after identities are removed. -/
theorem assoc_core {T₁ : V.monoidal.tensorObj C₁ C₂ ⟶ D₁} {T₂ : V.monoidal.tensorObj C₂ C₃ ⟶ D₂}
    {T : V.monoidal.tensorObj D₁ C₃ ⟶ E} {T' : V.monoidal.tensorObj C₁ D₂ ⟶ E'}
    {J₁ : D₁ ⟶ D₁} {J₂ : D₂ ⟶ D₂} {J : E ⟶ E} {J' : E' ⟶ E'} {a : E ⟶ E'}
    (j₁ : J₁ ≅ 𝟙 D₁) (j₂ : J₂ ≅ 𝟙 D₂) (j : J ≅ 𝟙 E) (j' : J' ≅ 𝟙 E')
    (ω₁ : V.monoidal.tensorHom (T₁ ≫ J₁) (𝟙 C₃) ≫ (T ≫ J) ≫ a ≅
      V.monoidal.assocApp C₁ C₂ C₃ ≫ V.monoidal.tensorHom (𝟙 C₁) (T₂ ≫ J₂) ≫ T' ≫ J')
    (ω : V.monoidal.tensorHom T₁ (𝟙 C₃) ≫ T ≫ a ≅
      V.monoidal.assocApp C₁ C₂ C₃ ≫ V.monoidal.tensorHom (𝟙 C₁) T₂ ≫ T')
    (h : ω₁.hom ≫ V.monoidal.assocApp C₁ C₂ C₃ ◁ ((V.monoidal.tensorHomIso (Iso.refl (𝟙 C₁))
          (whiskerLeftIso T₂ j₂ ≪≫ ρ_ T₂)).hom ▷ (T' ≫ J') ≫
          V.monoidal.tensorHom (𝟙 C₁) T₂ ◁ (T' ◁ j'.hom ≫ (ρ_ T').hom)) =
      (V.monoidal.tensorHomIso (whiskerLeftIso T₁ j₁ ≪≫ ρ_ T₁) (Iso.refl (𝟙 C₃))).hom ▷
          ((T ≫ J) ≫ a) ≫
        V.monoidal.tensorHom T₁ (𝟙 C₃) ◁ (T ◁ j.hom ≫ (ρ_ T).hom) ▷ a ≫ ω.hom)
    (x : C₁) (y : C₂) (z : C₃) :
    (((T ≫ J) ≫ a).functor.mapIso
          (V.box.mapPure (T₁ ≫ J₁) (𝟙 C₃) (V.box.pure x y) z).symm ≪≫
        appIso ω₁ (V.box.pure (V.box.pure x y) z) ≪≫
        (T' ≫ J').functor.mapIso
          ((V.monoidal.tensorHom (𝟙 C₁) (T₂ ≫ J₂)).functor.mapIso (V.assocPure x y z) ≪≫
            V.box.mapPure (𝟙 C₁) (T₂ ≫ J₂) x (V.box.pure y z))) ≪≫
      appIso j' _ ≪≫ T'.functor.mapIso
        (V.pureIso (Iso.refl x) (appIso j₂ (T₂.functor.obj (V.box.pure y z)))) =
    a.functor.mapIso (appIso j _ ≪≫ T.functor.mapIso
        (V.pureIso (appIso j₁ (T₁.functor.obj (V.box.pure x y))) (Iso.refl z))) ≪≫
      (T ≫ a).functor.mapIso (V.box.mapPure T₁ (𝟙 C₃) (V.box.pure x y) z).symm ≪≫
      appIso ω (V.box.pure (V.box.pure x y) z) ≪≫
      T'.functor.mapIso ((V.monoidal.tensorHom (𝟙 C₁) T₂).functor.mapIso (V.assocPure x y z) ≪≫
        V.box.mapPure (𝟙 C₁) T₂ x (V.box.pure y z)) := by
  let X₁ := appIso (V.monoidal.tensorHomIso (whiskerLeftIso T₁ j₁ ≪≫ ρ_ T₁) (Iso.refl (𝟙 C₃)))
    (V.box.pure (V.box.pure x y) z)
  let X₂ := appIso (V.monoidal.tensorHomIso (Iso.refl (𝟙 C₁)) (whiskerLeftIso T₂ j₂ ≪≫ ρ_ T₂))
    ((V.monoidal.assocApp C₁ C₂ C₃).functor.obj (V.box.pure (V.box.pure x y) z))
  have h₁ : X₁ = _ := V.appIso_tensorHomIso_pure (whiskerLeftIso T₁ j₁ ≪≫ ρ_ T₁)
    (Iso.refl (𝟙 C₃)) (V.box.pure x y) z
  have h₂ : X₂ = _ := appIso_of_iso
    (V.monoidal.tensorHomIso (Iso.refl (𝟙 C₁)) (whiskerLeftIso T₂ j₂ ≪≫ ρ_ T₂))
    (V.assocPure x y z)
  rw [V.appIso_tensorHomIso_pure] at h₂
  have h₃ : appIso ω₁ (V.box.pure (V.box.pure x y) z) ≪≫ (T' ≫ J').functor.mapIso X₂ ≪≫
      appIso j' _ = ((T ≫ J) ≫ a).functor.mapIso X₁ ≪≫ a.functor.mapIso (appIso j _) ≪≫
        appIso ω (V.box.pure (V.box.pure x y) z) := by
    ext
    have h₄ := congrArg (fun t => NatTrans.app t (V.box.pure (V.box.pure x y) z)) h
    refine (congrArg (fun t => _ ≫ _ ≫ t) (Category.comp_id _)).symm.trans (Eq.trans h₄ ?_)
    exact congrArg (fun t => _ ≫ a.functor.map t ≫ _) (Category.comp_id _)
  let F := V.monoidal.tensorHom (𝟙 C₁) T₂
  let R : F.functor.obj _ ≅ _ :=
    F.functor.mapIso (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 C₁) T₂ x (V.box.pure y z)
  let M := V.box.mapPure T₁ (𝟙 C₃) (V.box.pure x y) z
  let M₁ := V.box.mapPure (T₁ ≫ J₁) (𝟙 C₃) (V.box.pure x y) z
  let s₁ := V.pureIso (appIso j₁ (T₁.functor.obj (V.box.pure x y))) (Iso.refl z)
  let s₂ := V.pureIso (Iso.refl x) (appIso j₂ (T₂.functor.obj (V.box.pure y z)))
  let F₁ := V.monoidal.tensorHom (𝟙 C₁) (T₂ ≫ J₂)
  let R₁ : F₁.functor.obj _ ≅ _ :=
    F₁.functor.mapIso (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 C₁) (T₂ ≫ J₂) x (V.box.pure y z)
  have h₅ : R₁ ≪≫ s₂ = X₂ ≪≫ R := by
    have e : appIso (whiskerLeftIso T₂ j₂ ≪≫ ρ_ T₂) (V.box.pure y z) =
        appIso j₂ (T₂.functor.obj (V.box.pure y z)) := Iso.ext (Category.comp_id _)
    rw [h₂, e, appIso_refl]
    ext
    simp [R, R₁, s₂, F, F₁]
  have h₆ : M₁.symm ≪≫ X₁ = s₁ ≪≫ M.symm := by
    have e : appIso (whiskerLeftIso T₁ j₁ ≪≫ ρ_ T₁) (V.box.pure x y) =
        appIso j₁ (T₁.functor.obj (V.box.pure x y)) := Iso.ext (Category.comp_id _)
    rw [h₁, e, appIso_refl]
    ext
    simp [M, M₁, s₁]
  have h₇ : J'.functor.mapIso (T'.functor.mapIso R₁) ≪≫ appIso j' _ ≪≫ T'.functor.mapIso s₂ =
      J'.functor.mapIso (T'.functor.mapIso X₂) ≪≫ appIso j' _ ≪≫ T'.functor.mapIso R := by
    rw [← mapIso_appIso, ← mapIso_appIso, ← Iso.trans_assoc, ← Iso.trans_assoc,
      ← Functor.mapIso_trans, ← Functor.mapIso_trans, ← Functor.mapIso_trans,
      ← Functor.mapIso_trans]
    exact congrArg (fun t => J'.functor.mapIso (T'.functor.mapIso t) ≪≫ _) h₅
  have h₈ : J.functor.mapIso (T.functor.mapIso M₁.symm) ≪≫
      J.functor.mapIso (T.functor.mapIso X₁) ≪≫ appIso j _ =
      appIso j _ ≪≫ T.functor.mapIso s₁ ≪≫ T.functor.mapIso M.symm := by
    rw [← Functor.mapIso_trans, ← mapIso_appIso, ← Iso.trans_assoc, ← Functor.mapIso_trans,
      ← Functor.mapIso_trans]
    exact congrArg (fun t => J.functor.mapIso (T.functor.mapIso t) ≪≫ _) h₆
  calc
    _ = (a.functor.mapIso (J.functor.mapIso (T.functor.mapIso M₁.symm)) ≪≫
          appIso ω₁ (V.box.pure (V.box.pure x y) z)) ≪≫
        J'.functor.mapIso (T'.functor.mapIso R₁) ≪≫ appIso j' _ ≪≫ T'.functor.mapIso s₂ := by
      rw [Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]
      rfl
    _ = a.functor.mapIso (J.functor.mapIso (T.functor.mapIso M₁.symm)) ≪≫
        (appIso ω₁ (V.box.pure (V.box.pure x y) z) ≪≫ (T' ≫ J').functor.mapIso X₂ ≪≫
          appIso j' _) ≪≫ T'.functor.mapIso R := by
      rw [h₇, Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]
      rfl
    _ = a.functor.mapIso (J.functor.mapIso (T.functor.mapIso M₁.symm) ≪≫
          J.functor.mapIso (T.functor.mapIso X₁) ≪≫ appIso j _) ≪≫
        appIso ω (V.box.pure (V.box.pure x y) z) ≪≫ T'.functor.mapIso R := by
      rw [h₃]
      simp only [Functor.mapIso_trans, Iso.trans_assoc]
      rfl
    _ = _ := by
      rw [h₈]
      simp only [Functor.mapIso_trans, Iso.trans_assoc, R]
      rfl

/-- The component of a left unit cell at pure tensors, after identities are removed. -/
theorem unit_core {ι : V.monoidal.tensorUnit.unit ⟶ C₀} {T : V.monoidal.tensorObj C₀ C ⟶ E}
    {J₀ : C₀ ⟶ C₀} {J : E ⟶ E} {l : E ⟶ C} (j₀ : J₀ ≅ 𝟙 C₀) (j : J ≅ 𝟙 E)
    (γ₁ : V.monoidal.tensorUnit.lApp C ≅ V.monoidal.tensorHom (ι ≫ J₀) (𝟙 C) ≫ (T ≫ J) ≫ l)
    (γ : V.monoidal.tensorUnit.lApp C ≅ V.monoidal.tensorHom ι (𝟙 C) ≫ T ≫ l)
    (h : γ₁.hom ≫ (V.monoidal.tensorHomIso (whiskerLeftIso ι j₀ ≪≫ ρ_ ι) (Iso.refl (𝟙 C))).hom ▷
        ((T ≫ J) ≫ l) ≫ V.monoidal.tensorHom ι (𝟙 C) ◁ (T ◁ j.hom ≫ (ρ_ T).hom) ▷ l = γ.hom)
    (x : C) :
    l.functor.mapIso ((T ≫ J).functor.mapIso
          (V.box.mapPure (ι ≫ J₀) (𝟙 C) V.unitObj x).symm) ≪≫
        (appIso γ₁ (V.box.pure V.unitObj x)).symm ≪≫ V.leftPure x =
      l.functor.mapIso (appIso j _ ≪≫ T.functor.mapIso
          (V.pureIso (appIso j₀ (ι.functor.obj V.unitObj)) (Iso.refl x))) ≪≫
        l.functor.mapIso (T.functor.mapIso (V.box.mapPure ι (𝟙 C) V.unitObj x).symm) ≪≫
        (appIso γ (V.box.pure V.unitObj x)).symm ≪≫ V.leftPure x := by
  let X := appIso (V.monoidal.tensorHomIso (whiskerLeftIso ι j₀ ≪≫ ρ_ ι) (Iso.refl (𝟙 C)))
    (V.box.pure V.unitObj x)
  let M := V.box.mapPure ι (𝟙 C) V.unitObj x
  let M₁ := V.box.mapPure (ι ≫ J₀) (𝟙 C) V.unitObj x
  let s := V.pureIso (appIso j₀ (ι.functor.obj V.unitObj)) (Iso.refl x)
  have h₁ : M₁.symm ≪≫ X = s ≪≫ M.symm := by
    have e : appIso (whiskerLeftIso ι j₀ ≪≫ ρ_ ι) V.unitObj =
        appIso j₀ (ι.functor.obj V.unitObj) := Iso.ext (Category.comp_id _)
    have h₂ : X = _ := V.appIso_tensorHomIso_pure (whiskerLeftIso ι j₀ ≪≫ ρ_ ι)
      (Iso.refl (𝟙 C)) V.unitObj x
    rw [h₂, e, appIso_refl]
    exact Iso.symm_self_id_assoc _ _
  have h₂ : appIso γ₁ (V.box.pure V.unitObj x) ≪≫ l.functor.mapIso
      (J.functor.mapIso (T.functor.mapIso X) ≪≫ appIso j _) =
        appIso γ (V.box.pure V.unitObj x) := by
    ext
    refine Eq.trans ?_ (congrArg (fun t => NatTrans.app t (V.box.pure V.unitObj x)) h)
    refine congrArg (_ ≫ ·) ((l.functor.map_comp _ _).trans ?_)
    exact congrArg (fun t => _ ≫ l.functor.map t) (Category.comp_id _).symm
  have h₃ : (appIso γ₁ (V.box.pure V.unitObj x)).symm = l.functor.mapIso (J.functor.mapIso
      (T.functor.mapIso X) ≪≫ appIso j _) ≪≫ (appIso γ (V.box.pure V.unitObj x)).symm := by
    rw [← h₂]
    ext
    simp
  have h₄ : J.functor.mapIso (T.functor.mapIso M₁.symm) ≪≫
      J.functor.mapIso (T.functor.mapIso X) ≪≫ appIso j _ =
      appIso j _ ≪≫ T.functor.mapIso s ≪≫ T.functor.mapIso M.symm := by
    rw [← Functor.mapIso_trans, ← mapIso_appIso, ← Iso.trans_assoc, ← Functor.mapIso_trans,
      ← Functor.mapIso_trans]
    exact congrArg (fun t => J.functor.mapIso (T.functor.mapIso t) ≪≫ _) h₁
  rw [h₃]
  refine Eq.trans ?_ ((congrArg (fun t => l.functor.mapIso t ≪≫
    (appIso γ (V.box.pure V.unitObj x)).symm ≪≫ V.leftPure x) h₄).trans ?_)
  · simp only [Functor.mapIso_trans, Iso.trans_assoc]
    rfl
  · simp only [Functor.mapIso_trans, Iso.trans_assoc]
    rfl

/-- The associativity cell of the identity at pure tensors. -/
theorem omega_core (x : C₁) (y : C₂) (z : C₃) :
    (V.monoidal.assocApp C₁ C₂ C₃).functor.mapIso
        (V.box.mapPure (𝟙 (V.monoidal.tensorObj C₁ C₂)) (𝟙 C₃) (V.box.pure x y) z).symm ≪≫
      appIso (SymBicatId.omega (S := V.monoidal.toTensorAssociator) C₁ C₂ C₃)
        (V.box.pure (V.box.pure x y) z) ≪≫
      (V.monoidal.tensorHom (𝟙 C₁) (𝟙 (V.monoidal.tensorObj C₂ C₃))).functor.mapIso
        (V.assocPure x y z) ≪≫
      V.box.mapPure (𝟙 C₁) (𝟙 (V.monoidal.tensorObj C₂ C₃)) x (V.box.pure y z) =
    V.assocPure x y z := by
  have h₁ := appIso_of_iso (V.monoidal.tensorIdIso C₁ (V.monoidal.tensorObj C₂ C₃))
    (V.assocPure x y z)
  rw [V.appIso_tensorIdIso_pure] at h₁
  have h₂ : appIso (SymBicatId.omega (S := V.monoidal.toTensorAssociator) C₁ C₂ C₃)
        (V.box.pure (V.box.pure x y) z) =
      (V.monoidal.assocApp C₁ C₂ C₃).functor.mapIso
        (appIso (V.monoidal.tensorIdIso (V.monoidal.tensorObj C₁ C₂) C₃)
          (V.box.pure (V.box.pure x y) z)) ≪≫ Iso.refl _ ≪≫ Iso.refl _ ≪≫ Iso.refl _ ≪≫
      (appIso (V.monoidal.tensorIdIso C₁ (V.monoidal.tensorObj C₂ C₃))
        ((V.monoidal.assocApp C₁ C₂ C₃).functor.obj
          (V.box.pure (V.box.pure x y) z))).symm ≪≫ Iso.refl _ := rfl
  rw [h₂, h₁, V.appIso_tensorIdIso_pure]
  ext
  simp

/-- The left unit cell of the identity at pure tensors. -/
theorem gamma_core (x : C) :
    (V.monoidal.tensorUnit.lApp C).functor.mapIso
        (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) (𝟙 C) V.unitObj x).symm ≪≫
      (appIso (SymBicatId.gamma (S := V.monoidal.toTensorAssociator)
        (U := V.monoidal.tensorUnit) C) (V.box.pure V.unitObj x)).symm ≪≫ V.leftPure x =
      V.leftPure x := by
  have h : appIso (SymBicatId.gamma (S := V.monoidal.toTensorAssociator)
        (U := V.monoidal.tensorUnit) C) (V.box.pure V.unitObj x) = Iso.refl _ ≪≫ Iso.refl _ ≪≫
      (V.monoidal.tensorUnit.lApp C).functor.mapIso (appIso
        (V.monoidal.tensorIdIso V.monoidal.tensorUnit.unit C) (V.box.pure V.unitObj x)).symm := rfl
  rw [h, V.appIso_tensorIdIso_pure]
  ext
  simp

end Cores

section Model

variable {V} {P : SymmetricMonoidalPresentation.{u}} (φ : P.Model V.toSymMonBicat)
  {a b c a' b' : P.freeQuotient.carrier} (x : (linear (hom φ)).obj a) (y : (linear (hom φ)).obj b)
  (z : (linear (hom φ)).obj c)

/-- The image of a pure tensor under a tensor product of sentences. -/
theorem extMap_hom (s : a ⟶ a') (t : b ⟶ b') :
    extMap (hom φ) s t x y = V.box.mapPure (φ.sentence s) (φ.sentence t) x y :=
  Iso.ext ((congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _))

/-- The image of a pure tensor under the braiding. -/
theorem extBraid_hom : extBraid (hom φ) x y = V.braidPure x y :=
  (congrArg (fun t => (appIso t (V.box.pure x y)).symm ≪≫ V.braidPure x y) (u_eq φ a b)).trans
    (Iso.ext ((congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)))

/-- The image of a pure tensor of three objects under the associator. -/
theorem extAssoc_hom : extAssoc (hom φ) x y z = V.assocPure x y z := by
  have e := congrArg (fun t =>
    (V.monoidal.assocApp (φ.word a) (φ.word b) (φ.word c)).functor.mapIso
      (V.box.mapPure (𝟙 _) (𝟙 _) (V.box.pure x y) z).symm ≪≫
    (appIso t (V.box.pure (V.box.pure x y) z)) ≪≫
      (V.monoidal.tensorHom (𝟙 _) (𝟙 _)).functor.mapIso (V.assocPure x y z) ≪≫
        V.box.mapPure (𝟙 _) (𝟙 _) x (V.box.pure y z)) (ω_eq φ a b c)
  exact Eq.trans rfl (e.trans (omega_core V x y z))

/-- The image of a pure tensor with the unit object under the left unitor. -/
theorem extUnit_hom : extUnit (hom φ) x = V.leftPure x := by
  let A : FinSemisimpleLinCat.{w, v, u'} k := φ.word a
  let x : A := x
  have e := congrArg (fun t => (V.monoidal.tensorUnit.lApp A).functor.mapIso
      (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) (𝟙 _) V.unitObj x).symm ≪≫
    (appIso t (V.box.pure V.unitObj x)).symm ≪≫ V.leftPure x) (γ_eq φ a)
  exact Eq.trans rfl (e.trans (gamma_core V x))

end Model

section Composite

variable {V} {B : SymMonBicat.{w₂, v₂, u₂}} (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
  {P : SymmetricMonoidalPresentation.{u}} (φ : P.Model B) {a b c a' b' : P.freeQuotient.carrier}
  (x : (linear Z).obj (φ.word a)) (y : (linear Z).obj (φ.word b)) (z : (linear Z).obj (φ.word c))

/-- The homomorphism of the model, followed by `Z`. -/
abbrev imageHom : SymmetricMonoidalHomomorphism P.freeQuotient V.toSymMonBicat := (hom φ).comp Z

/-- The exterior product of the composite is that of `Z`. -/
def extIso : ext (imageHom Z φ) (a := a) (b := b) x y ≅ ext Z x y :=
  unitIso Z (ext Z x y)

/-- The image of an exterior product under a tensor product of sentences. -/
theorem extMap_comp (s : a ⟶ a') (t : b ⟶ b') :
    extMap (imageHom Z φ) s t x y ≪≫ extIso Z φ (a := a') (b := b') _ _ =
      (image (linear Z) (B.monoidal.tensorHom (φ.sentence s) (φ.sentence t))).functor.mapIso
          (extIso Z φ x y) ≪≫
        extMap Z (φ.sentence s) (φ.sentence t) x y :=
  square_core (Z.mapId _) (Z.mapId _) _ _ (comp_χ (φ := φ) Z s t) (V.box.mapPure _ _ x y)

/-- The image of an exterior product under the braiding. -/
theorem extBraid_comp :
    extBraid (imageHom Z φ) (a := a) (b := b) x y ≪≫ extIso Z φ y x =
      (image (linear Z) (B.symmetric.braiding.bApp (φ.word a) (φ.word b))).functor.mapIso
          (extIso Z φ x y) ≪≫ extBraid Z x y :=
  square_core (Z.mapId _) (Z.mapId _) _ _ (comp_u (φ := φ) Z a b) (V.braidPure x y)

/-- The image of an exterior product of three objects under the associator. -/
theorem extAssoc_comp :
    extAssoc (imageHom Z φ) (a := a) (b := b) (c := c) x y z ≪≫
        extIso Z φ (a := a) (b := b.tensor c) x _ ≪≫
          (tensorFunctor Z _ _).functor.mapIso (V.pureIso (Iso.refl x) (extIso Z φ y z)) =
      (image (linear Z) (B.monoidal.assocApp (φ.word a) (φ.word b) (φ.word c))).functor.mapIso
          (extIso Z φ (a := a.tensor b) (b := c) _ z ≪≫ (tensorFunctor Z _ _).functor.mapIso
            (V.pureIso (extIso Z φ x y) (Iso.refl z))) ≪≫
        extAssoc Z x y z :=
  assoc_core V (Z.mapId _) (Z.mapId _) (Z.mapId _) (Z.mapId _) _ _ (comp_ω (φ := φ) Z a b c) x y z

/-- The image of an exterior product with the generator under the left unitor. -/
theorem extUnit_comp :
    extUnit (imageHom Z φ) (a := a) x =
      (image (linear Z) (B.monoidal.tensorUnit.lApp (φ.word a))).functor.mapIso
          (extIso Z φ (a := .unit) (b := a) _ x ≪≫ (tensorFunctor Z _ _).functor.mapIso
            (V.pureIso (unitIso Z (generator Z)) (Iso.refl x))) ≪≫
        extUnit Z x :=
  unit_core V (Z.mapId _) (Z.mapId _) _ _ (comp_γ (φ := φ) Z a) x

end Composite

end BordismPresentation.WordCells
