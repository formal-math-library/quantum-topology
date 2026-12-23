import Canon.CategoryTheory.Triangulated.TStructure.Realization
import Mathlib.Algebra.Category.ModuleCat.Abelian

universe w v u

open CategoryTheory Limits Triangulated

namespace RT.Witnesses.CategoryTheory.Triangulated.TStructure.Realization

variable (H : Type u) [Category.{v} H] [Abelian H] [HasDerivedCategory.{w} H]

/-- The canonical t-structure on `D(H)`. -/
noncomputable abbrev tD : TStructure (DerivedCategory H) := DerivedCategory.TStructure.t

/-- `H` is the heart of the canonical t-structure on `D(H)`, through `A ↦ A[0]`. -/
noncomputable instance heartSingle : (tD H).Heart H where
  ι := DerivedCategory.singleFunctor H 0
  essImage_eq_heart := by
    ext X
    rw [TStructure.mem_heart_iff]
    constructor
    · rintro ⟨A, ⟨e⟩⟩
      exact ⟨(tD H).isLE_of_iso e 0, (tD H).isGE_of_iso e 0⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨A, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
      exact ⟨A, ⟨e.symm⟩⟩

variable {H}

lemma isIso_homology_truncLEι (X : DerivedCategory H) :
    IsIso ((DerivedCategory.homologyFunctor H 0).map (((tD H).truncLEι 0).app X)) := by
  have hT := (tD H).triangleLEGE_distinguished 0 1 rfl X
  have h₁ : Epi ((DerivedCategory.homologyFunctor H 0).map
      (((tD H).triangleLEGE 0 1 rfl).obj X).mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT]
    exact IsZero.eq_of_tgt (DerivedCategory.isZero_of_isGE
      (((tD H).truncGE 1).obj X) 1 0 (by omega)) _ _
  have h₂ : Mono ((DerivedCategory.homologyFunctor H 0).map
      (((tD H).triangleLEGE 0 1 rfl).obj X).mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (-1) 0]
    exact IsZero.eq_of_src (DerivedCategory.isZero_of_isGE
      (((tD H).truncGE 1).obj X) 1 (-1) (by omega)) _ _
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ h₂ h₁

lemma isIso_homology_truncGEπ (X : DerivedCategory H) :
    IsIso ((DerivedCategory.homologyFunctor H 0).map (((tD H).truncGEπ 0).app X)) := by
  have hT := (tD H).triangleLEGE_distinguished (-1) 0 (by omega) X
  have h₁ : Epi ((DerivedCategory.homologyFunctor H 0).map
      (((tD H).triangleLEGE (-1) 0 (by omega)).obj X).mor₂) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 1]
    exact IsZero.eq_of_tgt (DerivedCategory.isZero_of_isLE
      (((tD H).truncLE (-1)).obj X) (-1) 1 (by omega)) _ _
  have h₂ : Mono ((DerivedCategory.homologyFunctor H 0).map
      (((tD H).triangleLEGE (-1) 0 (by omega)).obj X).mor₂) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT]
    exact IsZero.eq_of_src (DerivedCategory.isZero_of_isLE
      (((tD H).truncLE (-1)).obj X) (-1) 0 (by omega)) _ _
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ h₂ h₁

/-- `H^0(τ≥0 τ≤0 X) ≅ H^0(X)`, through `τ≥0 τ≤0 X ← τ≤0 X → X`. -/
noncomputable def homologyTruncIso :
    (tD H).truncGELE 0 0 ⋙ DerivedCategory.homologyFunctor H 0 ≅
      DerivedCategory.homologyFunctor H 0 :=
  NatIso.ofComponents (fun X ↦
    have := isIso_homology_truncGEπ (((tD H).truncLE 0).obj X)
    have := isIso_homology_truncLEι X
    (asIso ((DerivedCategory.homologyFunctor H 0).map
      (((tD H).truncGEπ 0).app (((tD H).truncLE 0).obj X)))).symm ≪≫
      asIso ((DerivedCategory.homologyFunctor H 0).map (((tD H).truncLEι 0).app X)))
    (fun {X Y} f ↦ by
      have := isIso_homology_truncGEπ (((tD H).truncLE 0).obj X)
      have := isIso_homology_truncGEπ (((tD H).truncLE 0).obj Y)
      have h₁ := ((tD H).truncGEπ 0).naturality (((tD H).truncLE 0).map f)
      have h₂ := ((tD H).truncLEι 0).naturality f
      dsimp at h₁ h₂ ⊢
      rw [← cancel_epi ((DerivedCategory.homologyFunctor H 0).map
        (((tD H).truncGEπ 0).app (((tD H).truncLE 0).obj X))), ← Functor.map_comp_assoc, ← h₁]
      simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
      rw [← Functor.map_comp, ← Functor.map_comp, h₂])

/-- For `e : Z ≅ A[0]`, the isomorphism `Z ≅ H^0(Z)[0]` it induces (it does not depend on `e`,
by `single_homology_naturality`). -/
noncomputable def isoSingleHomology {Z : DerivedCategory H} {A : H}
    (e : Z ≅ (DerivedCategory.singleFunctor H 0).obj A) :
    Z ≅ (DerivedCategory.singleFunctor H 0).obj ((DerivedCategory.homologyFunctor H 0).obj Z) :=
  e ≪≫ (DerivedCategory.singleFunctor H 0).mapIso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso H 0).app A).symm ≪≫
      (DerivedCategory.homologyFunctor H 0).mapIso e.symm)

lemma single_homology_naturality {Z Z' : DerivedCategory H} {A A' : H}
    (e : Z ≅ (DerivedCategory.singleFunctor H 0).obj A)
    (e' : Z' ≅ (DerivedCategory.singleFunctor H 0).obj A') (f : Z ⟶ Z') :
    (isoSingleHomology e).hom ≫ (DerivedCategory.singleFunctor H 0).map
      ((DerivedCategory.homologyFunctor H 0).map f) = f ≫ (isoSingleHomology e').hom := by
  obtain ⟨g, hg⟩ : ∃ g, (DerivedCategory.singleFunctor H 0).map g = e.inv ≫ f ≫ e'.hom :=
    ⟨_, Functor.map_preimage _ _⟩
  have hf : f = e.hom ≫ (DerivedCategory.singleFunctor H 0).map g ≫ e'.inv := by
    rw [hg]; simp
  subst hf
  have hσ := (DerivedCategory.singleFunctorCompHomologyFunctorIso H 0).inv.naturality g
  dsimp at hσ
  simp only [isoSingleHomology, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  simp only [← Functor.map_comp]
  congr 1
  rw [reassoc_of% hσ]
  simp

lemma exists_iso_single_truncGELE (X : DerivedCategory H) :
    ∃ A, Nonempty (((tD H).truncGELE 0 0).obj X ≅ (DerivedCategory.singleFunctor H 0).obj A) :=
  DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE _ 0

/-- `τ≥0 τ≤0 X ≅ H^0(τ≥0 τ≤0 X)[0]`, naturally in `X`. -/
noncomputable def truncGELEIsoSingle :
    (tD H).truncGELE 0 0 ≅ (tD H).truncGELE 0 0 ⋙ DerivedCategory.homologyFunctor H 0 ⋙
      DerivedCategory.singleFunctor H 0 :=
  NatIso.ofComponents
    (fun X ↦ isoSingleHomology (exists_iso_single_truncGELE X).choose_spec.some)
    (fun _ ↦ (single_homology_naturality _ _ _).symm)

/-- `^pH^0 X = τ≥0 τ≤0 X ≅ H^0(X)[0]`. -/
noncomputable def truncGELEIsoHomology :
    (tD H).truncGELE 0 0 ≅ DerivedCategory.homologyFunctor H 0 ⋙
      DerivedCategory.singleFunctor H 0 :=
  truncGELEIsoSingle ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight homologyTruncIso _

/-- `^pH^n X = τ≥0 τ≤0 (X[n]) ≅ H^n(X)[0]`. -/
noncomputable def shiftTruncGELEIsoHomology (n : ℤ) :
    shiftFunctor (DerivedCategory H) n ⋙ (tD H).truncGELE 0 0 ≅
      DerivedCategory.homologyFunctor H n ⋙ DerivedCategory.singleFunctor H 0 :=
  Functor.isoWhiskerLeft _ truncGELEIsoHomology ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((DerivedCategory.homologyFunctor H 0).shiftIso n 0 n (add_zero n)) _

/-- On `A[0]` in the heart, `A[0] ≅ τ≥0 τ≤0 (A[0]) ≅ H^0(A[0])[0]` is `A[0] ≅ H^0(A[0])[0]`. -/
lemma truncGELEIsoHomology_single (A : H) :
    inv (((tD H).truncLEι 0).app ((DerivedCategory.singleFunctor H 0).obj A)) ≫
      ((tD H).truncGEπ 0).app (((tD H).truncLE 0).obj
        ((DerivedCategory.singleFunctor H 0).obj A)) ≫
      truncGELEIsoHomology.hom.app ((DerivedCategory.singleFunctor H 0).obj A) =
    (DerivedCategory.singleFunctor H 0).map
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso H 0).inv.app A) := by
  have key := single_homology_naturality (Iso.refl ((DerivedCategory.singleFunctor H 0).obj A))
    (exists_iso_single_truncGELE ((DerivedCategory.singleFunctor H 0).obj A)).choose_spec.some
    (inv (((tD H).truncLEι 0).app ((DerivedCategory.singleFunctor H 0).obj A)) ≫
      ((tD H).truncGEπ 0).app (((tD H).truncLE 0).obj
        ((DerivedCategory.singleFunctor H 0).obj A)))
  have := isIso_homology_truncGEπ (((tD H).truncLE 0).obj
    ((DerivedCategory.singleFunctor H 0).obj A))
  have := isIso_homology_truncLEι ((DerivedCategory.singleFunctor H 0).obj A)
  simp only [truncGELEIsoHomology, truncGELEIsoSingle, homologyTruncIso, Iso.trans_hom,
    NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  rw [← reassoc_of% key]
  simp [isoSingleHomology, Functor.map_inv]

lemma homology_shiftIso_single (n : ℤ) (Y : DerivedCategory H) :
    ((DerivedCategory.homologyFunctor H 0).shift 0).map
        ((shiftFunctorCompIsoId (DerivedCategory H) (-n) n (neg_add_cancel n)).inv.app Y) ≫
      ((DerivedCategory.homologyFunctor H 0).shiftIso n 0 n (add_zero n)).hom.app
        ((shiftFunctor _ (-n)).obj Y) =
    ((DerivedCategory.homologyFunctor H 0).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app Y := by
  symm
  rw [← Iso.app_inv, ← Category.id_comp (Iso.app ((DerivedCategory.homologyFunctor H 0).shiftIso
    (-n) n 0 (neg_add_cancel n)) Y).inv, Iso.comp_inv_eq, Iso.app_hom, Category.assoc,
    Functor.shiftIso_hom_app_comp _ n (-n) 0 (neg_add_cancel n) 0 n 0 (add_zero n)
      (neg_add_cancel n), Functor.shiftIso_zero_hom_app]
  simp only [← Functor.map_comp, shiftFunctorCompIsoId, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  exact (CategoryTheory.Functor.map_id _ _).symm

variable (H) in
/-- The canonical isomorphisms `^pH^i K ≅ H^i(K)` for the canonical t-structure on `D(H)`, whose
realization functor `Dᵇ(H) ⥤ D(H)` is the inclusion (BBD 3.1.14 for `D = D(H)`). -/
noncomputable def realizationCohomologyIsoDerived :
    (tD H).RealizationCohomologyIso H (DerivedCategory.Bounded.ι (C := H)) where
  heartIso := ObjectProperty.liftCompιIso _ _ _
  iso i := Functor.isoWhiskerLeft _ (shiftTruncGELEIsoHomology i)
  iso_single n A := by
    have hc := (shiftTruncGELEIsoHomology (H := H) n).hom.naturality
      ((DerivedCategory.Bounded.ι.commShiftIso (-n)).inv.app
        ((DerivedCategory.Bounded.singleFunctor H 0).obj A))
    have hε := (truncGELEIsoHomology (H := H)).hom.naturality
      ((shiftFunctorCompIsoId (DerivedCategory H) (-n) n (neg_add_cancel n)).inv.app
        ((DerivedCategory.singleFunctor H 0).obj A))
    have hA := truncGELEIsoHomology_single A
    have hB := homology_shiftIso_single n ((DerivedCategory.singleFunctor H 0).obj A)
    have hΨ : ∀ Z, (shiftTruncGELEIsoHomology (H := H) n).hom.app Z =
        truncGELEIsoHomology.hom.app ((shiftFunctor _ n).obj Z) ≫ 𝟙 _ ≫
          (DerivedCategory.singleFunctor H 0).map
            (((DerivedCategory.homologyFunctor H 0).shiftIso n 0 n (add_zero n)).hom.app Z) :=
      fun _ ↦ rfl
    dsimp at hc hε
    show inv (((tD H).truncLEι 0).app ((DerivedCategory.singleFunctor H 0).obj A)) ≫
        ((tD H).truncGEπ 0).app (((tD H).truncLE 0).obj
          ((DerivedCategory.singleFunctor H 0).obj A)) ≫
        ((tD H).truncGE 0).map (((tD H).truncLE 0).map
          (𝟙 _ ≫ (shiftFunctorCompIsoId (DerivedCategory H) (-n) n (neg_add_cancel n)).inv.app
            ((DerivedCategory.singleFunctor H 0).obj A) ≫
            (shiftFunctor (DerivedCategory H) n).map
              ((DerivedCategory.Bounded.ι.commShiftIso (-n)).inv.app
                ((DerivedCategory.Bounded.singleFunctor H 0).obj A)))) ≫
        (shiftTruncGELEIsoHomology n).hom.app ((shiftFunctor (DerivedCategory.Bounded H) (-n)).obj
          ((DerivedCategory.Bounded.singleFunctor H 0).obj A)).obj =
      (DerivedCategory.singleFunctor H 0).map
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso H 0).inv.app A ≫
        ((DerivedCategory.homologyFunctor H 0).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app
          ((DerivedCategory.singleFunctor H 0).obj A) ≫
        (DerivedCategory.homologyFunctor H n).map
          ((DerivedCategory.Bounded.ι.commShiftIso (-n)).inv.app
            ((DerivedCategory.Bounded.singleFunctor H 0).obj A)))
    have key : inv (((tD H).truncLEι 0).app ((DerivedCategory.singleFunctor H 0).obj A)) ≫
        ((tD H).truncGEπ 0).app (((tD H).truncLE 0).obj
          ((DerivedCategory.singleFunctor H 0).obj A)) ≫
        ((tD H).truncGE 0).map (((tD H).truncLE 0).map
          ((shiftFunctorCompIsoId (DerivedCategory H) (-n) n (neg_add_cancel n)).inv.app
            ((DerivedCategory.singleFunctor H 0).obj A))) ≫
        (shiftTruncGELEIsoHomology n).hom.app ((shiftFunctor (DerivedCategory H) (-n)).obj
          ((DerivedCategory.singleFunctor H 0).obj A)) =
        (DerivedCategory.singleFunctor H 0).map
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso H 0).inv.app A ≫
          ((DerivedCategory.homologyFunctor H 0).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app
            ((DerivedCategory.singleFunctor H 0).obj A)) := by
      rw [hΨ, Category.id_comp]
      erw [reassoc_of% hε]
      rw [reassoc_of% hA, ← hB]
      refine Eq.trans ?_ ((DerivedCategory.singleFunctor H 0).map_comp _ _).symm
      congr 1
      exact ((DerivedCategory.singleFunctor H 0).map_comp _ _).symm
    simp only [Category.id_comp, Functor.map_comp, Category.assoc]
    erw [hc]
    erw [reassoc_of% key, ← Functor.map_comp, Category.assoc]
    exact (DerivedCategory.singleFunctor H 0).map_comp _ _

attribute [local instance] HasDerivedCategory.standard

/-- The canonical isomorphisms `^pH^i K ≅ H^i(K)` of BBD 3.1.14 for `H` the category of
`ℚ`-vector spaces: the canonical t-structure on `D(Mod ℚ)`, heart `Mod ℚ` through `A ↦ A[0]`,
realization `Dᵇ(Mod ℚ) ⥤ D(Mod ℚ)` the inclusion, `heartIso` the identity, and
`iso i : τ≥0 τ≤0 (K[i]) ≅ H^i(K)[0]`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.14 (the case `D = D(A)`).
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
noncomputable def realizationCohomologyIsoRat :
    (DerivedCategory.TStructure.t (C := ModuleCat.{0} ℚ)).RealizationCohomologyIso
      (ModuleCat.{0} ℚ) (DerivedCategory.Bounded.ι (C := ModuleCat.{0} ℚ)) :=
  realizationCohomologyIsoDerived (ModuleCat.{0} ℚ)

end RT.Witnesses.CategoryTheory.Triangulated.TStructure.Realization

