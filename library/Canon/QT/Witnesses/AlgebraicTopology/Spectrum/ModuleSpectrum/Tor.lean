import Canon.AlgebraicTopology.Spectrum.ModuleSpectrum.Tor
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.ObjectProperty.ShiftAdditive
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Spectrum.ModuleSpectrum.Tor

/-- `ℚ`-modules. -/
abbrev QMod := ModuleCat.{0} ℚ

/-- Cochain complexes of `ℚ`-modules: the chain-level model of `Hℚ`-modules. -/
abbrev QComplex := CochainComplex QMod ℤ

/-- Total tensor products of complexes of `ℚ`-modules exist. -/
instance (K L : QComplex) : CochainComplex.HasMapBifunctor K L (curriedTensor QMod) :=
  fun _ => inferInstance
/-- The evaluation pairing `µ : V ⊗ V^∨ → ℚ`, `v ⊗ f ↦ f v`, of `V = ℚ²`: an object of `D(C)` for
`C = ModuleCat ℚ` (Lurie, Higher Algebra, Remark 5.2.5.11, p. 861). -/
def evalPairing : DualityPairing QMod where
  left := ModuleCat.of ℚ (Fin 2 → ℚ)
  right := ModuleCat.of ℚ (Module.Dual ℚ (Fin 2 → ℚ))
  pairing := ModuleCat.ofHom (contractRight ℚ (Fin 2 → ℚ))

/-- The total tensor product of complexes. -/
abbrev tensorQ : QComplex ⥤ QComplex ⥤ QComplex := (curriedTensor QMod).map₂CochainComplex

/-- `- ⊗ N` is additive on morphisms. -/
theorem mapBifunctorMap_add_left {K L : QComplex} (f g : K ⟶ L) (N : QComplex) :
    HomologicalComplex.mapBifunctorMap (f + g) (𝟙 N) (curriedTensor QMod) (ComplexShape.up ℤ) =
      HomologicalComplex.mapBifunctorMap f (𝟙 N) (curriedTensor QMod) (ComplexShape.up ℤ) +
        HomologicalComplex.mapBifunctorMap g (𝟙 N) (curriedTensor QMod) (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ (fun j => ?_)
  refine HomologicalComplex.mapBifunctor.hom_ext (fun i₁ i₂ h => ?_)
  simp

/-- `M ⊗ -` is additive on morphisms. -/
theorem mapBifunctorMap_add_right (M : QComplex) {K L : QComplex} (f g : K ⟶ L) :
    HomologicalComplex.mapBifunctorMap (𝟙 M) (f + g) (curriedTensor QMod) (ComplexShape.up ℤ) =
      HomologicalComplex.mapBifunctorMap (𝟙 M) f (curriedTensor QMod) (ComplexShape.up ℤ) +
        HomologicalComplex.mapBifunctorMap (𝟙 M) g (curriedTensor QMod) (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ (fun j => ?_)
  refine HomologicalComplex.mapBifunctor.hom_ext (fun i₁ i₂ h => ?_)
  simp

/-- `- ⊗ N` is additive. -/
theorem tensorQ_flip_additive (N : QComplex) : (tensorQ.flip.obj N).Additive where
  map_add {_ _} f g := mapBifunctorMap_add_left f g N

/-- `M ⊗ -` is additive. -/
theorem tensorQ_additive (M : QComplex) : (tensorQ.obj M).Additive where
  map_add {_ _} f g := mapBifunctorMap_add_right M f g

/-- `ℚ` in degree `0`: the sphere and `R = Hℚ` in the model. -/
abbrev sphereQ : QComplex := (HomologicalComplex.single QMod (ComplexShape.up ℤ) 0).obj (𝟙_ QMod)

/-- `ℚ[0] ⊗ ℚ[0]`. -/
abbrev sphereTensor : QComplex :=
  HomologicalComplex.mapBifunctor sphereQ sphereQ (curriedTensor QMod) (ComplexShape.up ℤ)

/-- `ℚ ≅ ℚ ⊗ ℚ`, included as the `(0, 0)` summand of `(ℚ[0] ⊗ ℚ[0])⁰`. -/
def oneX : 𝟙_ QMod ⟶ sphereTensor.X 0 :=
  (λ_ _).inv ≫ ((HomologicalComplex.singleObjXSelf _ _ _).inv ⊗ₘ
      (HomologicalComplex.singleObjXSelf _ _ _).inv) ≫
    HomologicalComplex.ιMapBifunctor sphereQ sphereQ (curriedTensor QMod) (ComplexShape.up ℤ)
      0 0 0 (by simp)

/-- `oneX` is a cycle. -/
theorem oneX_d (k : ℤ) (hk : (ComplexShape.up ℤ).Rel 0 k) : oneX ≫ sphereTensor.d 0 k = 0 := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add]
  simp only [oneX, Category.assoc, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ hk,
    HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ hk]
  simp [HomologicalComplex.single_obj_d]

/-- The unit `1 : ℚ[0] → ℚ[0] ⊗ ℚ[0]`. -/
def oneQ : sphereQ ⟶ (tensorQ.obj sphereQ).obj sphereQ :=
  HomologicalComplex.mkHomFromSingle oneX oneX_d

/-- Complexes with zero differential: graded `ℚ`-vector spaces. -/
def zeroDiff : ObjectProperty QComplex := fun K => ∀ i j, K.d i j = 0

instance (n : ℤ) : zeroDiff.IsStableUnderShiftBy n where
  le_shift K hK i j :=
    (CochainComplex.shiftFunctor_obj_d' K n i j).trans (by
      rw [hK (i + n) (j + n), smul_zero]
      ext
      rfl)

instance : zeroDiff.IsStableUnderShift ℤ where

/-- Graded `ℚ`-vector spaces, as complexes with zero differential. -/
abbrev GrQ := zeroDiff.FullSubcategory

/-- The homotopy category of complexes of `ℚ`-modules (`≃ D(ℚ)`). -/
abbrev HoQ := HomotopyCategory QMod (ComplexShape.up ℤ)

/-- The quotient functor to the homotopy category. -/
abbrev quotQ : QComplex ⥤ HoQ := HomotopyCategory.quotient QMod (ComplexShape.up ℤ)

section Postcomp

variable {C₁ C₂ D E : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* E]
  [Preadditive D] [Preadditive E] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]

omit [Preadditive D] [Preadditive E] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive] in
/-- A functor commuting with shifts carries `shiftFunctorComm` to `shiftFunctorComm`. -/
theorem map_shiftFunctorComm_inv_app_comp (H : D ⥤ E) [H.CommShift ℤ] (Y : D) (m n : ℤ) :
    H.map ((shiftFunctorComm D m n).inv.app Y) ≫ (H.commShiftIso n).hom.app (Y⟦m⟧) ≫
        ((H.commShiftIso m).hom.app Y)⟦n⟧' =
      (H.commShiftIso m).hom.app (Y⟦n⟧) ≫ ((H.commShiftIso n).hom.app Y)⟦m⟧' ≫
        (shiftFunctorComm E m n).inv.app (H.obj Y) := by
  rw [← cancel_epi (H.map ((shiftFunctorComm D m n).hom.app Y)), ← H.map_comp_assoc,
    Iso.hom_inv_id_app, H.map_id, Category.id_comp, H.map_shiftFunctorComm_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

omit [∀ n : ℤ, (shiftFunctor E n).Additive] in
/-- The compatibility `comm` of `commShift₂IntPostcomp`. -/
theorem commShift₂IntPostcomp_comm (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (H : D ⥤ E)
    [H.CommShift ℤ] [H.Additive] (X₁ : C₁) (X₂ : C₂) (m n : ℤ) :
    (H.map (((G.obj (X₁⟦m⟧)).commShiftIso n).hom.app X₂) ≫
        (H.commShiftIso n).hom.app ((G.obj (X₁⟦m⟧)).obj X₂)) ≫
      (H.map (((G.flip.obj X₂).commShiftIso m).hom.app X₁) ≫
        (H.commShiftIso m).hom.app ((G.obj X₁).obj X₂))⟦n⟧' =
    (H.map (((G.flip.obj (X₂⟦n⟧)).commShiftIso m).hom.app X₁) ≫
        (H.commShiftIso m).hom.app ((G.obj X₁).obj (X₂⟦n⟧))) ≫
      (H.map (((G.obj X₁).commShiftIso n).hom.app X₂) ≫
        (H.commShiftIso n).hom.app ((G.obj X₁).obj X₂))⟦m⟧' ≫
      (shiftFunctorComm E m n).inv.app (H.obj ((G.obj X₁).obj X₂)) ≫
        ((m * n).negOnePow • 𝟙 _) := by
  have h := G.commShift₂_comm .int X₁ X₂ m n
  simp only [CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow] at h
  simp only [Functor.map_comp, Category.assoc, Units.smul_def, Preadditive.comp_zsmul,
    Category.comp_id]
  rw [← Functor.commShiftIso_hom_naturality_assoc, ← H.map_comp_assoc, h]
  simp only [Functor.map_comp, Units.smul_def, Functor.map_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id,
    Category.assoc, shiftComm, Iso.app_inv, Functor.comp_obj, Functor.flip_obj_obj]
  congr 1
  rw [map_shiftFunctorComm_inv_app_comp, Functor.commShiftIso_hom_naturality_assoc]

/-- A bifunctor commuting with shifts, followed by an additive functor commuting with shifts,
commutes with shifts. -/
@[instance_reducible]
def commShift₂IntPostcomp (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (H : D ⥤ E) [H.CommShift ℤ]
    [H.Additive] : (G ⋙ (Functor.whiskeringRight C₂ D E).obj H).CommShift₂Int where
  commShiftObj X₁ := Functor.CommShift.comp (G.obj X₁) H
  commShift_map f := inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight (G.map f) H) ℤ)
  commShiftFlipObj X₂ := Functor.CommShift.comp (G.flip.obj X₂) H
  commShift_flip_map g := inferInstanceAs
    (NatTrans.CommShift (Functor.whiskerRight (G.flip.map g) H) ℤ)
  comm X₁ X₂ m n := by
    simp only [CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow]
    convert commShift₂IntPostcomp_comm G H X₁ X₂ m n using 3
    all_goals first | rfl | exact Functor.commShiftIso_comp_hom_app _ _ _ _ |
      exact congrArg _ (Functor.commShiftIso_comp_hom_app _ _ _ _)

omit [Preadditive D] [Preadditive E] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive] in
/-- Two functors identified with a third, compatibly with shifts, by isomorphisms that agree at
`X`, act in the same way on `a : X⟦k⟧ ⟶ X`. -/
theorem balance_of_unitors {F₁ F₂ F : D ⥤ E} [F₁.CommShift ℤ] [F₂.CommShift ℤ] [F.CommShift ℤ]
    (τ₁ : F₁ ≅ F) (τ₂ : F₂ ≅ F) [NatTrans.CommShift τ₁.hom ℤ] [NatTrans.CommShift τ₂.hom ℤ]
    (X : D) (e : F₁.obj X ≅ F₂.obj X) (h : τ₁.hom.app X = e.hom ≫ τ₂.hom.app X) (k : ℤ)
    (a : X⟦k⟧ ⟶ X) :
    (F₁.commShiftIso k).inv.app X ≫ F₁.map a ≫ e.hom =
      e.hom⟦k⟧' ≫ (F₂.commShiftIso k).inv.app X ≫ F₂.map a := by
  rw [← cancel_mono (τ₂.hom.app X), Category.assoc, Category.assoc, ← h, Category.assoc,
    Category.assoc, τ₁.hom.naturality a, τ₂.hom.naturality a, NatTrans.app_shift_assoc τ₁.hom,
    NatTrans.app_shift_assoc τ₂.hom, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc, h,
    Functor.map_comp_assoc]

end Postcomp

/-- The total tensor product on graded `ℚ`-vector spaces, at the chain level. -/
abbrev tensorGr₀ : GrQ ⥤ GrQ ⥤ QComplex :=
  zeroDiff.ι ⋙ tensorQ ⋙ (Functor.whiskeringLeft GrQ QComplex QComplex).obj zeroDiff.ι

instance : tensorGr₀.CommShift₂Int := inferInstance

/-- The relative tensor product `⊗_{Hℚ}` on graded `ℚ`-vector spaces, read in `K(ℚ)`. -/
abbrev tensorGr : GrQ ⥤ GrQ ⥤ HoQ :=
  tensorGr₀ ⋙ (Functor.whiskeringRight GrQ QComplex HoQ).obj quotQ

instance : tensorGr.CommShift₂Int := commShift₂IntPostcomp tensorGr₀ quotQ

/-- The unit `ℚ[0]` is the generator `1 ∈ ℚ` in degree `0`. -/
abbrev unitQ : 𝟙_ QMod ⟶ sphereQ.X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ QMod)).inv

/-- The right unitor `K ⊗ ℚ[0] ≅ K` of complexes. -/
def ρQ (K : QComplex) :
    HomologicalComplex.mapBifunctor K sphereQ (curriedTensor QMod) (ComplexShape.up ℤ) ≅ K :=
  HomologicalComplex.rightUnitor K

/-- The left unitor `ℚ[0] ⊗ K ≅ K` of complexes. -/
def lamQ (K : QComplex) :
    HomologicalComplex.mapBifunctor sphereQ K (curriedTensor QMod) (ComplexShape.up ℤ) ≅ K :=
  HomologicalComplex.leftUnitor K

theorem ρQ_inv_f (K : QComplex) (i : ℤ) :
    (ρQ K).inv.f i = (ρ_ (K.X i)).inv ≫ (K.X i ◁ unitQ) ≫
      HomologicalComplex.ιMapBifunctor K sphereQ (curriedTensor QMod) (ComplexShape.up ℤ)
        i 0 i (add_zero i) :=
  HomologicalComplex.rightUnitor'_inv K i

theorem lamQ_inv_f (K : QComplex) (i : ℤ) :
    (lamQ K).inv.f i = (λ_ (K.X i)).inv ≫ (unitQ ▷ K.X i) ≫
      HomologicalComplex.ιMapBifunctor sphereQ K (curriedTensor QMod) (ComplexShape.up ℤ)
        0 i i (zero_add i) :=
  HomologicalComplex.leftUnitor'_inv K i

theorem ρ_inv_unitQ_naturality {A B : QMod} (g : A ⟶ B) :
    (ρ_ A).inv ≫ A ◁ unitQ ≫ g ▷ sphereQ.X 0 = g ≫ (ρ_ B).inv ≫ B ◁ unitQ := by
  rw [whisker_exchange, rightUnitor_inv_naturality_assoc]

theorem lam_inv_unitQ_naturality {A B : QMod} (g : A ⟶ B) :
    (λ_ A).inv ≫ unitQ ▷ A ≫ sphereQ.X 0 ◁ g = g ≫ (λ_ B).inv ≫ unitQ ▷ B := by
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]

theorem ρQ_inv_naturality {K L : QComplex} (f : K ⟶ L) :
    (ρQ K).inv ≫ HomologicalComplex.mapBifunctorMap f (𝟙 sphereQ) (curriedTensor QMod)
      (ComplexShape.up ℤ) = f ≫ (ρQ L).inv := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ρQ_inv_f, ρQ_inv_f]
  erw [Category.assoc, Category.assoc, HomologicalComplex.ι_mapBifunctorMap]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp, reassoc_of% (ρ_inv_unitQ_naturality (f.f i))]

theorem lamQ_inv_naturality {K L : QComplex} (f : K ⟶ L) :
    (lamQ K).inv ≫ HomologicalComplex.mapBifunctorMap (𝟙 sphereQ) f (curriedTensor QMod)
      (ComplexShape.up ℤ) = f ≫ (lamQ L).inv := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, lamQ_inv_f, lamQ_inv_f]
  erw [Category.assoc, Category.assoc, HomologicalComplex.ι_mapBifunctorMap]
  simp only [curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
    MonoidalCategory.id_whiskerRight]
  erw [Category.id_comp, reassoc_of% (lam_inv_unitQ_naturality (f.f i))]

theorem ρQ_hom_naturality {K L : QComplex} (f : K ⟶ L) :
    HomologicalComplex.mapBifunctorMap f (𝟙 sphereQ) (curriedTensor QMod) (ComplexShape.up ℤ) ≫
      (ρQ L).hom = (ρQ K).hom ≫ f := by
  rw [← cancel_epi (ρQ K).inv, reassoc_of% (ρQ_inv_naturality f), Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id]

theorem lamQ_hom_naturality {K L : QComplex} (f : K ⟶ L) :
    HomologicalComplex.mapBifunctorMap (𝟙 sphereQ) f (curriedTensor QMod) (ComplexShape.up ℤ) ≫
      (lamQ L).hom = (lamQ K).hom ≫ f := by
  rw [← cancel_epi (lamQ K).inv, reassoc_of% (lamQ_inv_naturality f), Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id]

/-- `K ⊗ ℚ[0] ≅ K`, natural in `K`. -/
def rightUnitorQ : tensorQ.flip.obj sphereQ ≅ 𝟭 QComplex :=
  NatIso.ofComponents ρQ (fun f => ρQ_hom_naturality f)

/-- `ℚ[0] ⊗ K ≅ K`, natural in `K`. -/
def leftUnitorQ : tensorQ.obj sphereQ ≅ 𝟭 QComplex :=
  NatIso.ofComponents lamQ (fun f => lamQ_hom_naturality f)

theorem ρQ_inv_shift (K : QComplex) (n : ℤ) :
    (ρQ (K⟦n⟧)).inv ≫ (CochainComplex.mapBifunctorShift₁Iso K sphereQ (curriedTensor QMod) n).hom =
      (ρQ K).inv⟦n⟧' := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  erw [HomologicalComplex.comp_f, ρQ_inv_f, CochainComplex.shiftFunctor_map_f', ρQ_inv_f]
  erw [Category.assoc, Category.assoc, CochainComplex.ι_mapBifunctorShift₁Iso_hom_f _ _ _ _ _ _ _
    _ (i + n) (i + n) rfl rfl]
  have h1 : CochainComplex.shiftFunctorObjXIso K n i (i + n) rfl = Iso.refl _ := rfl
  have h2 : (CochainComplex.mapBifunctor K sphereQ (curriedTensor QMod)).shiftFunctorObjXIso n i
      (i + n) rfl = Iso.refl _ := rfl
  erw [h1, h2, Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

theorem lamQ_inv_shift (K : QComplex) (n : ℤ) :
    (lamQ (K⟦n⟧)).inv ≫
      (CochainComplex.mapBifunctorShift₂Iso sphereQ K (curriedTensor QMod) n).hom =
      (lamQ K).inv⟦n⟧' := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  erw [HomologicalComplex.comp_f, lamQ_inv_f, CochainComplex.shiftFunctor_map_f', lamQ_inv_f]
  erw [Category.assoc, Category.assoc, CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _
    _ (i + n) (i + n) rfl rfl]
  have h1 : CochainComplex.shiftFunctorObjXIso K n i (i + n) rfl = Iso.refl _ := rfl
  have h2 : (CochainComplex.mapBifunctor sphereQ K (curriedTensor QMod)).shiftFunctorObjXIso n i
      (i + n) rfl = Iso.refl _ := rfl
  erw [h1, h2, Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id, zero_mul, Int.negOnePow_zero, one_smul]
  rfl

theorem ρQ_hom_shift (K : QComplex) (n : ℤ) :
    (CochainComplex.mapBifunctorShift₁Iso K sphereQ (curriedTensor QMod) n).hom ≫
      (ρQ K).hom⟦n⟧' = (ρQ (K⟦n⟧)).hom := by
  rw [← cancel_epi (ρQ (K⟦n⟧)).inv, reassoc_of% (ρQ_inv_shift K n), ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Iso.inv_hom_id]

theorem lamQ_hom_shift (K : QComplex) (n : ℤ) :
    (CochainComplex.mapBifunctorShift₂Iso sphereQ K (curriedTensor QMod) n).hom ≫
      (lamQ K).hom⟦n⟧' = (lamQ (K⟦n⟧)).hom := by
  rw [← cancel_epi (lamQ (K⟦n⟧)).inv, reassoc_of% (lamQ_inv_shift K n), ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Iso.inv_hom_id]

/-- `ℚ[0]` has zero differential. -/
theorem zeroDiff_sphereQ : zeroDiff sphereQ := fun i j =>
  HomologicalComplex.single_obj_d _ 0 _ i j

/-- `Hℚ = ℚ[0]` as a graded `ℚ`-vector space: `R` as a right and as a left module. -/
def sphereGr : GrQ := ⟨sphereQ, zeroDiff_sphereQ⟩

/-- The quotient map is faithful on complexes with zero differential: a null-homotopic map
between them is `d h + h d = 0`. -/
theorem quotQ_map_injective {K L : QComplex} (hK : zeroDiff K) (hL : zeroDiff L) {f g : K ⟶ L}
    (h : quotQ.map f = quotQ.map g) : f = g := by
  have H := HomotopyCategory.homotopyOfEq f g h
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  rw [H.comm i, dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i from by simp), hK, hL,
    Limits.zero_comp, Limits.comp_zero]
  erw [zero_add, zero_add]

/-- The forgetful functor `hMod_{Hℚ} → hSp_ℚ`: a graded vector space as an object of `K(ℚ)`. -/
abbrev forgetGr : GrQ ⥤ HoQ := zeroDiff.ι ⋙ quotQ

/-- The right unitor `M ⊗_{Hℚ} Hℚ ≃ M`. -/
def rightUnitorGr : tensorGr.flip.obj sphereGr ≅ forgetGr :=
  NatIso.ofComponents (fun M => quotQ.mapIso (ρQ M.obj)) (fun f =>
    (quotQ.map_comp _ _).symm.trans ((congrArg quotQ.map
      (ρQ_hom_naturality (zeroDiff.ι.map f))).trans (quotQ.map_comp _ _)))

/-- The left unitor `Hℚ ⊗_{Hℚ} N ≃ N`. -/
def leftUnitorGr : tensorGr.obj sphereGr ≅ forgetGr :=
  NatIso.ofComponents (fun M => quotQ.mapIso (lamQ M.obj)) (fun f =>
    (quotQ.map_comp _ _).symm.trans ((congrArg quotQ.map
      (lamQ_hom_naturality (zeroDiff.ι.map f))).trans (quotQ.map_comp _ _)))

theorem ρQ_gr_shift (M : GrQ) (n : ℤ) :
    HomologicalComplex.mapBifunctorMap ((zeroDiff.ι.commShiftIso n).hom.app M) (𝟙 sphereQ)
        (curriedTensor QMod) (ComplexShape.up ℤ) ≫
      (CochainComplex.mapBifunctorShift₁Iso M.obj sphereQ (curriedTensor QMod) n).hom ≫
        (ρQ M.obj).hom⟦n⟧' =
      (ρQ (M⟦n⟧).obj).hom ≫ (zeroDiff.ι.commShiftIso n).hom.app M := by
  rw [ρQ_hom_shift, ρQ_hom_naturality]
  rfl

theorem lamQ_gr_shift (M : GrQ) (n : ℤ) :
    HomologicalComplex.mapBifunctorMap (𝟙 sphereQ) ((zeroDiff.ι.commShiftIso n).hom.app M)
        (curriedTensor QMod) (ComplexShape.up ℤ) ≫
      (CochainComplex.mapBifunctorShift₂Iso sphereQ M.obj (curriedTensor QMod) n).hom ≫
        (lamQ M.obj).hom⟦n⟧' =
      (lamQ (M⟦n⟧).obj).hom ≫ (zeroDiff.ι.commShiftIso n).hom.app M := by
  rw [lamQ_hom_shift, lamQ_hom_naturality]
  rfl

instance : NatTrans.CommShift rightUnitorGr.hom ℤ where
  shift_comm n := by
    refine NatTrans.ext (funext fun M => ?_)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, rightUnitorGr, NatIso.ofComponents_hom_app]
    erw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Category.assoc,
      ← Functor.commShiftIso_hom_naturality, ← quotQ.map_comp_assoc, ← quotQ.map_comp_assoc]
    exact congrArg (fun g => quotQ.map g ≫ (quotQ.commShiftIso n).hom.app (zeroDiff.ι.obj M))
      ((Category.assoc _ _ _).trans (ρQ_gr_shift M n))

instance : NatTrans.CommShift leftUnitorGr.hom ℤ where
  shift_comm n := by
    refine NatTrans.ext (funext fun M => ?_)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, leftUnitorGr, NatIso.ofComponents_hom_app]
    erw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Category.assoc,
      ← Functor.commShiftIso_hom_naturality, ← quotQ.map_comp_assoc, ← quotQ.map_comp_assoc]
    exact congrArg (fun g => quotQ.map g ≫ (quotQ.commShiftIso n).hom.app (zeroDiff.ι.obj M))
      ((Category.assoc _ _ _).trans (lamQ_gr_shift M n))

theorem unitors_unitQ :
    (ρ_ (sphereQ.X 0)).inv ≫ sphereQ.X 0 ◁ unitQ =
      (λ_ (sphereQ.X 0)).inv ≫ unitQ ▷ sphereQ.X 0 := by
  rw [← cancel_epi unitQ, rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange, unitors_inv_equal]

/-- On `ℚ[0] ⊗ ℚ[0]` the two unitors agree. -/
theorem ρQ_sphereQ : (ρQ sphereQ).inv = (lamQ sphereQ).inv := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  rw [ρQ_inv_f, lamQ_inv_f]
  by_cases hi : i = 0
  · subst hi
    erw [reassoc_of% unitors_unitQ]
  · exact (HomologicalComplex.isZero_single_obj_X _ 0 _ i hi).eq_of_src _ _

/-- `- ⊗ N` is additive on graded vector spaces. -/
theorem tensorGr_flip_additive (N : GrQ) : (tensorGr.flip.obj N).Additive := by
  have := tensorQ_flip_additive (zeroDiff.ι.obj N)
  exact inferInstanceAs ((zeroDiff.ι ⋙ tensorQ.flip.obj (zeroDiff.ι.obj N) ⋙ quotQ).Additive)

/-- `M ⊗ -` is additive on graded vector spaces. -/
theorem tensorGr_additive (M : GrQ) : (tensorGr.obj M).Additive := by
  have := tensorQ_additive (zeroDiff.ι.obj M)
  exact inferInstanceAs ((zeroDiff.ι ⋙ tensorQ.obj (zeroDiff.ι.obj M) ⋙ quotQ).Additive)

theorem rightUnitorGr_sphereGr :
    rightUnitorGr.hom.app sphereGr = leftUnitorGr.hom.app sphereGr := by
  change quotQ.map (ρQ sphereQ).hom = quotQ.map (lamQ sphereQ).hom
  congr 1
  rw [← cancel_epi (ρQ sphereQ).inv, Iso.inv_hom_id, ρQ_sphereQ, Iso.inv_hom_id]

/-- The unit `η = 𝟙 : ℚ[0] → ℚ[0]` makes `Hℚ` free: `π_m M ≅ [Hℚ[m], M]`. -/
theorem unitGr_free (M : GrQ) (m : ℤ) : Function.Bijective (fun x : sphereGr⟦m⟧ ⟶ M =>
    (𝟙 (quotQ.obj sphereQ))⟦m⟧' ≫ (forgetGr.commShiftIso m).inv.app sphereGr ≫ forgetGr.map x) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hxy
    exact zeroDiff.ι.map_injective
      (quotQ_map_injective (sphereGr⟦m⟧).property M.property
        ((Iso.cancel_iso_inv_left ((forgetGr.commShiftIso m).app sphereGr) _ _).1 hxy))
  · obtain ⟨g, hg⟩ := quotQ.map_surjective ((forgetGr.commShiftIso m).hom.app sphereGr ≫ y)
    refine ⟨zeroDiff.ι.preimage g, ?_⟩
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.comp_map,
      Functor.map_preimage, hg]
    exact Iso.inv_hom_id_app_assoc _ _ _

/-- The `Hℚ` model of module spectra over an `E₁`-ring: `R = Hℚ` (the rational sphere),
`hRMod_R = hLMod_R` the homotopy category of `Hℚ`-modules, modelled by graded `ℚ`-vector spaces
(complexes with zero differential, `≃ D(ℚ)`), `hSp = K(ℚ) ≃ D(ℚ)` rational spectra, `⊗_R` the
total tensor product of complexes (Koszul signs), `𝕊 = R = ℚ[0]`, `η = 𝟙`, and the unitors of
the tensor product of complexes.
See more: Lurie, Higher Algebra, §7.2.1, prose before Definition 7.2.1.16 (p. 1234). -/
def homotopyDataHQ : ModuleSpectrum.HomotopyData GrQ GrQ HoQ where
  tensor := tensorGr
  additive_left := tensorGr_flip_additive
  additive_right := tensorGr_additive
  sphere := quotQ.obj sphereQ
  unitRight := sphereGr
  unitLeft := sphereGr
  one := quotQ.map (ρQ sphereQ).inv
  forgetRight := forgetGr
  forgetLeft := forgetGr
  rightUnitor := rightUnitorGr
  leftUnitor := leftUnitorGr
  underlyingIso := Iso.refl _
  rightUnitor_underlying := (Category.comp_id _).trans rightUnitorGr_sphereGr
  unit := 𝟙 _
  unit_free := unitGr_free
  unit_free_left N n := by
    erw [Iso.refl_hom, Category.comp_id]
    exact unitGr_free N n
  one_rightUnitor := (quotQ.map_comp _ _).symm.trans
    ((congrArg quotQ.map (ρQ sphereQ).inv_hom_id).trans (quotQ.map_id _))
  balance _ := AddEquiv.refl _
  balance_tensor k a := by
    have := balance_of_unitors rightUnitorGr leftUnitorGr sphereGr (Iso.refl _)
      (rightUnitorGr_sphereGr.trans (Category.id_comp _).symm) k a
    refine whisker_eq _ ?_
    simpa using this

end QT.Witnesses.AlgebraicTopology.Spectrum.ModuleSpectrum.Tor
