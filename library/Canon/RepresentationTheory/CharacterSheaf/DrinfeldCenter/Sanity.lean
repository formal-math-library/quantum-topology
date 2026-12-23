import Canon.RepresentationTheory.CharacterSheaf.DrinfeldCenter
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic

universe w w'

open CategoryTheory MonoidalCategory Limits LaurentPolynomial ZeroObject

namespace DrinfeldCenterSanity

section Central

variable {A : Type*} [Category A] {C : Type*} [Category C] [MonoidalCategory C]

/-- Into a braided category every functor is central, through the braiding. -/
def braidedCentralStructure [BraidedCategory C] (F : A ⥤ C) : F.CentralStructure where
  halfBraiding X := (Center.ofBraidedObj (F.obj X)).2
  comm f U := BraidedCategory.braiding_naturality_left (F.map f) U

/-- For a braided `C`, the lift of `𝟭 C` by the braiding is Mathlib's `Center.ofBraided`.
Catalogue: rt-con-global-sections-functor-g-equivariant-d-modules-drinfeld-cen. -/
theorem toCenter_braided_id [BraidedCategory C] :
    (braidedCentralStructure (𝟭 C)).toCenter = Center.ofBraided C :=
  rfl

/-- The lift to the centre forgets back to the functor.
Catalogue: rt-con-global-sections-functor-g-equivariant-d-modules-drinfeld-cen. -/
theorem toCenter_comp_forget {F : A ⥤ C} (h : F.CentralStructure) :
    h.toCenter ⋙ Center.forget C = F :=
  rfl

/-- The identity of the discrete monoidal category of `Perm (Fin 3)` is not central.
Catalogue: rt-con-global-sections-functor-g-equivariant-d-modules-drinfeld-cen. -/
theorem isEmpty_centralStructure_id_perm :
    IsEmpty (Functor.CentralStructure (𝟭 (Discrete (Equiv.Perm (Fin 3))))) := by
  refine ⟨fun s => ?_⟩
  have h := Discrete.eq_of_hom ((s.halfBraiding ⟨Equiv.swap 0 1⟩).β ⟨Equiv.swap 1 2⟩).hom
  have h' : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 := h
  revert h'
  decide

/-- `ĥc` is the restriction of the central functor to the heart in degree `0`.
Catalogue: rt-con-exact-functor-c-cs-z. -/
theorem heartToCenter_eq {S : Type*} [Category S] [Abelian S] [HasDerivedCategory.{w} S]
    {F : DerivedCategory S ⥤ C} (h : F.CentralStructure) :
    h.heartToCenter = DerivedCategory.singleFunctor S 0 ⋙ h.toCenter :=
  rfl

/-- With `F = H⁰` into a braided abelian category, `ĥc` forgets to the identity: `H⁰` of an object
placed in degree `0` is the object.
Catalogue: rt-con-exact-functor-c-cs-z. -/
theorem heartToCenter_homology_zero {S : Type*} [Category S] [Abelian S] [MonoidalCategory S]
    [BraidedCategory S] [HasDerivedCategory.{w} S] :
    Nonempty ((braidedCentralStructure (DerivedCategory.homologyFunctor S 0)).heartToCenter ⋙
      Center.forget S ≅ 𝟭 S) :=
  ⟨DerivedCategory.singleFunctorCompHomologyFunctorIso S 0⟩

/-- Along `ι = 𝟭`, the central structure of `F` restricted to the heart is a corestriction, and
its `ĥc` is `heartToCenter`.
Catalogue: rt-con-exact-functor-c-cs-z. -/
theorem heartCorestriction_id {S : Type*} [Category S] [Abelian S] [HasDerivedCategory.{w} S]
    {F : DerivedCategory S ⥤ C} (h : F.CentralStructure) :
    ∃ d : h.HeartCorestriction (𝟭 C) (DerivedCategory.singleFunctor S 0 ⋙ F)
      (Functor.rightUnitor _), d.toCenter = h.heartToCenter :=
  ⟨{ central := h.precomp _, compat := fun X U => by simp [Functor.CentralStructure.precomp] },
    rfl⟩

/-- A corestriction along `ι = 𝟭` has the half-braidings of `F` on the heart.
Catalogue: rt-con-exact-functor-c-cs-z. -/
theorem heartCorestriction_id_unique {S : Type*} [Category S] [Abelian S]
    [HasDerivedCategory.{w} S] {F : DerivedCategory S ⥤ C} (h : F.CentralStructure)
    (d : h.HeartCorestriction (𝟭 C) (DerivedCategory.singleFunctor S 0 ⋙ F)
      (Functor.rightUnitor _)) (X : S) (U : C) :
    (d.central.halfBraiding X).β U =
      (h.halfBraiding ((DerivedCategory.singleFunctor S 0).obj X)).β U :=
  Iso.ext (by simpa using (d.compat X U).symm)

variable {A' : Type*} [Category A'] {F : A ⥤ C} (h : F.CentralStructure)

/-- A central structure descends to itself along identities.
Catalogue: rt-con-central-structure-restricted-global-sections-functor-cell-su. -/
theorem descent_id :
    Nonempty (h.Descent (𝟭 A) ⊤ (fun _ _ _ _ => trivial) (⊤ : ObjectProperty C).ι
      (fun _ _ _ _ => Iso.refl _) (fun _ => trivial) F
      (F.leftUnitor ≪≫ (ObjectProperty.liftCompιIso _ F _).symm)) :=
  ⟨{ central := h, compat := fun X U _ => by simp [ObjectProperty.liftCompιIso] }⟩

/-- A descended central structure along identities is the original one.
Catalogue: rt-con-central-structure-restricted-global-sections-functor-cell-su. -/
theorem descent_id_unique
    (d : h.Descent (𝟭 A) ⊤ (fun _ _ _ _ => trivial) (⊤ : ObjectProperty C).ι
      (fun _ _ _ _ => Iso.refl _) (fun _ => trivial) F
      (F.leftUnitor ≪≫ (ObjectProperty.liftCompιIso _ F _).symm))
    (X : A) (U : C) : (d.central.halfBraiding X).β U = (h.halfBraiding X).β U :=
  Iso.ext (by simpa [ObjectProperty.liftCompιIso] using d.compat X U trivial)

/-- The right unitor as a comparison `(M ⊗ 𝟙) ⊗ N ≅ M ⊗ N` (`I = 𝟙`, `q = 𝟭`). -/
abbrev unitComparison (M N : C) :
    (𝟭 C).obj (M ⊗ 𝟙_ C) ⊗ (𝟭 C).obj N ≅ (𝟭 C).obj (M ⊗ N) :=
  whiskerRightIso (ρ_ M) N

/-- The right unitor as a comparison `N ⊗ (M ⊗ 𝟙) ≅ N ⊗ M` (`I = 𝟙`, `q = 𝟭`). -/
abbrev unitComparison' (M N : C) :
    (𝟭 C).obj N ⊗ (𝟭 C).obj (M ⊗ 𝟙_ C) ≅ (𝟭 C).obj (N ⊗ M) :=
  whiskerLeftIso N (ρ_ M)

/-- With `I = 𝟙`, `B(F) = q(Γ F ⊗ 𝟙) ≅ q(Γ F)` (when `Γ F ∈ P`).
Catalogue: rt-con-functor-b-c-semisimplified-character-sheaves-center-harish-c. -/
theorem cellCenter_toCenter_unit {C' : Type*} [Category C'] [MonoidalCategory C']
    {Γ : A ⥤ C} {hΓ : Γ.CentralStructure} {P : ObjectProperty C}
    {hΓI : ∀ X, P (Γ.obj X ⊗ 𝟙_ C)} {q : P.FullSubcategory ⥤ C'}
    {μ : ∀ (M N : C) (hMI : P (M ⊗ 𝟙_ C)) (hN : P N) (hMN : P (M ⊗ N)),
      q.obj ⟨M ⊗ 𝟙_ C, hMI⟩ ⊗ q.obj ⟨N, hN⟩ ≅ q.obj ⟨M ⊗ N, hMN⟩}
    {μ' : ∀ (M N : C) (hMI : P (M ⊗ 𝟙_ C)) (hN : P N) (hNM : P (N ⊗ M)),
      q.obj ⟨N, hN⟩ ⊗ q.obj ⟨M ⊗ 𝟙_ C, hMI⟩ ≅ q.obj ⟨N ⊗ M, hNM⟩}
    (b : hΓ.CellCenter (𝟙_ C) P hΓI q μ μ') (X : A) (hX : P (Γ.obj X)) :
    Nonempty ((b.toCenter.obj X).1 ≅ q.obj ⟨Γ.obj X, hX⟩) :=
  ⟨q.mapIso (ObjectProperty.isoMk _ (ρ_ _))⟩

/-- `B(F)` has underlying object `Γ F ⊗ I` when `q = 𝟭`.
Catalogue: rt-con-functor-b-c-semisimplified-character-sheaves-center-harish-c. -/
theorem cellCenter_toCenter_forget {Γ : A ⥤ C} {hΓ : Γ.CentralStructure} {I : C}
    {μ : ∀ (M N : C) (hMI : (⊤ : ObjectProperty C) (M ⊗ I)) (hN : (⊤ : ObjectProperty C) N)
      (hMN : (⊤ : ObjectProperty C) (M ⊗ N)), (⊤ : ObjectProperty C).ι.obj ⟨M ⊗ I, hMI⟩ ⊗
        (⊤ : ObjectProperty C).ι.obj ⟨N, hN⟩ ≅ (⊤ : ObjectProperty C).ι.obj ⟨M ⊗ N, hMN⟩}
    {μ' : ∀ (M N : C) (hMI : (⊤ : ObjectProperty C) (M ⊗ I)) (hN : (⊤ : ObjectProperty C) N)
      (hNM : (⊤ : ObjectProperty C) (N ⊗ M)), (⊤ : ObjectProperty C).ι.obj ⟨N, hN⟩ ⊗
        (⊤ : ObjectProperty C).ι.obj ⟨M ⊗ I, hMI⟩ ≅ (⊤ : ObjectProperty C).ι.obj ⟨N ⊗ M, hNM⟩}
    (b : hΓ.CellCenter I ⊤ (fun _ => trivial) (⊤ : ObjectProperty C).ι μ μ') (X : A) :
    (b.toCenter.obj X).1 = Γ.obj X ⊗ I :=
  rfl

/-- Along `q = 𝟭` and `I = 𝟙`, the induced half-braiding of `B(F) = Γ F ⊗ 𝟙` is that of `Γ F`
conjugated by the right unitor.
Catalogue: rt-con-functor-b-c-semisimplified-character-sheaves-center-harish-c. -/
theorem cellCenter_halfBraiding_unit {Γ : A ⥤ C} {hΓ : Γ.CentralStructure}
    (b : hΓ.CellCenter (𝟙_ C) ⊤ (fun _ => trivial) (⊤ : ObjectProperty C).ι
      (fun M N _ _ _ => unitComparison M N) (fun M N _ _ _ => unitComparison' M N))
    (X : A) (U : C) :
    (b.central.halfBraiding X).β U =
      whiskerRightIso (ρ_ (Γ.obj X)) U ≪≫ (hΓ.halfBraiding X).β U ≪≫
        whiskerLeftIso U (ρ_ (Γ.obj X)).symm :=
  Iso.ext (by simpa using b.compat X U trivial trivial trivial)

/-- Into a braided category, the braiding of `Γ F ⊗ 𝟙` is induced by that of `Γ F`: the induced
central structure exists.
Catalogue: rt-con-functor-b-c-semisimplified-character-sheaves-center-harish-c. -/
theorem nonempty_cellCenter_braided [BraidedCategory C] (Γ : A ⥤ C) :
    Nonempty ((braidedCentralStructure Γ).CellCenter (𝟙_ C) ⊤ (fun _ => trivial)
      (⊤ : ObjectProperty C).ι (fun M N _ _ _ => unitComparison M N)
      (fun M N _ _ _ => unitComparison' M N)) :=
  ⟨{ central := braidedCentralStructure _
     compat := fun X U _ _ _ => by
       change (β_ (Γ.obj X ⊗ 𝟙_ C) U).hom = (ρ_ (Γ.obj X)).hom ▷ U ≫ (β_ (Γ.obj X) U).hom ≫
         U ◁ (ρ_ (Γ.obj X)).inv
       rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
         whiskerLeft_id, Category.comp_id] }⟩

end Central

section Lift

variable {C : Type*} [Category C] [MonoidalCategory C] {B : Type*} [Category B]
  {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (hI : I.CommutatorStructure)

/-- The commutator structure of `I` transported along `G`. -/
def commMap (G : Center C ⥤ B) : (I ⋙ G).CommutatorStructure where
  comm M N := G.mapIso (hI.comm M N)
  naturality f g := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← G.map_comp, hI.naturality]
  comm_tensor M N K := by
    simp only [Functor.comp_map, Functor.mapIso_hom, hI.comm_tensor, G.map_comp]

/-- A commutator structure on `F` transported along `K : B ⥤ B'`. -/
def commPost {B' : Type*} [Category B'] {F : C ⥤ B} (hF : F.CommutatorStructure) (K : B ⥤ B') :
    (F ⋙ K).CommutatorStructure where
  comm M N := K.mapIso (hF.comm M N)
  naturality f g := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← K.map_comp, hF.naturality]
  comm_tensor M N K' := by
    simp only [Functor.comp_map, Functor.mapIso_hom, hF.comm_tensor, K.map_comp]

/-- Every `G : Z(C) ⥤ B` is a lift through the centre of `I ⋙ G`.
Catalogue: rt-con-functor-drinfeld-center-cell-subquotient-character-sheaves. -/
theorem centerLift_of_comp (G : Center C ⥤ B) :
    Nonempty (Functor.CommutatorStructure.CenterLift (commMap hI G) adj hI) :=
  ⟨{ functor := G, iso := Iso.refl _, comm_iso := fun M N => by simp [commMap] }⟩

/-- A lift through the centre determines the commutator structure of `F`.
Catalogue: rt-con-functor-drinfeld-center-cell-subquotient-character-sheaves. -/
theorem centerLift_comm {F : C ⥤ B} {hF : F.CommutatorStructure}
    (L : Functor.CommutatorStructure.CenterLift hF adj hI) (M N : C) :
    (hF.comm M N).hom =
      (L.iso.app (M ⊗ N)).inv ≫ L.functor.map (hI.comm M N).hom ≫ (L.iso.app (N ⊗ M)).hom := by
  rw [L.comm_iso]
  simp

/-- A lift through the centre of `F`, followed by any `K : B ⥤ B'`, is a lift through the centre
of `F ⋙ K` with the commutator structure transported along `K`.
Catalogue: rt-con-functor-drinfeld-center-cell-subquotient-character-sheaves. -/
theorem centerLift_comp {B' : Type*} [Category B'] {F : C ⥤ B} {hF : F.CommutatorStructure}
    (L : Functor.CommutatorStructure.CenterLift hF adj hI) (K : B ⥤ B') :
    ∃ L' : Functor.CommutatorStructure.CenterLift (commPost hF K) adj hI,
      L'.functor = L.functor ⋙ K :=
  ⟨{ functor := L.functor ⋙ K
     iso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight L.iso K
     comm_iso := fun M N => by
       change K.map (L.functor.map (hI.comm M N).hom) ≫ (𝟙 _ ≫ K.map (L.iso.hom.app (N ⊗ M))) =
         (𝟙 _ ≫ K.map (L.iso.hom.app (M ⊗ N))) ≫ K.map (hF.comm M N).hom
       simp only [Category.id_comp, ← K.map_comp, ← Iso.app_hom, L.comm_iso] }, rfl⟩

end Lift

section Derived

variable {S : Type*} [Category S] [Abelian S] [HasDerivedCategory.{w} S]
  {T : Type*} [Category T] [Abelian T] [HasDerivedCategory.{w'} T]
  (F : S ⥤ T) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For `F` exact, `F.mapDerivedCategory` is a left derived functor. -/
instance isLeftDerivedFunctor_mapDerivedCategory :
    F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso S (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ _

/-- For `F` exact, the left derived functor exists. -/
instance hasLeftDerivedFunctor_of_exact :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso S (ComplexShape.up ℤ)) :=
  Functor.HasLeftDerivedFunctor.mk' F.mapDerivedCategory F.mapDerivedCategoryFactorsh.hom

/-- For `F` exact, `LInd F` is `F` applied degreewise.
Catalogue: rt-con-left-derived-induction-functor-harish-chandra-bimodules-char. -/
theorem derivedLeft_iso_of_exact : Nonempty (F.derivedLeft ≅ F.mapDerivedCategory) :=
  ⟨Functor.leftDerivedUnique F.mapDerivedCategory ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso S (ComplexShape.up ℤ)))
    (Functor.totalLeftDerivedCounit _ _ _) F.mapDerivedCategoryFactorsh.hom
    (HomotopyCategory.quasiIso S (ComplexShape.up ℤ))⟩

/-- For `F` exact, `LInd F` on the homotopy category is `K(F)`: no higher derived terms.
Catalogue: rt-con-left-derived-induction-functor-harish-chandra-bimodules-char. -/
theorem qh_comp_derivedLeft_of_exact :
    Nonempty (DerivedCategory.Qh ⋙ F.derivedLeft ≅
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :=
  ⟨Functor.isoWhiskerLeft _ (derivedLeft_iso_of_exact F).some ≪≫ F.mapDerivedCategoryFactorsh⟩

/-- For `F` exact, `Ind F = H⁰ LInd F` is `F`.
Catalogue: rt-con-induction-functor-ind-zeroth-cohomology-lind. -/
theorem derivedLeftH0_iso_of_exact : Nonempty (F.derivedLeftH0 ≅ F) :=
  ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (derivedLeft_iso_of_exact F).some _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F.mapDerivedCategorySingleFunctor 0) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F (DerivedCategory.singleFunctorCompHomologyFunctorIso T 0) ≪≫
    F.rightUnitor⟩

/-- `Ind` of the identity is the identity.
Catalogue: rt-con-induction-functor-ind-zeroth-cohomology-lind. -/
theorem derivedLeftH0_id : Nonempty ((𝟭 S).derivedLeftH0 ≅ 𝟭 S) :=
  derivedLeftH0_iso_of_exact (𝟭 S)

end Derived

section Semisimple

variable {S : Type*} [Category S] [Abelian S] {T : Type*} [Category T] [Abelian T]

/-- A zero object is semisimple (helper fact). -/
theorem semisimple_zero : ObjectProperty.semisimple S 0 := by
  have := Subobject.subsingleton_of_isZero (isZero_zero S)
  exact ⟨fun a => ⟨⊥, Subsingleton.elim ⊤ a ▸ isCompl_top_bot⟩⟩

/-- `Ind_c` is defined on the zero object, with value `G 0`.
Catalogue: rt-con-induction-functor-restricted-semisimplified-cell-subquotient. -/
theorem restrictSemisimple_zero (G : S ⥤ T)
    (hG : ∀ X, ObjectProperty.semisimple S X → ObjectProperty.semisimple T (G.obj X)) :
    ((G.restrictSemisimple hG).obj ⟨0, semisimple_zero⟩).obj = G.obj 0 :=
  rfl

/-- `Ind_c` followed by the inclusion is the inclusion followed by `G`.
Catalogue: rt-con-induction-functor-restricted-semisimplified-cell-subquotient. -/
theorem restrictSemisimple_comp_ι (G : S ⥤ T)
    (hG : ∀ X, ObjectProperty.semisimple S X → ObjectProperty.semisimple T (G.obj X)) :
    G.restrictSemisimple hG ⋙ (ObjectProperty.semisimple T).ι =
      (ObjectProperty.semisimple S).ι ⋙ G :=
  rfl

end Semisimple

section Filtration

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  {C : Type*} [Category C] [Abelian C] (IC : W → C) {S : Type*} [Category S] [Abelian S]

/-- Pulled back along the identity, `CS_{≤c}` is `HC_{≤c}`.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem pulledCellFiltrationLE_id (x : W) :
    cs.pulledCellFiltrationLE c IC (𝟭 C) x = cs.cellFiltrationLE c IC x :=
  funext fun _ => propext ⟨fun hX => hX _ inferInstance fun _ hY => hY, fun hX _ _ hP => hP _ hX⟩

/-- Pulled back along the identity, `CS_{<c}` is `HC_{<c}`.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem pulledCellFiltrationLT_id (x : W) :
    cs.pulledCellFiltrationLT c IC (𝟭 C) x = cs.cellFiltrationLT c IC x :=
  funext fun _ => propext ⟨fun hX => hX _ inferInstance fun _ hY => hY, fun hX _ _ hP => hP _ hX⟩

/-- Pulled back along the zero functor, every object lies in `CS_{<c}`.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem pulledCellFiltrationLT_zero (x : W) (X : S) :
    cs.pulledCellFiltrationLT c IC ((Functor.const S).obj 0) x X :=
  fun _ _ hQ => hQ X ((cs.cellFiltrationLT c IC x).prop_of_isZero (isZero_zero C))

/-- Every object of `CS_{≤c}` has an image in the cell subquotient `CS_c`.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem exists_pulledCellSubquotient (Γ : S ⥤ C) (x : W) (X : S)
    (hX : cs.pulledCellFiltrationLE c IC Γ x X) : ∃ Y : cs.PulledCellSubquotient c IC Γ x,
      Nonempty ((cs.pulledCellFiltrationLT c IC Γ x).isoModSerre.Q.obj X ≅ Y.obj) :=
  ⟨⟨_, X, hX, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

/-- `CS_c` is abelian, so `CS_{c,ss}` is formed; its zero object is semisimple.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem semisimple_pulledCellSubquotient_zero (Γ : S ⥤ C) (x : W) :
    ObjectProperty.semisimple (cs.PulledCellSubquotient c IC Γ x) 0 :=
  semisimple_zero

/-- Every object of `CS_{≤c}`, placed in degree `0`, has an image in `DCS_c`.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem exists_pulledDerivedCellSubquotient [HasDerivedCategory.{w} S] (Γ : S ⥤ C) (x : W)
    (X : S) (hX : cs.pulledCellFiltrationLE c IC Γ x X) :
    ∃ Y : cs.PulledDerivedCellSubquotient c IC Γ x,
      Nonempty ((cs.pulledDerivedCellFiltrationLT c IC Γ x).trW.Q.obj
        ((DerivedCategory.singleFunctor S 0).obj X) ≅ Y.obj) :=
  ⟨⟨_, _, fun _ _ _ hQ => hQ _ ⟨X, hX, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

variable [HasDerivedCategory.{w} C]

/-- Pulled back along the identity, `DCS_{≤c}` is `DHC_{≤c}`.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem pulledDerivedCellFiltrationLE_id (x : W) :
    cs.pulledDerivedCellFiltrationLE c IC (𝟭 C) x = cs.derivedCellFiltrationLE c IC x :=
  congrArg (fun P => ObjectProperty.triangulatedClosure
    (P.map (DerivedCategory.singleFunctor C 0))) (pulledCellFiltrationLE_id cs c IC x)

/-- Pulled back along the identity, `DCS_{<c}` is `DHC_{<c}`.
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
theorem pulledDerivedCellFiltrationLT_id (x : W) :
    cs.pulledDerivedCellFiltrationLT c IC (𝟭 C) x = cs.derivedCellFiltrationLT c IC x :=
  congrArg (fun P => ObjectProperty.triangulatedClosure
    (P.map (DerivedCategory.singleFunctor C 0))) (pulledCellFiltrationLT_id cs c IC x)

end Filtration

end DrinfeldCenterSanity
