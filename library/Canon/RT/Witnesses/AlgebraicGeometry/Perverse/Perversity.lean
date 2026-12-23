import Canon.AlgebraicGeometry.Perverse.Perversity
import Canon.AlgebraicGeometry.Perverse.Perversity.Sanity
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.CategoryTheory.Localization.Adjunction

universe u

open CategoryTheory Limits Set TopologicalSpace Opposite Topology

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Perversity

/-- The discrete two-point space. -/
abbrev twoPoint : TopCat.{0} := TopCat.of Bool

/-- The stratum `{b}` of the discrete two-point space. -/
abbrev stratum (b : Bool) : Set twoPoint := {b}

/-- The inclusion of the stratum `b`. -/
abbrev incl (b : Bool) : TopCat.of (stratum b) ⟶ twoPoint :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

lemma isOpenEmbedding_incl (b : Bool) : IsOpenEmbedding (incl b) :=
  (isOpen_discrete _).isOpenEmbedding_subtypeVal

/-- The image of the stratum `b` as an open of `X`. -/
abbrev pt (b : Bool) : Opens twoPoint := (isOpenEmbedding_incl b).functor.obj ⊤

lemma mem_pt {b x : Bool} : x ∈ pt b ↔ x = b := by
  change x ∈ (incl b) '' _ ↔ _
  constructor
  · rintro ⟨⟨y, hy⟩, -, rfl⟩
    exact hy
  · rintro rfl
    exact ⟨⟨x, rfl⟩, trivial, rfl⟩

lemma isBasis_pt : Opens.IsBasis (Set.range pt) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  refine ⟨pt x, ⟨x, rfl⟩, mem_pt.mpr rfl, fun y hy => ?_⟩
  rw [mem_pt] at hy
  rw [hy]
  exact hx

lemma pt_le_pt {a b : Bool} (h : pt a ≤ pt b) : a = b :=
  mem_pt.mp (h (mem_pt.mpr rfl))

/-- Sheaves of `ℤ`-modules. -/
abbrev A := ModuleCat.{0} ℤ

/-- `i_S^*`: restriction of sheaves to the stratum `b` (composition with the image functor). -/
def res (b : Bool) : twoPoint.Sheaf A ⥤ (TopCat.of (stratum b)).Sheaf A :=
  (isOpenEmbedding_incl b).sheafPullback A

/-- `i_{S*}`: pushforward of sheaves along the stratum `b`. -/
def ext (b : Bool) : (TopCat.of (stratum b)).Sheaf A ⥤ twoPoint.Sheaf A :=
  TopCat.Sheaf.pushforward A (incl b)

/-- `i^* ⊣ i_*` (Mathlib's adjunction for the image functor of an open embedding). -/
def resExtAdj (b : Bool) : res b ⊣ ext b :=
  haveI := (isOpenEmbedding_incl b).functor_isContinuous
  haveI : (Opens.map (incl b)).IsContinuous (Opens.grothendieckTopology twoPoint)
      (Opens.grothendieckTopology (TopCat.of (stratum b))) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
      (coverPreserving_opens_map _)
  Adjunction.sheafPushforwardContinuous (E := A) (isOpenEmbedding_incl b).isOpenMap.adjunction _ _

instance (b : Bool) : (Opens.map (incl b)).IsContinuous (Opens.grothendieckTopology twoPoint)
    (Opens.grothendieckTopology (TopCat.of (stratum b))) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
    (coverPreserving_opens_map _)

instance (b : Bool) : (isOpenEmbedding_incl b).functor.IsContinuous
    (Opens.grothendieckTopology (TopCat.of (stratum b)))
    (Opens.grothendieckTopology twoPoint) :=
  (isOpenEmbedding_incl b).functor_isContinuous

lemma opens_map_comp_eq {X : TopCat.{0}} (P : (Opens X)ᵒᵖ ⥤ A) {U V W : (Opens X)ᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) (h : U ⟶ W) : P.map f ≫ P.map g = P.map h := by
  rw [← P.map_comp]
  congr 1

lemma opens_map_eq_id {X : TopCat.{0}} (P : (Opens X)ᵒᵖ ⥤ A) {U : (Opens X)ᵒᵖ}
    (f : U ⟶ U) : P.map f = 𝟙 _ := by
  rw [← P.map_id]
  congr 1

/-- The preimage of the image of an open of the stratum is that open. -/
lemma preimage_image (b : Bool) (U : Opens (TopCat.of (stratum b))) :
    (Opens.map (incl b)).obj ((isOpenEmbedding_incl b).functor.obj U) = U :=
  Opens.ext (Set.preimage_image_eq _ Subtype.val_injective)

/-- `i^* i_* G ≅ G` on sections. -/
def extResIsoObj (b : Bool) (G : (TopCat.of (stratum b)).Sheaf A) :
    ((ext b ⋙ res b).obj G).obj ≅ G.obj :=
  NatIso.ofComponents (fun U => G.obj.mapIso (eqToIso (congrArg op (preimage_image b U.unop))))
    (fun {U _} f => (opens_map_comp_eq G.obj _ _
      (eqToHom (congrArg op (preimage_image b U.unop)) ≫ f)).trans
        (opens_map_comp_eq G.obj _ _ _).symm)

/-- `i^* i_* ≅ 𝟭`. -/
def extResIso (b : Bool) : ext b ⋙ res b ≅ 𝟭 _ :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (extResIsoObj b G))
    (fun {G G'} φ => by
      apply Sheaf.hom_ext
      refine NatTrans.ext (funext fun U => ?_)
      exact (φ.hom.naturality _).symm)

lemma pt_le_image (b : Bool) :
    pt b ≤ (isOpenEmbedding_incl b).functor.obj ((Opens.map (incl b)).obj (pt b)) := by
  intro y hy
  rw [mem_pt] at hy
  subst hy
  exact ⟨⟨y, rfl⟩, mem_pt.mpr rfl, rfl⟩

lemma image_eq_bot {b x : Bool} (h : x ≠ b) :
    (Opens.map (incl b)).obj (pt x) = ⊥ := by
  ext ⟨y, hy⟩
  change y ∈ pt x ↔ False
  rw [mem_pt]
  exact iff_false_intro fun h' => h (h' ▸ hy)

open Classical in
/-- The counit `i_* i^* F ⟶ F` on the basis opens `{x}`: the identity for `x` in the stratum,
zero otherwise (extension by zero). -/
def counitBasis (b : Bool) (F : twoPoint.Sheaf A) :
    (inducedFunctor pt).op ⋙ ((res b ⋙ ext b).obj F).obj ⟶ (inducedFunctor pt).op ⋙ F.obj where
  app x := if h : x.unop = b then F.obj.map (homOfLE (h ▸ pt_le_image b)).op else 0
  naturality x y f := by
    have hxy : x = y := by
      have := pt_le_pt (leOfHom ((inducedFunctor pt).map f.unop))
      exact Opposite.unop_injective this.symm
    subst hxy
    obtain rfl : f = 𝟙 _ :=
      Quiver.Hom.unop_inj (InducedCategory.hom_ext (Subsingleton.elim _ _))
    simp

lemma counitBasis_self (b : Bool) (F : twoPoint.Sheaf A) :
    (counitBasis b F).app (op b) = F.obj.map (homOfLE (pt_le_image b)).op :=
  dif_pos rfl

lemma counitBasis_ne {b x : Bool} (h : x ≠ b) (F : twoPoint.Sheaf A) :
    (counitBasis b F).app (op x) = 0 :=
  dif_neg h

/-- The counit `i_* i^* F ⟶ F`, glued from `counitBasis` on the basis of singletons. -/
def counitApp (b : Bool) (F : twoPoint.Sheaf A) : (res b ⋙ ext b).obj F ⟶ F :=
  ObjectProperty.homMk (TopCat.Sheaf.restrictHomEquivHom _ F isBasis_pt (counitBasis b F))

lemma counitApp_app (b x : Bool) (F : twoPoint.Sheaf A) :
    (counitApp b F).hom.app (op (pt x)) = (counitBasis b F).app (op x) :=
  TopCat.Sheaf.extend_hom_app _ F isBasis_pt _ x

/-- The counit `i_* i^* ⟶ 𝟭`. -/
def counit (b : Bool) : res b ⋙ ext b ⟶ 𝟭 _ where
  app := counitApp b
  naturality F F' φ := by
    apply Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext _ F' isBasis_pt
    intro x
    change ((ext b).map ((res b).map φ)).hom.app _ ≫ (counitApp b F').hom.app _ =
      (counitApp b F).hom.app _ ≫ φ.hom.app _
    rw [counitApp_app, counitApp_app]
    by_cases h : x = b
    · subst h
      rw [counitBasis_self, counitBasis_self]
      exact (φ.hom.naturality _).symm
    · rw [counitBasis_ne h, counitBasis_ne h, comp_zero, zero_comp]

/-- The whole stratum `{b}` is a basis of its (one-point) topology. -/
lemma isBasis_top (b : Bool) :
    Opens.IsBasis (Set.range fun _ : Unit => (⊤ : Opens (TopCat.of (stratum b)))) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  refine ⟨⊤, ⟨(), rfl⟩, trivial, fun y _ => ?_⟩
  obtain rfl : y = x := Subtype.ext (y.2.trans x.2.symm)
  exact hx

/-- `i_* ⊣ i^*` for the clopen stratum `b`: extension by zero is left adjoint to restriction. -/
def extResAdj (b : Bool) : ext b ⊣ res b :=
  Adjunction.mkOfUnitCounit
    { unit := (extResIso b).inv
      counit := counit b
      left_triangle := by
        refine NatTrans.ext (funext fun G => ?_)
        apply Sheaf.hom_ext
        apply TopCat.Sheaf.hom_ext _ _ isBasis_pt
        intro x
        change ((ext b).map ((extResIso b).inv.app G)).hom.app _ ≫
          (counitApp b ((ext b).obj G)).hom.app _ = 𝟙 _
        rw [counitApp_app]
        by_cases h : x = b
        · subst h
          rw [counitBasis_self]
          exact opens_map_comp_eq G.obj _ _ (𝟙 _) |>.trans (G.obj.map_id _)
        · rw [counitBasis_ne h]
          exact (TopCat.Sheaf.isTerminalOfEqEmpty G (image_eq_bot h)).isZero.eq_of_tgt _ _
      right_triangle := by
        refine NatTrans.ext (funext fun F => ?_)
        apply Sheaf.hom_ext
        apply TopCat.Sheaf.hom_ext _ _ (isBasis_top b)
        intro _
        change (extResIsoObj b ((res b).obj F)).inv.app _ ≫
          (counitApp b F).hom.app (op (pt b)) = 𝟙 _
        rw [counitApp_app, counitBasis_self]
        exact opens_map_comp_eq F.obj _ _ (𝟙 _) |>.trans (F.obj.map_id _) }

instance (b : Bool) : (res b).IsLeftAdjoint := (resExtAdj b).isLeftAdjoint
instance (b : Bool) : (res b).IsRightAdjoint := (extResAdj b).isRightAdjoint
instance (b : Bool) : (ext b).IsLeftAdjoint := (extResAdj b).isLeftAdjoint
instance (b : Bool) : (ext b).IsRightAdjoint := (resExtAdj b).isRightAdjoint
instance (b : Bool) : (res b).Additive := Functor.additive_of_preserves_binary_products _
instance (b : Bool) : (ext b).Additive := Functor.additive_of_preserves_binary_products _

section Derived

variable {C₁ C₂ : Type*} [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]

/-- An adjunction of additive functors induces one on cochain complexes. -/
def adjMapHC {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} [G.Additive] [F.Additive] (adj : G ⊣ F) :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⊣ F.mapHomologicalComplex (ComplexShape.up ℤ) :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app K :=
            { f i := adj.unit.app (K.X i)
              comm' i j _ := (adj.unit.naturality (K.d i j)).symm }
          naturality K L φ := by
            ext i
            exact adj.unit.naturality (φ.f i) }
      counit :=
        { app K :=
            { f i := adj.counit.app (K.X i)
              comm' i j _ := (adj.counit.naturality (K.d i j)).symm }
          naturality K L φ := by
            ext i
            exact adj.counit.naturality (φ.f i) }
      left_triangle := by
        ext K i
        simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp,
          HomologicalComplex.comp_f]
        exact adj.left_triangle_components (K.X i)
      right_triangle := by
        ext K i
        simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, Functor.whiskerLeft_app, Category.id_comp,
          HomologicalComplex.comp_f]
        exact adj.right_triangle_components (K.X i) }

variable [HasDerivedCategory C₁] [HasDerivedCategory C₂]

/-- An adjunction of exact functors induces one on derived categories. -/
def derivedAdj {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} [G.Additive] [F.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (adj : G ⊣ F) : G.mapDerivedCategory ⊣ F.mapDerivedCategory :=
  letI : CatCommSq (G.mapHomologicalComplex _) DerivedCategory.Q DerivedCategory.Q
      G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (F.mapHomologicalComplex _) DerivedCategory.Q DerivedCategory.Q
      F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  (adjMapHC adj).localization DerivedCategory.Q (HomologicalComplex.quasiIso C₁ _)
    DerivedCategory.Q (HomologicalComplex.quasiIso C₂ _) _ _

end Derived

section Homology

variable {C₁ C₂ : Type*} [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]

/-- An exact functor `F` maps `Hⁿ(f)` to an isomorphism when `F(f)` is a quasi-isomorphism at
`n`. -/
lemma isIso_map_homologyMap (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {K L : CochainComplex C₁ ℤ} (f : K ⟶ L) (n : ℤ)
    (h : QuasiIsoAt ((F.mapHomologicalComplex _).map f) n) :
    IsIso (F.map (HomologicalComplex.homologyMap f n)) := by
  rw [quasiIsoAt_iff_isIso_homologyMap] at h
  have e := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor C₁ (ComplexShape.up ℤ) n).map f) F
  have e' := (Iso.eq_inv_comp _).mpr e.symm
  change F.map (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor C₁ _ n).map f)) = _ at e'
  change IsIso (F.map (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor C₁ _ n).map f)))
  rw [e']
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ h
    inferInstance)

/-- A complex whose terms are zero is zero. -/
lemma isZero_of_isZero_X {K : CochainComplex C₁ ℤ} (h : ∀ i, IsZero (K.X i)) : IsZero K :=
  (IsZero.iff_id_eq_zero _).mpr (by ext i; exact (h i).eq_of_src _ _)

end Homology

/-- `i_T^* i_{S*} F = 0` for distinct strata: its sections are sections of `F` over `∅`. -/
lemma isZero_res_ext {x b : Bool} (h : x ≠ b) (F : (TopCat.of (stratum b)).Sheaf A) :
    IsZero ((res x).obj ((ext b).obj F)) := by
  refine (IsZero.iff_id_eq_zero _).mpr (Sheaf.hom_ext (NatTrans.ext (funext fun U =>
    (TopCat.Sheaf.isTerminalOfEqEmpty F ?_).isZero.eq_of_src _ _)))
  ext ⟨y, hy⟩
  change y ∈ (incl x) '' _ ↔ False
  refine iff_false_intro ?_
  rintro ⟨⟨z, hz⟩, -, rfl⟩
  exact h (hz.symm.trans hy)

/-- `i^* (i_* i^* F ⟶ F)` is an isomorphism. -/
instance (b : Bool) (F : twoPoint.Sheaf A) : IsIso ((res b).map ((counit b).app F)) := by
  have e : (extResIso b).inv.app ((res b).obj F) ≫ (res b).map ((counit b).app F) = 𝟙 _ :=
    (extResAdj b).right_triangle_components F
  rw [IsIso.eq_inv_of_hom_inv_id e]
  infer_instance

/-- The counit `i_* i^* L ⟶ L` on complexes is a quasi-isomorphism when `i_T^* L` is acyclic for
the other stratum `T`. -/
lemma quasiIso_counit (b : Bool) (L : CochainComplex (twoPoint.Sheaf A) ℤ)
    (hL : ∀ x, x ≠ b → ∀ n,
      IsZero ((((res x).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homology n)) :
    QuasiIso ((adjMapHC (extResAdj b)).counit.app L) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply TopCat.Sheaf.isIso_iff_isIso_basis isBasis_pt
  intro x
  have hx : QuasiIsoAt (((res x).mapHomologicalComplex _).map
      ((adjMapHC (extResAdj b)).counit.app L)) n := by
    by_cases h : x = b
    · subst h
      have : IsIso (((res x).mapHomologicalComplex _).map
          ((adjMapHC (extResAdj x)).counit.app L)) := by
        have : ∀ i, IsIso ((((res x).mapHomologicalComplex _).map
            ((adjMapHC (extResAdj x)).counit.app L)).f i) := fun i =>
          inferInstanceAs (IsIso ((res x).map ((counit x).app (L.X i))))
        exact HomologicalComplex.Hom.isIso_of_components _
      infer_instance
    · rw [quasiIsoAt_iff_isIso_homologyMap]
      have h1 : IsZero ((((res x).mapHomologicalComplex _).obj (((ext b).mapHomologicalComplex
          _).obj (((res b).mapHomologicalComplex (ComplexShape.up ℤ)).obj L))).homology n) :=
        (HomologicalComplex.homologyFunctor _ _ n).map_isZero
          (isZero_of_isZero_X fun _ => isZero_res_ext h _)
      exact ⟨⟨0, h1.eq_of_src _ _, (hL x h n).eq_of_src _ _⟩⟩
  have := isIso_map_homologyMap (res x) _ n hx
  exact (((sheafToPresheaf _ A).mapIso (@asIso _ _ _ _ _ this)).app (op ⊤)).isIso_hom

section StrataFunctors

attribute [local instance] HasDerivedCategory.standard

/-- `i_T^* i_{S!} G = 0` for distinct strata, in the derived category. -/
lemma isZero_derived {x b : Bool} (h : x ≠ b)
    (G : DerivedCategory ((TopCat.of (stratum b)).Sheaf A)) :
    IsZero ((res x).mapDerivedCategory.obj ((ext b).mapDerivedCategory.obj G)) := by
  let L := DerivedCategory.Q.objPreimage G
  have e : (res x).mapDerivedCategory.obj ((ext b).mapDerivedCategory.obj G) ≅
      DerivedCategory.Q.obj (((res x).mapHomologicalComplex _).obj
        (((ext b).mapHomologicalComplex _).obj L)) :=
    (res x).mapDerivedCategory.mapIso ((ext b).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso G).symm ≪≫ (ext b).mapDerivedCategoryFactors.app L) ≪≫
      (res x).mapDerivedCategoryFactors.app _
  exact IsZero.of_iso (DerivedCategory.Q.map_isZero
    (isZero_of_isZero_X fun _ => isZero_res_ext h _)) e

/-- A complex `K` with `i_T^* K = 0` for the other stratum is `i_{S!} i_S^* K`. -/
lemma exists_iso (b : Bool) (K : DerivedCategory (twoPoint.Sheaf A))
    (hK : ∀ j, j ≠ b → IsZero ((res j).mapDerivedCategory.obj K)) :
    ∃ G, Nonempty ((ext b).mapDerivedCategory.obj G ≅ K) := by
  let L := DerivedCategory.Q.objPreimage K
  let eK : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have hL : ∀ x, x ≠ b → ∀ n,
      IsZero ((((res x).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homology n) := by
    intro x hx n
    have h1 : IsZero (DerivedCategory.Q.obj (((res x).mapHomologicalComplex _).obj L)) :=
      IsZero.of_iso (hK x hx)
        (((res x).mapDerivedCategoryFactors.app L).symm ≪≫ (res x).mapDerivedCategory.mapIso eK)
    exact IsZero.of_iso ((DerivedCategory.homologyFunctor _ n).map_isZero h1)
      ((DerivedCategory.homologyFunctorFactors _ n).app _).symm
  have hq := quasiIso_counit b L hL
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso] at hq
  exact ⟨(res b).mapDerivedCategory.obj K, ⟨(ext b).mapDerivedCategory.mapIso
    ((res b).mapDerivedCategory.mapIso eK.symm ≪≫ (res b).mapDerivedCategoryFactors.app L) ≪≫
    (ext b).mapDerivedCategoryFactors.app _ ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map ((adjMapHC (extResAdj b)).counit.app L)) hq ≪≫ eK⟩⟩

/-- The stratification of the discrete two-point space by its two points. -/
def twoPointStratification : twoPoint.Stratification where
  ι := Bool
  stratum := stratum
  isLocallyClosed _ := (isOpen_discrete _).isLocallyClosed
  pairwise_disjoint _ _ h := Set.disjoint_singleton.mpr h
  iUnion_eq := by ext x; simp
  locallyFinite := locallyFinite_of_finite _

/-- `i_S^* = i_S^!`: the derived restriction to the stratum `b`. -/
def derivedRes (b : Bool) :
    DerivedCategory (twoPoint.Sheaf A) ⥤ DerivedCategory ((TopCat.of (stratum b)).Sheaf A) :=
  (res b).mapDerivedCategory

/-- `i_{S!}`: the derived extension by zero from the stratum `b`. -/
def derivedExt (b : Bool) :
    DerivedCategory ((TopCat.of (stratum b)).Sheaf A) ⥤ DerivedCategory (twoPoint.Sheaf A) :=
  (ext b).mapDerivedCategory

/-- `Hⁿ(i_S^*K) ≅ (HⁿK)|_S`. -/
def derivedResHomologyIso (b : Bool) (n : ℤ) (K : DerivedCategory (twoPoint.Sheaf A)) :
    (DerivedCategory.homologyFunctor _ n).obj ((derivedRes b).obj K) ≅
      ((DerivedCategory.homologyFunctor _ n).obj K).restrictSubset (stratum b) :=
  TopCat.Stratification.mapDerivedHomologyIso (res b) n K ≪≫
    ((isOpenEmbedding_incl b).sheafPullbackIso A).symm.app _

/-- `i_{S!} ⊣ i_S^!`. -/
def derivedExtResAdj (b : Bool) : derivedExt b ⊣ derivedRes b :=
  derivedAdj (extResAdj b)

/-- `i_S^* i_{S!} ≅ 𝟭`. -/
def derivedExtResIso (b : Bool) : derivedExt b ⋙ derivedRes b ≅ 𝟭 _ :=
  TopCat.Stratification.mapDerivedCategoryCompIso (ext b) (res b) (extResIso b)

/-- The strata functors of the discrete two-point space `{true, false}` stratified by its two
points, with `ℤ`-coefficients (BBD 2.1.2 with two strata): `i_S^* = i_S^!` the derived
restriction to the point `S`, `i_{S!}` the derived extension by zero.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 2.1.2.
Catalogue: rt-def-perverse-t-structure-support-conditions. -/
def twoPt : twoPointStratification.StrataFunctors ℤ where
  iUpperStar := derivedRes
  homologyIso := derivedResHomologyIso
  iLowerShriek := derivedExt
  iUpperShriek := derivedRes
  adjShriek := derivedExtResAdj
  iLowerShriekCompIso := derivedExtResIso
  isZero_iUpperStar_iLowerShriek h G := isZero_derived (Ne.symm h) G
  exists_iLowerShriek_iso := exists_iso

end StrataFunctors

end RT.Witnesses.AlgebraicGeometry.Perverse.Perversity
