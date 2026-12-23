import Canon.Lemmas.AdditionalLemmas.ContinuousSheaf
import Canon.Topology.Sheaves.Constructible
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Sheaves.Skyscraper

universe w u

open CategoryTheory Limits TopologicalSpace Opposite
open ZeroObject

namespace TopCat.Sheaf

variable {R : Type u} [Ring R] {X : TopCat.{u}}

/-- A section of the skyscraper sheaf at `y` over `W` whose germ vanishes at a point `z`
of `W` specialising from `y` is zero. -/
lemma skyscraper_eq_zero_of_germ (y : X) [∀ U : Opens X, Decidable (y ∈ U)] (M : ModuleCat.{u} R)
    {W : Opens X} {z : X} (hz : z ∈ W) (h : y ⤳ z) (t : (skyscraperSheaf y M).presheaf.obj (op W))
    (ht : ((skyscraperSheaf y M).presheaf.germ W z hz).hom t = 0) : t = 0 := by
  have p : (skyscraperSheaf y M).presheaf.obj (op W) = M := if_pos (h.mem_open W.2 hz)
  have e : (skyscraperPresheafStalkOfSpecializes y M h).hom.hom
      (((skyscraperSheaf y M).presheaf.germ W z hz).hom t) = ModuleCat.Hom.hom (eqToHom p) t :=
    congrArg (fun g ↦ g.hom t) (germ_skyscraperPresheafStalkOfSpecializes_hom y M h W hz)
  have e0 : ModuleCat.Hom.hom (eqToHom p) t = 0 :=
    e.symm.trans ((congrArg (skyscraperPresheafStalkOfSpecializes y M h).hom.hom ht).trans
      (map_zero _))
  exact (ModuleCat.mono_iff_injective (eqToHom p)).1 inferInstance (e0.trans (map_zero _).symm)

section Derived

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- The cohomology of a bounded-below complex, seen in `D⁺`, is its cohomology. -/
theorem nonempty_homology_Qh_iso (M : CochainComplex.Plus C) (i : ℤ) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor C i).obj
      (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj M)) ≅
        M.obj.homology i) :=
  ⟨(DerivedCategory.homologyFunctorFactorsh C i).app
      ((HomotopyCategory.quotient _ _).obj M.obj) ≪≫
    (HomotopyCategory.homologyFunctorFactors C _ i).app M.obj⟩

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- On a bounded-below complex of injectives `L`, `H^i(RF(L)) ≅ H^i(F(L))`. -/
theorem nonempty_homology_rightDerivedFunctorPlus_injective
    (L : CochainComplex.Plus (InjectiveObject C)) (i : ℤ) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor D i).obj (F.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))) ≅
    ((F.mapHomologicalComplex _).obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj).homology i) :=
  ⟨(DerivedCategory.Plus.homologyFunctor D i).mapIso
    (asIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)))).symm ≪≫
    (nonempty_homology_Qh_iso
      (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)) i).some⟩

/-- `RF(A[0])` has no cohomology in negative degrees. -/
theorem isZero_homology_rightDerivedFunctorPlus_single (A : C) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A))) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso
    ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0
  refine IsZero.of_iso ?_ ((DerivedCategory.Plus.homologyFunctor D i).mapIso
    (F.rightDerivedFunctorPlus.mapIso e.symm) ≪≫
      (nonempty_homology_rightDerivedFunctorPlus_injective F L i).some)
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ (F.map_isZero ?_)
  have : CochainComplex.IsStrictlyGE ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj 0 := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι C).mapHomologicalComplex _).obj L.obj) 0
    rwa [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
  exact CochainComplex.isZero_of_isStrictlyGE _ 0 i hi

/-- For a left exact `F`, `H^0(RF(A[0])) ≅ F(A)`. -/
theorem nonempty_homology_zero_rightDerivedFunctorPlus_single [PreservesFiniteLimits F] (A : C) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor D 0).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)) ≅
        F.obj A) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso
    ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have : CochainComplex.IsStrictlyGE M.obj 0 := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι C).mapHomologicalComplex _).obj L.obj) 0
    rwa [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
  let eA : M.obj.homology 0 ≅ A :=
    (nonempty_homology_Qh_iso M 0).some.symm ≪≫
      (DerivedCategory.Plus.homologyFunctor C 0).mapIso e ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app A
  have hf : (M.obj.sc 0).f = 0 :=
    (M.obj.isZero_of_isStrictlyGE 0 ((ComplexShape.up ℤ).prev 0) (by simp)).eq_of_src _ _
  have := F.preservesLeftHomology_of_zero_f (M.obj.sc 0) hf
  exact ⟨(DerivedCategory.Plus.homologyFunctor D 0).mapIso
      (F.rightDerivedFunctorPlus.mapIso e.symm) ≪≫
    (nonempty_homology_rightDerivedFunctorPlus_injective F L 0).some ≪≫
      (M.obj.sc 0).mapHomologyIso F ≪≫ F.mapIso eA⟩

/-- A functor `G` on `D⁺` with `F ⋙ Qh ≅ Qh ⋙ G` on `K⁺` is the right derived functor
of `F`. -/
theorem nonempty_rightDerivedFunctorPlus_iso
    (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (β : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅ DerivedCategory.Plus.Qh ⋙ G) :
    Nonempty (F.rightDerivedFunctorPlus ≅ G) := by
  let φ := F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso C) G β.hom
  have hI (I : HomotopyCategory.Plus (InjectiveObject C)) :
      IsIso (φ.app (DerivedCategory.Plus.Qh.obj
        ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I))) := by
    have h := F.rightDerivedFunctorPlus.rightDerived_fac_app F.rightDerivedFunctorPlusUnit
      (HomotopyCategory.Plus.quasiIso C) G β.hom
        ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I)
    have : IsIso (F.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I) ≫
        φ.app (DerivedCategory.Plus.Qh.obj
          ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I))) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (F.rightDerivedFunctorPlusUnit.app _) _
  have : ∀ K, IsIso (φ.app K) := fun K ↦ by
    obtain ⟨I, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) K
    rw [← NatTrans.isIso_app_iff_of_iso φ e]
    exact hI I
  have := NatIso.isIso_of_isIso_app φ
  exact ⟨asIso φ⟩

end Derived

/-- `Γ(U, -)` is left exact. -/
theorem sectionsOver_preservesFiniteLimits (U : Opens X) :
    PreservesFiniteLimits (sectionsOver (R := R) U) := by
  have : PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat.{u} R) X) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _))
  have : PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op U)) :=
    inferInstance
  exact comp_preservesFiniteLimits _ _

/-- The stalk at `x` of the cohomology sheaf `H^i(K)` is the stalk cohomology `H^i_x(K)`. -/
theorem stalkCohomology_iso_stalk_homology (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ)
    (x : X) (i : ℤ) : Nonempty ((K.homology i).presheaf.stalk x ≅ stalkCohomology K x i) :=
  ⟨((K.sc i).mapHomologyIso
    (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ Presheaf.stalkFunctor (ModuleCat.{u} R) x)).symm⟩

/-- `H^0_x` of the skyscraper sheaf at `y`, placed in degree `0`, vanishes when `x` is not in the
closure of `y` (its global sections need not vanish). -/
theorem stalkCohomology_skyscraper_isZero (x y : X) [∀ U : Opens X, Decidable (y ∈ U)]
    (M : ModuleCat.{u} R) (h : ¬ y ⤳ x) :
    IsZero (stalkCohomology
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (skyscraperSheaf y M)) x 0) := by
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ 0).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} R) x) (ComplexShape.up ℤ) 0).app
        (skyscraperSheaf y M)) ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ _ _ ≪≫
      skyscraperPresheafStalkOfNotSpecializes y M h)
  exact (isZero_zero _).of_iso HasZeroObject.zeroIsoTerminal.symm

/-- A section of the skyscraper sheaf at `y` supported at `x` vanishes when `y` is not in the
closure of `x`. -/
theorem sectionsSupportedAt_skyscraper_eq_zero (x y : X) [∀ U : Opens X, Decidable (y ∈ U)]
    (M : ModuleCat.{u} R) (h : y ∉ closure {x})
    (s : (sectionsSupportedAt x).obj (skyscraperSheaf y M)) : s = 0 := by
  let V : Opens X := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩
  let ρ : V ⟶ ⊤ := homOfLE le_top
  have hV : y ∈ V := h
  have e : ((skyscraperSheaf y M).presheaf.germ V y hV).hom
      (((skyscraperSheaf y M).presheaf.map ρ.op).hom s.1) =
        ((skyscraperSheaf y M).presheaf.germ ⊤ y _root_.trivial).hom s.1 :=
    congrArg (fun g ↦ g.hom s.1) (Presheaf.germ_res (skyscraperSheaf y M).presheaf ρ y hV)
  have h0 : ((skyscraperSheaf y M).presheaf.germ ⊤ y _root_.trivial).hom s.1 = 0 :=
    e.symm.trans ((congrArg ((skyscraperSheaf y M).presheaf.germ V y hV).hom
      (LinearMap.mem_ker.1 s.2)).trans (map_zero _))
  exact Subtype.ext (skyscraper_eq_zero_of_germ y M (W := ⊤) (z := y) _root_.trivial
    (specializes_refl y) s.1 h0)

/-- On a bounded-below complex of injective sheaves, local cohomology at `x` is computed by
applying `Γ_{x}` termwise. -/
theorem localCohomologyAt_injective (x : X)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (I : HomotopyCategory.Plus (InjectiveObject (TopCat.Sheaf (ModuleCat.{u} R) X))) :
    Nonempty ((localCohomologyAt x).obj
        (DerivedCategory.Plus.Qh.obj ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj I)) ≅
      DerivedCategory.Plus.Qh.obj ((sectionsSupportedAt x).mapHomotopyCategoryPlus.obj
        ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj I))) :=
  ⟨(asIso ((sectionsSupportedAt x).rightDerivedFunctorPlusUnit.app _)).symm⟩

/-- The sections supported at `x` of the skyscraper sheaf at `x` with value `M` are `M`. -/
theorem nonempty_sectionsSupportedAt_skyscraper_iso (x : X) [∀ U : Opens X, Decidable (x ∈ U)]
    (M : ModuleCat.{u} R) : Nonempty ((sectionsSupportedAt x).obj (skyscraperSheaf x M) ≅ M) := by
  let V : Opens X := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩
  let ρ : V ⟶ ⊤ := homOfLE le_top
  have hx : x ∉ V := fun h ↦ h (subset_closure rfl)
  have hZ : IsZero ((skyscraperSheaf x M).presheaf.obj (op V)) :=
    (isZero_zero _).of_iso ((isTerminalSkyscraperSheafObjObjOfNotMem (p₀ := x) (A := M)
      (U := op V) hx).uniqueUpToIso HasZeroObject.zeroIsTerminal)
  have := ModuleCat.subsingleton_of_isZero hZ
  have hker : LinearMap.ker ((skyscraperSheaf x M).presheaf.map ρ.op).hom = ⊤ :=
    LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
  have p : (skyscraperSheaf x M).presheaf.obj (op ⊤) = M := if_pos _root_.trivial
  exact ⟨(LinearEquiv.ofTop _ hker ≪≫ₗ (eqToIso p).toLinearEquiv).toModuleIso⟩

/-- `Γ_{x}(X, -)` is left exact. -/
theorem sectionsSupportedAt_preservesFiniteLimits (x : X) :
    PreservesFiniteLimits (sectionsSupportedAt (R := R) x) := by
  refine ((Functor.preservesFiniteLimits_tfae (sectionsSupportedAt (R := R) x)).out 1 3).1 ?_
  rintro S ⟨hS, hf⟩
  let U : Opens X := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩
  let ρ : U ⟶ ⊤ := homOfLE le_top
  have := sectionsOver_preservesFiniteLimits (R := R) (⊤ : Opens X)
  have := sectionsOver_preservesFiniteLimits (R := R) U
  have hT : (S.map (sectionsOver (R := R) ⊤)).Exact ∧
      Mono ((sectionsOver (R := R) ⊤).map S.f) :=
    ⟨hS.map_of_mono_of_preservesKernel _ hf inferInstance, inferInstance⟩
  have hU : Mono ((sectionsOver (R := R) U).map S.f) := inferInstance
  have injT : Function.Injective ((sectionsOver (R := R) ⊤).map S.f).hom :=
    (ModuleCat.mono_iff_injective _).1 hT.2
  have injU : Function.Injective ((sectionsOver (R := R) U).map S.f).hom :=
    (ModuleCat.mono_iff_injective _).1 hU
  have nat (s : S.X₁.presheaf.obj (op ⊤)) :
      ((sectionsOver (R := R) U).map S.f).hom ((S.X₁.presheaf.map ρ.op).hom s) =
        (S.X₂.presheaf.map ρ.op).hom (((sectionsOver (R := R) ⊤).map S.f).hom s) :=
    congrArg (fun g ↦ g.hom s) (((TopCat.Sheaf.forget _ X).map S.f).naturality ρ.op)
  refine ⟨?_, (ModuleCat.mono_iff_injective _).2 fun a b hab ↦
    Subtype.ext (injT (congrArg Subtype.val hab))⟩
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hT.1 y.1 (congrArg Subtype.val hy)
  refine ⟨⟨z, LinearMap.mem_ker.2 (injU ?_)⟩, Subtype.ext hz⟩
  exact (nat z).trans ((congrArg (S.X₂.presheaf.map ρ.op).hom hz).trans
    ((LinearMap.mem_ker.1 y.2).trans (map_zero _).symm))

/-- `H^0_{c,x}` of a sheaf `F` placed in degree `0` is `Γ_{x}(X, F)`: `Γ_{x}` is left exact. -/
theorem nonempty_compactStalkCohomology_single_zero (x : X)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    Nonempty (compactStalkCohomology ((DerivedCategory.Plus.singleFunctor _ 0).obj F) x 0 ≅
      (sectionsSupportedAt x).obj F) :=
  have := sectionsSupportedAt_preservesFiniteLimits (R := R) x
  nonempty_homology_zero_rightDerivedFunctorPlus_single (sectionsSupportedAt x) F

/-- On a bounded-below complex of injective sheaves, `Rf_*` is `f_*` applied termwise. -/
theorem derivedPushforward_injective {Y : TopCat.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) Y)]
    (I : HomotopyCategory.Plus (InjectiveObject (TopCat.Sheaf (ModuleCat.{u} R) X))) :
    Nonempty ((derivedPushforward f).obj
        (DerivedCategory.Plus.Qh.obj ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj I)) ≅
      DerivedCategory.Plus.Qh.obj ((pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus.obj
        ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj I))) :=
  ⟨(asIso ((pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlusUnit.app _)).symm⟩

/-- `Rf_*` is the right derived functor of `f_*`: any right derived functor of `f_*` on `D⁺` is
isomorphic to it. -/
theorem derivedPushforward_unique {Y : TopCat.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) Y)]
    (G : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X) ⥤
      DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y))
    (α : (pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ G)
    [G.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso _)] :
    Nonempty (derivedPushforward f ≅ G) :=
  ⟨Functor.rightDerivedUnique (RF := (pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlus)
    (RF' := G) (α := (pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlusUnit)
    (α'₂ := α) (W := HomotopyCategory.Plus.quasiIso _)⟩

/-- `Rf_*` along the identity is the identity. -/
theorem nonempty_derivedPushforward_id
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)] :
    Nonempty (derivedPushforward (R := R) (𝟙 X) ≅ 𝟭 _) :=
  nonempty_rightDerivedFunctorPlus_iso _ _ <| NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun {K L} f ↦ by
      obtain ⟨K, hK⟩ := K
      obtain ⟨L, hL⟩ := L
      obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
      obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
      obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective f.hom
      have hf : f = ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map g) := by
        ext; exact hg.symm
      have key : (pushforward (ModuleCat.{u} R) (𝟙 X)).mapHomotopyCategoryPlus.map f = f := by
        rw [hf]
        ext : 1
        change (HomotopyCategory.quotient _ _).map
          (((pushforward (ModuleCat.{u} R) (𝟙 X)).mapHomologicalComplex _).map g) = _
        rfl
      dsimp only [Functor.comp_map, Functor.id_map]
      rw [key]
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `H^0` of `Rf_*` of a sheaf `F` placed in degree `0` is `f_* F`: `f_*` is left exact. -/
theorem nonempty_homology_zero_derivedPushforward_single {Y : TopCat.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) Y)]
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj
      ((derivedPushforward f).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
        (pushforward (ModuleCat.{u} R) f).obj F) :=
  nonempty_homology_zero_rightDerivedFunctorPlus_single (pushforward (ModuleCat.{u} R) f) F

section Fine

variable {F : TopCat.Sheaf (ModuleCat.{u} R) X} {V : Opens X}

/-- The map of the sections over `W` that an endomorphism of `F` over `V` contains. -/
noncomputable def localApp (φ : F.localEndomorphisms.obj (op V)) {W : Opens X} (h : W ≤ V) :
    F.presheaf.obj (op W) →ₗ[R] F.presheaf.obj (op W) :=
  (NatTrans.app φ (op (Over.mk (homOfLE h)))).hom

lemma localApp_res (φ : F.localEndomorphisms.obj (op V)) {W W' : Opens X} (h : W ≤ V)
    (h' : W' ≤ W) (s : F.presheaf.obj (op W)) :
    localApp φ (h'.trans h) ((F.presheaf.map (homOfLE h').op).hom s) =
      (F.presheaf.map (homOfLE h').op).hom (localApp φ h s) :=
  congrArg (fun g : F.presheaf.obj (op W) ⟶ F.presheaf.obj (op W') ↦ g.hom s)
    (NatTrans.naturality φ (Over.homMk (homOfLE h') :
      Over.mk (homOfLE (h'.trans h)) ⟶ Over.mk (homOfLE h)).op)

/-- The endomorphism of the stalk takes the germ of a section to the germ of its image. -/
lemma endomorphismStalk_germ (φ : F.localEndomorphisms.obj (op V)) {W : Opens X} (h : W ≤ V)
    {y : X} (hW : y ∈ W) (s : F.presheaf.obj (op W)) :
    F.endomorphismStalk (h hW) φ ((F.presheaf.germ W y hW).hom s) =
      (F.presheaf.germ W y hW).hom (localApp φ h s) := by
  have h₁ : F.presheaf.germ W y hW ≫ ModuleCat.ofHom (F.endomorphismStalk (h hW) φ) =
      F.endomorphismGerm (h hW) W hW φ := by
    rw [endomorphismStalk, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ModuleCat.ofHom_hom]
    exact colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ F.presheaf) _ (op ⟨W, hW⟩)
  refine (congrArg (fun g : F.presheaf.obj (op W) ⟶ F.presheaf.stalk y ↦ g.hom s) h₁).trans ?_
  have h₂ := localApp_res φ h (inf_le_left : W ⊓ V ≤ W) s
  have h₃ := congrArg (fun g : F.presheaf.obj (op W) ⟶ F.presheaf.stalk y ↦ g.hom (localApp φ h s))
    (F.presheaf.germ_res (homOfLE (inf_le_left : W ⊓ V ≤ W)) y ⟨hW, h hW⟩)
  exact (congrArg (F.presheaf.germ (W ⊓ V) y ⟨hW, h hW⟩).hom h₂).trans h₃

/-- Two endomorphisms over `V` agree if they agree on all sections over open sets inside
`V`. -/
lemma localEndomorphisms_ext {φ ψ : F.localEndomorphisms.obj (op V)}
    (h : ∀ (W : Opens X) (hW : W ≤ V) (s : F.presheaf.obj (op W)),
      localApp φ hW s = localApp ψ hW s) :
    φ = ψ :=
  NatTrans.ext <| funext fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦
    h W.unop.left W.unop.hom.le s

/-- The identity of `F` over an open set. -/
noncomputable def localId (F : TopCat.Sheaf (ModuleCat.{u} R) X) (V : Opens X) :
    F.localEndomorphisms.obj (op V) :=
  𝟙 ((Over.forget V).op ⋙ F.presheaf)

/-- Restricting an endomorphism does not change its values. -/
lemma localApp_map (φ : F.localEndomorphisms.obj (op V)) {W W' : Opens X} (h : W ≤ V)
    (h' : W' ≤ W) : localApp ((F.localEndomorphisms.map (homOfLE h).op).hom φ) h' =
      localApp φ (h'.trans h) := rfl

lemma localApp_sum {ι : Type*} (T : Finset ι) (t : ι → F.localEndomorphisms.obj (op V))
    {W : Opens X} (h : W ≤ V) (s : F.presheaf.obj (op W)) :
    localApp (∑ α ∈ T, t α) h s = ∑ α ∈ T, localApp (t α) h s := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The sections of a fine sheaf can be cut up along locally finite covers. -/
theorem IsFine.exists_sections (hF : IsFine F) (ι : Type u) (U : ι → Opens X) (hU : iSup U = ⊤)
    (hf : LocallyFinite (fun α ↦ (U α : Set X))) (V : Opens X) (s : F.presheaf.obj (op V)) :
    ∃ t : ι → F.presheaf.obj (op V),
      (∀ α (y : X) (hy : y ∈ V), y ∉ U α → (F.presheaf.germ V y hy).hom (t α) = 0) ∧
      ∀ y ∈ V, ∃ (W : Opens X) (hWV : W ≤ V), y ∈ W ∧ ∃ T : Finset ι,
        (∀ α ∉ T, (F.presheaf.map (homOfLE hWV).op).hom (t α) = 0) ∧
        (F.presheaf.map (homOfLE hWV).op).hom s =
          ∑ α ∈ T, (F.presheaf.map (homOfLE hWV).op).hom (t α) := by
  obtain ⟨t, ht, hs⟩ := hF ι U hU hf V (localId F V)
  refine ⟨fun α ↦ localApp (t α) le_rfl s, fun α y hy hyU ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← endomorphismStalk_germ, ht α y hy hyU]
    rfl
  · obtain ⟨W, hWV, hyW, T, h₀, h₁⟩ := hs y hy
    have e (α : ι) : (F.presheaf.map (homOfLE hWV).op).hom (localApp (t α) le_rfl s) =
        localApp ((F.localEndomorphisms.map (homOfLE hWV).op).hom (t α)) le_rfl
          ((F.presheaf.map (homOfLE hWV).op).hom s) := (localApp_res (t α) le_rfl hWV s).symm
    refine ⟨W, hWV, hyW, T, fun α hα ↦ ?_, ?_⟩
    · rw [e, h₀ α hα]
      rfl
    · simp only [e]
      rw [← localApp_sum, ← h₁]
      rfl

/-- The endomorphism of the stalk of `F` at `y` that an endomorphism of `F` induces. -/
noncomputable def stalkEnd (η : F ⟶ F) (y : X) : Module.End R (F.presheaf.stalk y) :=
  ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ Presheaf.stalkFunctor (ModuleCat.{u} R) y).map η).hom

/-- An endomorphism of `F` on the sections over `W`. -/
noncomputable def endApp (η : F ⟶ F) (W : Opens X) :
    F.presheaf.obj (op W) →ₗ[R] F.presheaf.obj (op W) :=
  (((TopCat.Sheaf.forget (ModuleCat.{u} R) X).map η).app (op W)).hom

lemma stalkEnd_germ (η : F ⟶ F) {W : Opens X} {y : X} (hW : y ∈ W) (s : F.presheaf.obj (op W)) :
    stalkEnd η y ((F.presheaf.germ W y hW).hom s) = (F.presheaf.germ W y hW).hom (endApp η W s) :=
  Presheaf.stalkFunctor_map_germ_apply W y hW ((TopCat.Sheaf.forget (ModuleCat.{u} R) X).map η) s

/-- Two endomorphisms over `V` agree if they agree on all stalks. -/
lemma localEndomorphisms_ext_stalk {φ ψ : F.localEndomorphisms.obj (op V)}
    (h : ∀ (y : X) (hy : y ∈ V), F.endomorphismStalk hy φ = F.endomorphismStalk hy ψ) : φ = ψ :=
  localEndomorphisms_ext fun W hW s ↦ Presheaf.section_ext F W _ _ fun y hy ↦ by
    refine (endomorphismStalk_germ φ hW hy s).symm.trans ?_
    rw [h y (hW hy)]
    exact endomorphismStalk_germ ψ hW hy s

/-- Linear maps from a stalk agree if they agree on germs over small open sets. -/
lemma stalk_linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {y : X} (hy : y ∈ V)
    {f g : F.presheaf.stalk y →ₗ[R] M}
    (h : ∀ (W : Opens X) (_ : W ≤ V) (hW : y ∈ W) (s : F.presheaf.obj (op W)),
      f ((F.presheaf.germ W y hW).hom s) = g ((F.presheaf.germ W y hW).hom s)) : f = g := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨W, hW, s, rfl⟩ := Presheaf.exists_germ_eq F.presheaf a
  have e := Presheaf.germ_res_apply F.presheaf (homOfLE (inf_le_left : W ⊓ V ≤ W)) y ⟨hW, hy⟩ s
  exact (congrArg f e).symm.trans ((h _ inf_le_right ⟨hW, hy⟩ _).trans (congrArg g e))

lemma endomorphismStalk_map (φ : F.localEndomorphisms.obj (op V)) {W : Opens X} (h : W ≤ V)
    {y : X} (hy : y ∈ W) :
    F.endomorphismStalk hy ((F.localEndomorphisms.map (homOfLE h).op).hom φ) =
      F.endomorphismStalk (h hy) φ :=
  stalk_linearMap_ext hy fun W' hW' hy' s ↦ by
    rw [endomorphismStalk_germ _ hW']
    exact (endomorphismStalk_germ φ (hW'.trans h) hy' s).symm

lemma endomorphismStalk_sum {ι : Type*} (T : Finset ι) (t : ι → F.localEndomorphisms.obj (op V))
    {y : X} (hy : y ∈ V) :
    F.endomorphismStalk hy (∑ α ∈ T, t α) = ∑ α ∈ T, F.endomorphismStalk hy (t α) :=
  map_sum _ _ _

/-- A sheaf `F` is fine exactly if it has partitions of unity: for every locally finite open cover
`U` there are endomorphisms `η α` of `F` that are zero on the stalks outside `U α` and have the
identity of `F` as their sum. -/
theorem isFine_iff_exists_partition : IsFine F ↔ ∀ (ι : Type u) (U : ι → Opens X), iSup U = ⊤ →
    ∀ hf : LocallyFinite (fun α ↦ (U α : Set X)), ∃ η : ι → (F ⟶ F),
      (∀ α, ∀ y ∉ U α, stalkEnd (η α) y = 0) ∧
      ∀ y, ∑ α ∈ (hf.point_finite y).toFinset, stalkEnd (η α) y = 1 := by
  refine ⟨fun hF ι U hU hf ↦ ?_, fun h ι U hU hf V s ↦ ?_⟩
  · obtain ⟨t, ht, hs⟩ := hF ι U hU hf ⊤ (localId F ⊤)
    let η (α : ι) : F ⟶ F := (TopCat.Sheaf.forget (ModuleCat.{u} R) X).preimage
      { app W := ModuleCat.ofHom (localApp (t α) (le_top : W.unop ≤ ⊤))
        naturality W W' f := ModuleCat.hom_ext <| LinearMap.ext fun a ↦
          localApp_res (t α) le_top f.unop.le a }
    have hη (α : ι) (y : X) : stalkEnd (η α) y =
        F.endomorphismStalk (V := ⊤) (y := y) (Opens.mem_top _) (t α) := by
      refine stalk_linearMap_ext (V := ⊤) (Opens.mem_top _) fun W hW hy a ↦ ?_
      rw [stalkEnd_germ, endomorphismStalk_germ _ hW]
      congr 1
      exact congrArg (fun g : F.presheaf ⟶ F.presheaf ↦ (g.app (op W)).hom a)
        ((TopCat.Sheaf.forget (ModuleCat.{u} R) X).map_preimage _)
    refine ⟨η, fun α y hy ↦ (hη α y).trans (ht α y (Opens.mem_top _) hy), fun y ↦ ?_⟩
    obtain ⟨W, hW, hy, T, h₀, h₁⟩ := hs y (Opens.mem_top _)
    have e (φ) : F.endomorphismStalk hy ((F.localEndomorphisms.map (homOfLE hW).op).hom φ) =
      F.endomorphismStalk (V := ⊤) (Opens.mem_top _) φ := endomorphismStalk_map φ hW hy
    have h₂ := congrArg (F.endomorphismStalk hy) h₁
    rw [endomorphismStalk_sum] at h₂
    simp only [e] at h₂
    have h₃ : F.endomorphismStalk (V := ⊤) (y := y) (Opens.mem_top _) (localId F ⊤) = 1 :=
      stalk_linearMap_ext (V := ⊤) (Opens.mem_top _) fun W hW hy a ↦
        endomorphismStalk_germ _ hW hy a
    classical
    simp only [hη]
    rw [← h₃, h₂]
    refine (Finset.sum_subset (Finset.subset_union_left (s₂ := T)) fun α _ hα ↦ ?_).trans
      (Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ ?_).symm
    · exact ht α y (Opens.mem_top y) fun h ↦ hα ((hf.point_finite y).mem_toFinset.2 h)
    · rw [← e, h₀ α hα, map_zero]
  · obtain ⟨η, hη, hs⟩ := h ι U hU hf
    let t (α : ι) : F.localEndomorphisms.obj (op V) :=
      Functor.whiskerLeft (Over.forget V).op ((TopCat.Sheaf.forget (ModuleCat.{u} R) X).map (η α)) ≫
        (s : (Over.forget V).op ⋙ F.presheaf ⟶ (Over.forget V).op ⋙ F.presheaf)
    have ht (α : ι) (y : X) (hy : y ∈ V) :
        F.endomorphismStalk hy (t α) = F.endomorphismStalk hy s * stalkEnd (η α) y := by
      refine stalk_linearMap_ext hy fun W hW hy' a ↦ ?_
      refine (endomorphismStalk_germ (t α) hW hy' a).trans ?_
      refine Eq.trans ?_ (congrArg (F.endomorphismStalk hy s) (stalkEnd_germ (η α) hy' a)).symm
      exact (endomorphismStalk_germ s hW hy' _).symm
    refine ⟨t, fun α y hy hyU ↦ by rw [ht, hη α y hyU, mul_zero], fun y hy ↦ ?_⟩
    obtain ⟨N, hN, hfin⟩ := hf y
    let W : Opens X := ⟨interior N, isOpen_interior⟩ ⊓ V
    have hWV : W ≤ V := inf_le_right
    have hW (α : ι) (hα : α ∉ hfin.toFinset) (z : X) (hz : z ∈ W) : z ∉ U α := fun h ↦
      hα (hfin.mem_toFinset.2 ⟨z, h, interior_subset hz.1⟩)
    refine ⟨W, hWV, ⟨mem_interior_iff_mem_nhds.2 hN, hy⟩, hfin.toFinset, fun α hα ↦ ?_, ?_⟩
    · refine localEndomorphisms_ext_stalk fun z hz ↦ ?_
      rw [endomorphismStalk_map _ hWV hz, ht, hη α z (hW α hα z hz), mul_zero, map_zero]
    · refine localEndomorphisms_ext_stalk fun z hz ↦ ?_
      rw [endomorphismStalk_sum]
      simp only [endomorphismStalk_map _ hWV hz, ht]
      rw [← Finset.mul_sum, ← Finset.sum_subset (s₁ := (hf.point_finite z).toFinset), hs z, mul_one]
      · intro α hα
        by_contra h
        exact hW α h z hz ((hf.point_finite z).mem_toFinset.1 hα)
      · intro α _ hα
        exact hη α z fun h ↦ hα ((hf.point_finite z).mem_toFinset.2 h)

/-- On a normal space a fine sheaf has partitions of unity whose members vanish on a neighbourhood of
the complement of the given open sets. -/
theorem IsFine.exists_partition_near [NormalSpace X] (hF : IsFine F) (ι : Type u)
    (U : ι → Opens X) (hU : iSup U = ⊤) (hf : LocallyFinite (fun α ↦ (U α : Set X))) :
    ∃ η : ι → (F ⟶ F),
      (∀ α, ∃ N : Set X, IsOpen N ∧ (U α : Set X)ᶜ ⊆ N ∧ ∀ y ∈ N, stalkEnd (η α) y = 0) ∧
      ∀ y, ∑ α ∈ (hf.point_finite y).toFinset, stalkEnd (η α) y = 1 := by
  obtain ⟨V, hV, hVo, hVU⟩ := exists_iUnion_eq_closure_subset (fun α ↦ (U α).2) hf.point_finite
    ((Opens.coe_iSup U).symm.trans (congrArg _ hU))
  have hVU' (α : ι) : V α ⊆ U α := subset_closure.trans (hVU α)
  obtain ⟨η, h₀, h₁⟩ := isFine_iff_exists_partition.1 hF ι (fun α ↦ ⟨V α, hVo α⟩)
    (Opens.ext ((Opens.coe_iSup _).trans hV)) (hf.subset hVU')
  refine ⟨η, fun α ↦ ⟨(closure (V α))ᶜ, isClosed_closure.isOpen_compl,
    Set.compl_subset_compl.2 (hVU α), fun y hy ↦ h₀ α y fun h ↦ hy (subset_closure h)⟩, fun y ↦ ?_⟩
  refine (Finset.sum_subset (fun α hα ↦ ?_) fun α _ hα ↦ ?_).symm.trans (h₁ y)
  · exact (hf.point_finite y).mem_toFinset.2
      (hVU' α ((Set.Finite.mem_toFinset (s := {α | y ∈ V α}) _).1 hα))
  · exact h₀ α y fun h ↦ hα ((Set.Finite.mem_toFinset _).2 h)

end Fine

open AdditionalLemmas

/-- The endomorphism of the sheaf of continuous functions that multiplies by a function. -/
noncomputable def mulFunction {X : TopCat.{0}} (ρ : C(X, ℝ)) :
    continuousSheaf X ℝ ⟶ continuousSheaf X ℝ :=
  (TopCat.Sheaf.forget (ModuleCat.{0} ℤ) X).preimage
    { app W := ModuleCat.ofHom (AddMonoidHom.mulLeft (ρ.restrict (W.unop : Set X))).toIntLinearMap
      naturality _ _ _ := rfl }

/-- The value at a point of a section of the sheaf of continuous maps. -/
def valueAt {X : TopCat.{0}} {A : Type} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {W : Opens X} {z : X} (hz : z ∈ W) :
    (continuousSheaf X A).presheaf.obj (op W) →+ A where
  toFun (a : C(W, A)) := a ⟨z, hz⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma valueAt_mulFunction {X : TopCat.{0}} (ρ : C(X, ℝ)) {W : Opens X} {z : X} (hz : z ∈ W)
    (a : (continuousSheaf X ℝ).presheaf.obj (op W)) :
    valueAt hz (endApp (mulFunction ρ) W a) = ρ z * valueAt hz a :=
  congrArg (fun g : (continuousSheaf X ℝ).presheaf ⟶ (continuousSheaf X ℝ).presheaf ↦
    valueAt hz ((g.app (op W)).hom a)) ((TopCat.Sheaf.forget (ModuleCat.{0} ℤ) X).map_preimage _)

/-- Sections of the sheaf of continuous maps have the same germ at `y` exactly if they have
the same values near `y`. -/
lemma continuousSheaf_germ_eq_iff {X : TopCat.{0}} {A : Type} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {W : Opens X} {y : X} (hy : y ∈ W)
    {a b : (continuousSheaf X A).presheaf.obj (op W)} :
    ((continuousSheaf X A).presheaf.germ W y hy).hom a =
      ((continuousSheaf X A).presheaf.germ W y hy).hom b ↔
    ∀ᶠ z in nhds y, ∀ hz : z ∈ W, valueAt hz a = valueAt hz b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, hyN, i, j, e⟩ := Presheaf.germ_eq _ y hy hy a b h
    filter_upwards [N.2.mem_nhds hyN] with z hz _
    exact congrArg (valueAt (A := A) (W := N) hz) e
  · obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 h
    refine Presheaf.germ_ext _ (⟨N, hNo⟩ ⊓ W) ⟨hyN, hy⟩ (homOfLE inf_le_right)
      (homOfLE inf_le_right) (ContinuousMap.ext fun z ↦ ?_)
    exact hN z.1 z.2.1 z.2.2

/-- The sheaf of continuous real functions on a normal space is fine: multiply with the functions of
a partition of unity. -/
theorem isFine_continuousSheaf_real (X : TopCat.{0}) [NormalSpace X] :
    IsFine (continuousSheaf X ℝ) := by
  refine isFine_iff_exists_partition.2 fun ι U hU hf ↦ ?_
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun α ↦ (U α : Set X)) (fun α ↦ (U α).2) hf
    (by rw [← Opens.coe_iSup, hU]; exact subset_rfl)
  refine ⟨fun α ↦ mulFunction (ρ α), fun α y hy ↦ ?_, fun y ↦ ?_⟩
  · refine stalk_linearMap_ext (V := ⊤) (Opens.mem_top y) fun W _ hW a ↦ ?_
    refine (stalkEnd_germ _ hW a).trans (Eq.trans ?_ (map_zero
      ((continuousSheaf X ℝ).presheaf.germ W y hW).hom))
    refine (continuousSheaf_germ_eq_iff hW).2 ?_
    filter_upwards [(isClosed_tsupport (ρ α)).isOpen_compl.mem_nhds fun h ↦ hy (hρ α h)] with z hz h
    exact (valueAt_mulFunction _ h a).trans ((mul_eq_zero_of_left
      (image_eq_zero_of_notMem_tsupport hz) _).trans (map_zero (valueAt h)).symm)
  · refine stalk_linearMap_ext (V := ⊤) (Opens.mem_top y) fun W _ hW a ↦ ?_
    rw [LinearMap.sum_apply]
    simp only [stalkEnd_germ]
    rw [← map_sum]
    refine (continuousSheaf_germ_eq_iff hW).2 ?_
    filter_upwards [ρ.eventually_finsupport_subset y] with z hz hzW
    have h := ρ.sum_finsupport' (Set.mem_univ z) (hz.trans fun α hα ↦
      (hf.point_finite y).mem_toFinset.2 (hρ α ((ρ.mem_fintsupport_iff y α).1 hα)))
    rw [map_sum]
    simp only [valueAt_mulFunction]
    rw [← Finset.sum_mul, h, one_mul]

/-- The sheaf of continuous maps from the real line to the circle is not fine: its endomorphisms map
the constant map `1/2` to a constant map. -/
theorem not_isFine_continuousSheaf_circle :
    ¬ IsFine (continuousSheaf (TopCat.of ℝ) UnitAddCircle) := by
  intro h
  obtain ⟨η, h₀, h₁⟩ := isFine_iff_exists_partition.1 h Bool
    (fun b ↦ cond b ⟨Set.Iio 1, isOpen_Iio⟩ ⟨Set.Ioi 0, isOpen_Ioi⟩) (by
      refine top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ?_
      obtain hx | hx := lt_or_ge (x : ℝ) 1
      · exact ⟨true, hx⟩
      · exact ⟨false, lt_of_lt_of_le one_pos hx⟩) (locallyFinite_of_finite _)
  let c : (continuousSheaf (TopCat.of ℝ) UnitAddCircle).presheaf.obj (op ⊤) :=
    (ContinuousMap.const _ ((1 / 2 : ℝ) : UnitAddCircle) :
      C((⊤ : Opens (TopCat.of ℝ)), UnitAddCircle))
  have hc : c + c = 0 := ContinuousMap.ext fun _ ↦ by
    refine (AddCircle.coe_add (p := 1) (1 / 2 : ℝ) (1 / 2)).symm.trans ?_
    rw [add_halves, AddCircle.coe_period]
    rfl
  let b := endApp (η true) ⊤ c
  have hb : b + b = 0 := by rw [← map_add, hc, map_zero]
  let g (x : ℝ) : UnitAddCircle := valueAt (X := TopCat.of ℝ) (Opens.mem_top x) b
  have hg : Continuous g := (b : C((⊤ : Opens (TopCat.of ℝ)), UnitAddCircle)).continuous.comp
    (Continuous.subtype_mk continuous_id fun x ↦ Opens.mem_top x)
  have hg₂ (x : ℝ) : g x + g x = 0 := by
    rw [← map_add, hb, map_zero]
  have hgc (x y : ℝ) : g x = g y := by
    by_contra hne
    refine (isPreconnected_range hg).infinite_of_nontrivial ⟨g x, ⟨x, rfl⟩, g y, ⟨y, rfl⟩, hne⟩ ?_
    refine (AddCircle.finite_torsion (1 : ℝ) two_pos).subset ?_
    rintro _ ⟨x, rfl⟩
    exact (two_nsmul _).trans (hg₂ x)
  have h₂ : g 2 = 0 := by
    have e := stalkEnd_germ (η true) (Opens.mem_top (α := TopCat.of ℝ) (2 : ℝ)) c
    rw [h₀ true (2 : ℝ) (by change ¬ (2 : ℝ) < 1; norm_num), LinearMap.zero_apply] at e
    exact ((continuousSheaf_germ_eq_iff (Opens.mem_top _)).1
      (e.symm.trans (map_zero _).symm)).self_of_nhds (Opens.mem_top _)
  have h₃ : g (-1) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    have e := stalkEnd_germ (η true) (Opens.mem_top (α := TopCat.of ℝ) (-1 : ℝ)) c
    have h₁' := h₁ (-1 : ℝ)
    rw [Finset.sum_eq_single true] at h₁'
    · rw [h₁', Module.End.one_apply] at e
      exact ((continuousSheaf_germ_eq_iff (Opens.mem_top _)).1 e.symm).self_of_nhds
        (Opens.mem_top _)
    · intro α _ hα
      rw [Bool.eq_false_of_not_eq_true hα]
      exact h₀ false (-1 : ℝ) (by change ¬ (0 : ℝ) < -1; norm_num)
    · intro h
      refine absurd ((Set.Finite.mem_toFinset _).2 ?_) h
      change (-1 : ℝ) < 1
      norm_num
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (h₃.symm.trans ((hgc (-1) 2).trans h₂))
  have hn' : (n : ℝ) = 1 / 2 := by simpa using hn
  have hn₂ : n * 2 = 1 := by exact_mod_cast (by rw [hn']; norm_num : (n : ℝ) * 2 = 1)
  omega

/-- The skyscraper sheaf (nonzero value) at a point `y` is not fine when two points `a`, `c` in the
closure of `y` are separated by an open cover `U₁ ∪ U₂ = X` with `a ∉ U₁`, `c ∉ U₂`: every nonzero
section has support the whole closure of `y`, so no section is supported in `U₁` or in `U₂`. -/
theorem not_isFine_skyscraper (y a c : X) [∀ U : Opens X, Decidable (y ∈ U)]
    (M : ModuleCat.{u} R) [Nontrivial M] (U₁ U₂ : Opens X) (hcov : U₁ ⊔ U₂ = ⊤)
    (ha : y ⤳ a) (hc : y ⤳ c) (ha₁ : a ∉ U₁) (hc₂ : c ∉ U₂) :
    ¬ IsFine (skyscraperSheaf y M) := by
  intro hF
  let U : ULift.{u} Bool → Opens X := fun b ↦ cond b.down U₁ U₂
  have hU : iSup U = ⊤ :=
    top_le_iff.1 (hcov.symm.le.trans (sup_le (le_iSup U ⟨true⟩) (le_iSup U ⟨false⟩)))
  have hy : y ∈ (⊤ : Opens X) := _root_.trivial
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have p : (skyscraperSheaf y M).presheaf.obj (op ⊤) = M := if_pos hy
  let s : (skyscraperSheaf y M).presheaf.obj (op ⊤) := ModuleCat.Hom.hom (eqToHom p.symm) m
  obtain ⟨t, hsupp, hloc⟩ :=
    hF.exists_sections (ULift.{u} Bool) U hU (locallyFinite_of_finite _) ⊤ s
  have ht : ∀ b, t b = 0 := by
    rintro ⟨b⟩
    cases b
    · exact skyscraper_eq_zero_of_germ y M (W := ⊤) (z := c) _root_.trivial hc (t ⟨false⟩)
        (hsupp ⟨false⟩ c _root_.trivial hc₂)
    · exact skyscraper_eq_zero_of_germ y M (W := ⊤) (z := a) _root_.trivial ha (t ⟨true⟩)
        (hsupp ⟨true⟩ a _root_.trivial ha₁)
  obtain ⟨W, hWV, hyW, T, -, hsum⟩ := hloc y _root_.trivial
  have hres : ((skyscraperSheaf y M).presheaf.map (homOfLE hWV).op).hom s = 0 := by
    refine hsum.trans (Finset.sum_eq_zero fun b _ ↦ ?_)
    rw [ht b, map_zero]
  have hgerm : ((skyscraperSheaf y M).presheaf.germ ⊤ y hy).hom s = 0 :=
    (congrArg (fun g ↦ g.hom s)
      (Presheaf.germ_res (skyscraperSheaf y M).presheaf (homOfLE hWV) y hyW)).symm.trans
      ((congrArg ((skyscraperSheaf y M).presheaf.germ W y hyW).hom hres).trans (map_zero _))
  have hs0 : s = 0 := skyscraper_eq_zero_of_germ y M hy (specializes_refl y) s hgerm
  exact hm ((ModuleCat.mono_iff_injective (eqToHom p.symm)).1 inferInstance
    (hs0.trans (map_zero _).symm))

/-- On a space with at most one point every sheaf is fine (the degenerate case). -/
theorem isFine_of_subsingleton [Subsingleton X] (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsFine F := by
  classical
  intro ι U hU _ V s
  by_cases hV : ∃ y, y ∈ V
  · obtain ⟨y, -⟩ := hV
    obtain ⟨α₀, hα₀⟩ : ∃ α, y ∈ U α := Opens.mem_iSup.1 (by rw [hU]; trivial)
    refine ⟨fun α ↦ if α = α₀ then s else 0, fun α z hz hzU ↦ ?_,
      fun z hz ↦ ⟨V, le_rfl, hz, {α₀}, fun α hα ↦ ?_, ?_⟩⟩
    · have hne : α ≠ α₀ := fun h ↦ hzU (by rw [h, Subsingleton.elim z y]; exact hα₀)
      simp only [if_neg hne, map_zero]
    · have hne : α ≠ α₀ := fun h ↦ hα (h ▸ Finset.mem_singleton_self _)
      simp only [if_neg hne, map_zero]
    · simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
        LinearMap.id_coe, id_eq, Finset.sum_ite_eq', Finset.mem_singleton, ↓reduceIte]
  · exact ⟨fun _ ↦ 0, fun _ z hz _ ↦ absurd ⟨z, hz⟩ hV, fun z hz ↦ absurd ⟨z, hz⟩ hV⟩

/-- A complex of fine sheaves is its own fine resolution (by the identity). -/
theorem nonempty_fineResolution_of_isFine (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ)
    (hK : ∀ n, IsFine (K.X n)) : Nonempty (FineResolution K) :=
  ⟨{ T := K, ι := 𝟙 K, isFine := hK }⟩

/-- A complex with a fine resolution by the zero complex is acyclic: the resolution map is a
quasi-isomorphism, not merely a map. -/
theorem FineResolution.isZero_homology_of_isZero
    {K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} (r : FineResolution K)
    (h : ∀ n, IsZero (r.T.X n)) (i : ℤ) : IsZero (K.homology i) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ (S := r.T.sc i) (h i)).of_iso
    (@asIso _ _ _ _ (HomologicalComplex.homologyMap r.ι i)
      ((quasiIsoAt_iff_isIso_homologyMap r.ι i).1 (r.quasiIso.quasiIsoAt i)))

/-- `H^0(U, F)` of a sheaf `F` placed in degree `0` is `Γ(U, F) = F(U)`. -/
theorem nonempty_hypercohomology_single_zero (U : Opens X)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj
      ((hypercohomology U).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
        F.presheaf.obj (op U)) :=
  have := sectionsOver_preservesFiniteLimits (R := R) U
  nonempty_homology_zero_rightDerivedFunctorPlus_single (sectionsOver U) F

/-- The hypercohomology `H^i(U, F)` of a sheaf `F` placed in degree `0` vanishes for `i < 0`. -/
theorem isZero_hypercohomology_single (U : Opens X)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (F : TopCat.Sheaf (ModuleCat.{u} R) X) (i : ℤ)
    (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj
      ((hypercohomology U).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
  isZero_homology_rightDerivedFunctorPlus_single (sectionsOver U) F i hi

/-- With the single stratum `X`, a complex is constructible exactly when every cohomology sheaf
`H^i(K)` is locally constant (on `X`, seen as the stratum `univ`) with finite stalks. -/
theorem isConstructible_univ_iff (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) :
    IsConstructible (fun _ : Unit ↦ (Set.univ : Set X)) K ↔
      ∀ i : ℤ, ((pullback (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (Set.univ : Set X) ⟶ X)).obj (K.homology i)).IsLocallyConstant ∧
        ∀ x, Module.Finite R ((K.homology i).presheaf.stalk x) :=
  ⟨fun h i ↦ ⟨(h.2 i ()).1, fun x ↦ (h.2 i ()).2 x (Set.mem_univ x)⟩,
    fun h ↦ ⟨fun x ↦ ⟨(), Set.mem_univ x⟩, fun i _ ↦ ⟨(h i).1, fun x _ ↦ (h i).2 x⟩⟩⟩

/-- A skyscraper sheaf at a point `x` of a stratum, with value a non-finite module, placed in
degree `0`, is not constructible: its `H^0` has a non-finite stalk at `x`. -/
theorem not_isConstructible_skyscraper {ι : Type*} (S : ι → Set X) (j : ι) (x : X) (hx : x ∈ S j)
    [∀ U : Opens X, Decidable (x ∈ U)] (M : ModuleCat.{u} R) (hM : ¬ Module.Finite R M) :
    ¬ IsConstructible S
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (skyscraperSheaf x M)) := by
  intro h
  have hfin := (h.2 0 j).2 x hx
  let e : (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (skyscraperSheaf x M)).homology 0).presheaf.stalk x ≅ M :=
    (Presheaf.stalkFunctor (ModuleCat.{u} R) x).mapIso
      ((TopCat.Sheaf.forget (ModuleCat.{u} R) X).mapIso
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
          (skyscraperSheaf x M))) ≪≫
      skyscraperPresheafStalkOfSpecializes x M (specializes_refl x)
  exact hM (Module.Finite.equiv e.toLinearEquiv)

/-- Every acyclic complex is constructible, with respect to any strata covering `X`: the condition
is on the cohomology sheaves, not on the terms of the complex. -/
theorem isConstructible_of_acyclic {ι : Type*} (S : ι → Set X) (hS : ∀ x, ∃ j, x ∈ S j)
    (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (hK : ∀ i, IsZero (K.homology i)) :
    IsConstructible S K := by
  refine ⟨hS, fun i j ↦ ?_⟩
  refine ⟨?_, fun x _ ↦ ?_⟩
  · have hZ := Functor.map_isZero (pullback (ModuleCat.{u} R)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (S j) ⟶ X)) (hK i)
    have hZ' := Functor.map_isZero (sheafToPresheaf _ _) hZ
    intro y
    refine ⟨⊤, _root_.trivial, ?_⟩
    have hC : IsZero ((constantSheaf (Opens.grothendieckTopology (⊤ : Opens (TopCat.of (S j))))
        (ModuleCat.{u} R)).obj 0) :=
      Functor.map_isZero (presheafToSheaf _ _) (Functor.isZero _ fun _ ↦ isZero_zero _)
    have hR : IsZero ((⊤ : Opens (TopCat.of (S j))).sheafRestrict.obj
        ((pullback (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of (S j) ⟶ X)).obj (K.homology i))) :=
      IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _
        (Functor.isZero _ fun _ ↦ hZ'.obj _)
    exact Sheaf.isConstant_of_iso _ (hR.iso hC)
  · have hz : IsZero ((K.homology i).presheaf.stalk x) :=
      Functor.map_isZero (TopCat.Sheaf.forget _ X ⋙ Presheaf.stalkFunctor _ x) (hK i)
    have := ModuleCat.subsingleton_of_isZero hz
    infer_instance

/-- Mathlib's cohomology sheaf `HomologicalComplex.homology` of a complex of sheaves is the source's
`H^i(S) = ker(dⁱ) / Im(dⁱ⁻¹)`, the cokernel of the inclusion of the image of `dⁱ⁻¹` into the
kernel of `dⁱ`, formed in the abelian category of sheaves.
Catalogue: nt-def-cohomology-sheaf. -/
theorem nonempty_homology_iso_cokernel_abelianImageToKernel
    (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (i : ℤ) :
    Nonempty (K.homology i ≅ cokernel (K.sc' (i - 1) i (i + 1)).abelianImageToKernel) := by
  let S := K.sc' (i - 1) i (i + 1)
  have h : kernel.lift S.g S.f S.zero =
      Abelian.factorThruImage S.f ≫ S.abelianImageToKernel := by
    rw [← cancel_mono (kernel.ι S.g), Category.assoc, S.abelianImageToKernel_comp_kernel_ι,
      kernel.lift_ι, Abelian.image.fac]
  exact ⟨K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫
    S.homologyIsoCokernelLift ≪≫ cokernelIsoOfEq h ≪≫ cokernelEpiComp _ _⟩

/-- Mathlib's pushforward `TopCat.Sheaf.pushforward` is the source's `f_*`: the sections of `f_* S`
over an open `U` are the sections of `S` over `f⁻¹(U)`.
Catalogue: nt-def-pushforward-sheaf. -/
theorem pushforward_sections_eq_preimage_sections {Y : TopCat.{u}} (f : X ⟶ Y)
    (S : TopCat.Sheaf (ModuleCat.{u} R) X) (U : Opens Y) :
    ((pushforward (ModuleCat.{u} R) f).obj S).presheaf.obj (op U) =
      S.presheaf.obj (op ⟨f ⁻¹' U, U.isOpen.preimage f.hom.continuous⟩) :=
  rfl

/-- Mathlib's `QuasiIso` of complexes of sheaves is the source's quasi-isomorphism: `φ : K ⟶ L`
is one exactly when it induces isomorphisms `H^i_x(K) ≅ H^i_x(L)` of stalk cohomology for every
`i` and every point `x`.
Catalogue: nt-def-quasi-isomorphism. -/
theorem quasiIso_iff_isIso_stalkCohomology_map
    {K L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ ∀ (i : ℤ) (x : X),
      IsIso (X := stalkCohomology K x i) (Y := stalkCohomology L x i)
        (HomologicalComplex.homologyMap (((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
          Presheaf.stalkFunctor (ModuleCat.{u} R) x).mapHomologicalComplex _).map φ) i) := by
  rw [quasiIso_iff]
  refine forall_congr' fun i ↦ ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, Presheaf.isIso_iff_stalkFunctor_map_iso]
  refine forall_congr' fun x ↦ ?_
  exact NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso
    (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ Presheaf.stalkFunctor (ModuleCat.{u} R) x)).symm
    ((HomologicalComplex.shortComplexFunctor _ _ i).map φ)

/-- A sheaf all of whose modules of sections are trivial is fine. -/
theorem isFine_of_subsingleton_sections (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (hF : ∀ V : Opens X, Subsingleton (F.presheaf.obj (op V))) : IsFine F := by
  intro ι U _ _ V s
  refine ⟨fun _ ↦ 0, fun _ _ _ _ ↦ map_zero _, fun y hy ↦
    ⟨V, le_rfl, hy, ∅, fun _ _ ↦ map_zero _, Subsingleton.elim _ _⟩⟩

/-- The zero sheaf is fine. -/
theorem isFine_zero : IsFine (0 : TopCat.Sheaf (ModuleCat.{u} R) X) := by
  refine isFine_of_subsingleton_sections _ fun V ↦ ModuleCat.subsingleton_of_isZero ?_
  have h : IsZero ((TopCat.Sheaf.forget (ModuleCat.{u} R) X).obj 0) :=
    Functor.map_isZero _ (isZero_zero _)
  exact Functor.map_isZero ((evaluation _ _).obj (op V)) h

/-- On a T₁ space the skyscraper sheaf at a point `p` is fine: a section `s` is the sum of `s`,
supported in any open set of the cover containing `p`, and zeros. -/
theorem isFine_skyscraperSheaf [T1Space X] (p : X) [∀ U : Opens X, Decidable (p ∈ U)]
    (M : ModuleCat.{u} R) : IsFine (skyscraperSheaf p M) := by
  classical
  intro ι U hU _ V s
  obtain ⟨α₀, hα₀⟩ : ∃ α, p ∈ U α := Opens.mem_iSup.1 (by rw [hU]; trivial)
  refine ⟨fun α ↦ if α = α₀ then s else 0, fun α y hy hyU ↦ ?_,
    fun z hz ↦ ⟨V, le_rfl, hz, {α₀}, fun α hα ↦ ?_, ?_⟩⟩
  · by_cases hα : α = α₀
    · subst hα
      have hsp : ¬ p ⤳ y := fun h ↦ hyU (by rw [← h.eq]; exact hα₀)
      have : Subsingleton ((skyscraperSheaf p M).presheaf.stalk y) :=
        ModuleCat.subsingleton_of_isZero
          (skyscraperPresheafStalkOfNotSpecializesIsTerminal p M hsp).isZero
      exact Subsingleton.elim _ _
    · simp only [if_neg hα, map_zero]
  · have hne : α ≠ α₀ := fun h ↦ hα (h ▸ Finset.mem_singleton_self _)
    simp only [if_neg hne, map_zero]
  · simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      LinearMap.id_coe, id_eq, Finset.sum_ite_eq', Finset.mem_singleton, ↓reduceIte]

/-- Membership of `0` in an open set of the real line, by classical logic. -/
noncomputable instance decidableMemZero_prepWitness (U : Opens (TopCat.of ℝ)) :
    Decidable ((0 : ℝ) ∈ U) :=
  Classical.dec _

/-- The skyscraper sheaf of abelian groups on the real line with value `ℤ` at the origin. -/
noncomputable def skyscraperZero_prepWitness : TopCat.Sheaf (ModuleCat.{0} ℤ) (TopCat.of ℝ) :=
  skyscraperSheaf (X := TopCat.of ℝ) (0 : ℝ) (ModuleCat.of ℤ ℤ)

/-- The skyscraper sheaf `ℤ` at the origin of the real line, as a complex in degree `0`. -/
noncomputable def skyscraperZeroComplex_prepWitness :
    CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℤ) (TopCat.of ℝ)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj skyscraperZero_prepWitness

/-- Every term of the complex `skyscraperZeroComplex_prepWitness` is fine. -/
theorem isFine_skyscraperZeroComplex_prepWitness_X (n : ℤ) :
    IsFine (skyscraperZeroComplex_prepWitness.X n) := by
  change IsFine (if n = 0 then skyscraperZero_prepWitness else 0)
  split_ifs
  · exact isFine_skyscraperSheaf _ _
  · exact isFine_zero

/-- A fine resolution of the skyscraper sheaf `ℤ` at the origin of the real line (in degree `0`):
the sheaf is fine (the real line is T₁), so the identity is a fine resolution. The resolved complex
is not zero (`skyscraperZero_prepWitness_not_isZero`).
Catalogue: nt-def-fine-resolution. -/
noncomputable def skyFineRes_prepWitness : FineResolution skyscraperZeroComplex_prepWitness where
  T := skyscraperZeroComplex_prepWitness
  ι := 𝟙 _
  isFine := isFine_skyscraperZeroComplex_prepWitness_X

/-- The skyscraper sheaf `ℤ` at the origin of the real line is not the zero sheaf. -/
theorem skyscraperZero_prepWitness_not_isZero : ¬ IsZero skyscraperZero_prepWitness := by
  intro h
  have h' := Functor.map_isZero ((evaluation _ _).obj (op (⊤ : Opens (TopCat.of ℝ))))
    (Functor.map_isZero (TopCat.Sheaf.forget (ModuleCat.{0} ℤ) (TopCat.of ℝ)) h)
  have hs : Subsingleton (ModuleCat.of ℤ ℤ) := by
    have e : (skyscraperZero_prepWitness.presheaf.obj (op ⊤)) = ModuleCat.of ℤ ℤ :=
      if_pos (show (0 : ℝ) ∈ (⊤ : Opens (TopCat.of ℝ)) from _root_.trivial)
    exact e ▸ ModuleCat.subsingleton_of_isZero h'
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

end TopCat.Sheaf
