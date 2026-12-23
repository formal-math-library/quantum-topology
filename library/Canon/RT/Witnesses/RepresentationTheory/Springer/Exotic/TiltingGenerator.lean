import Canon.RepresentationTheory.Springer.Exotic.TiltingGenerator
import Canon.RepresentationTheory.Springer.Exotic.TiltingGenerator.Sanity
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

open CategoryTheory
open Limits Opposite
open AlgebraicGeometry

attribute [local instance]
  HasDerivedCategory.standard

namespace RT.Witnesses.RepresentationTheory.Springer.Exotic.TiltingGenerator

variable (k : Type) [Field k]

/-- A bijective linear map is a localisation at any submonoid `T` all of whose
elements are invertible. -/
theorem isLocalizedModule_of_bijective
    {A : Type} [CommRing A] (T : Submonoid A) (units : ∀ a ∈ T, IsUnit a)
    {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (φ : X →ₗ[A] Y) (bij : Function.Bijective φ) :
    IsLocalizedModule T φ :=
  { exists_of_eq := fun e => ⟨1, by rw [bij.injective e]⟩
    surj := fun y => (bij.surjective y).elim fun x hx => ⟨(x, 1), by simp [hx]⟩
    map_units := fun a => IsUnit.map (algebraMap A (Module.End A Y)) (units _ a.property) }

/-- A linear map into the zero module is a localisation at any submonoid
containing `0`. -/
theorem isLocalizedModule_of_subsingleton
    {A : Type} [CommRing A] (T : Submonoid A) (zeroIn : (0 : A) ∈ T)
    {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [Subsingleton Y] (φ : X →ₗ[A] Y) :
    IsLocalizedModule T φ :=
  { exists_of_eq := fun _ => Exists.intro (⟨0, zeroIn⟩ : T) (by simp)
    surj := fun _ => ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩
    map_units := fun _ => isUnit_of_subsingleton _ }

/-- If the open `V` is all of the space, then a presheaf of modules restricts
bijectively from `⊤` to `V`. -/
theorem bijective_map_of_eq_top
    {X : TopCat} {A : Type} [Ring A] (G : (TopologicalSpace.Opens X)ᵒᵖ ⥤ ModuleCat A)
    (V : TopologicalSpace.Opens X) (full : V = ⊤) (j : V ⟶ ⊤) :
    Function.Bijective (G.map j.op).hom := by
  subst full
  have key : G.map j.op = 𝟙 _ := by
    rw [Subsingleton.elim j (𝟙 _), op_id, G.map_id]
  rw [key]
  exact Function.bijective_id

/-- Over `Spec k`, restricting a module to a basic open is always a localisation. -/
theorem isLocalizing (F : (Spec (CommRingCat.of k)).Modules) :
    IsLocalizing (modulesSpecToSheaf.obj F) := by
  intro a
  obtain ha | rfl := (eq_or_ne a 0).symm
  · -- Here `a` is invertible, so its basic open is everything.
    have au : IsUnit a := isUnit_iff_ne_zero.mpr ha
    have full : PrimeSpectrum.basicOpen a = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      refine (PrimeSpectrum.mem_basicOpen _ _).mpr fun hx => ?_
      exact x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx au)
    refine isLocalizedModule_of_bijective _ ?powers _ ?restr
    case restr => exact bijective_map_of_eq_top _ _ full _
    case powers =>
      intro b hb
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hb
      exact au.pow n
  · -- There are no nonzero sections over the empty set, the basic open of `0`.
    have noSections : IsZero ((modulesSpecToSheaf.obj F).obj.obj
        (op (PrimeSpectrum.basicOpen 0))) :=
      ((modulesSpecToSheaf.obj F).isTerminalOfEqEmpty
        PrimeSpectrum.basicOpen_zero).isZero
    have vanish : Subsingleton ((modulesSpecToSheaf.obj F).obj.obj
        (op <| PrimeSpectrum.basicOpen (0 : CommRingCat.of k))) :=
      (ModuleCat.isZero_iff_subsingleton).mp noSections
    refine isLocalizedModule_of_subsingleton _ ?_ _
    exact Submonoid.mem_powers _

instance isQuasicoherent (F : (Spec (CommRingCat.of k)).Modules) :
    F.IsQuasicoherent := by
  have tildeIso := (isIso_fromTildeΓ_iff_isLocalizing F).mpr (isLocalizing k F)
  exact (isQuasicoherent_iff_isIso_fromTildeΓ F).mpr tildeIso

/-- The global sections functor from `𝒪_{Spec k}`-modules to `k`-modules is an
equivalence. -/
instance isEquivalence_gamma :
    (moduleSpecΓFunctor (R := CommRingCat.of k)).IsEquivalence := by
  let Qc := SheafOfModules.isQuasicoherent (Spec (CommRingCat.of k)).ringCatSheaf
  have onQc : (Qc.ι ⋙ moduleSpecΓFunctor (R := CommRingCat.of k)).IsEquivalence :=
    (tildeEquiv (R := CommRingCat.of k)).isEquivalence_inverse
  have allQc : Qc.ι.EssSurj :=
    ⟨fun G => ⟨⟨G, isQuasicoherent k G⟩, ⟨Iso.refl _⟩⟩⟩
  have inclusion : Qc.ι.IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_left Qc.ι _

/-- The structure sheaf of `Spec k` as a module over itself. -/
noncomputable abbrev unitK :
    (Spec (CommRingCat.of k)).Modules :=
  SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf

/-- Sections of `F` correspond to elements of `F(⊤)`. -/
noncomputable def sectionsTopEquiv (F : (Spec (CommRingCat.of k)).Modules) :
    F.sections ≃ F.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun x := F.val.sectionsMk (fun V => F.val.map (homOfLE le_top).op x)
    (fun V W i => by rw [← PresheafOfModules.map_comp_apply]; rfl)
  left_inv s := Subtype.ext <| funext fun _ => PresheafOfModules.sections_property s _
  right_inv x := by
    change F.val.map (homOfLE le_top).op x = x
    rw [Subsingleton.elim (homOfLE le_top) (𝟙 _)]
    rw [op_id, F.val.map_id]
    rfl

/-- The bijection `Hom(𝒪, F) ≃ F(⊤)` sending a morphism to its value at `1`. -/
noncomputable def evalOne (F : (Spec (CommRingCat.of k)).Modules) :
    (unitK k ⟶ F) ≃ F.val.obj (op ⊤) :=
  F.unitHomEquiv.trans (sectionsTopEquiv k F)

theorem evalOne_comp {F G : (Spec (CommRingCat.of k)).Modules}
    (u : unitK k ⟶ F) (v : F ⟶ G) :
    evalOne k G (u ≫ v) = v.val.app (op ⊤) (evalOne k F u) :=
  rfl

/-- Global functions on `Spec k`, as a ring acting on every `F(⊤)`. -/
noncomputable abbrev ringTop : RingCat :=
  (Spec (CommRingCat.of k)).ringCatSheaf.obj.obj (op ⊤)

theorem evalOne_comp_unit {F : (Spec (CommRingCat.of k)).Modules}
    (s : unitK k ⟶ unitK k) (u : unitK k ⟶ F) :
    evalOne k F (s ≫ u) =
      (@id (ringTop k) (evalOne k _ s)) • evalOne k F u := by
  refine (evalOne_comp k s u).trans ?_
  -- Since `s(1) = s(1) * 1`, linearity of `u` applies.
  refine (congrArg (u.val.app (op ⊤))
    (mul_one (@id (ringTop k) (evalOne k _ s))).symm).trans ?_
  exact (u.val.app (op ⊤)).hom.map_smul _ _

theorem evalOne_add {F : (Spec (CommRingCat.of k)).Modules}
    (u v : unitK k ⟶ F) :
    evalOne k F (u + v) = evalOne k F u + evalOne k F v :=
  rfl

theorem evalOne_mul (s t : End (unitK k)) :
    evalOne k (unitK k) (t * s) =
      @id (ringTop k) (evalOne k (unitK k) s) *
        @id (ringTop k) (evalOne k (unitK k) t) := by
  rw [End.mul_def]; exact evalOne_comp_unit k s t

/-- The ring isomorphism `End(𝒪)ᵐᵒᵖ ≃ Γ(Spec k, ⊤)` given by evaluating at `1`. -/
noncomputable def endEquivTop :
    (End (unitK k))ᵐᵒᵖ ≃+* ringTop k where
  toFun s := @id (ringTop k) (evalOne k (unitK k) s.unop)
  invFun x := MulOpposite.op ((evalOne k (unitK k)).symm x)
  left_inv s := congrArg MulOpposite.op ((evalOne k (unitK k)).symm_apply_apply s.unop)
  right_inv x := (evalOne k (unitK k)).apply_symm_apply x
  map_mul' s t := evalOne_mul k s.unop t.unop
  map_add' s t := evalOne_add k s.unop t.unop

theorem endEquivTop_apply (s : (End (unitK k))ᵐᵒᵖ) :
    endEquivTop k s =
      @id (ringTop k) (evalOne k (unitK k) s.unop) :=
  rfl

/-- The ring of global functions on `Spec k` is `k` itself. -/
noncomputable def gammaEquiv :
    ringTop k ≃+* k :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv

/-- The ring isomorphism between `k` and `End(𝒪)ᵐᵒᵖ`. -/
noncomputable def ringEquivEnd :
    k ≃+* (End (unitK k))ᵐᵒᵖ :=
  endEquivTop k |>.trans (gammaEquiv k) |>.symm

theorem endEquivTop_ringEquivEnd (x : k) :
    endEquivTop k (ringEquivEnd k x) = (gammaEquiv k).symm x :=
  (endEquivTop k).apply_symm_apply ((gammaEquiv k).symm x)

/-- Restricting a global function from `⊤` to `⊤` changes nothing. -/
theorem presheaf_map_leTop (s : Γ(Spec (CommRingCat.of k), ⊤)) :
    (Spec (CommRingCat.of k)).presheaf.map
      (TopologicalSpace.Opens.leTop ⊤).op s = s := by
  rw [Subsingleton.elim (TopologicalSpace.Opens.leTop _) (𝟙 _)]
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

theorem evalOne_smul {F : (Spec (CommRingCat.of k)).Modules}
    (x : k) (u : unitK k ⟶ F) :
    evalOne k F ((ringEquivEnd k x).unop ≫ u) =
      (@id (ringTop k) ((gammaEquiv k).symm x)) • evalOne k F u := by
  rw [evalOne_comp_unit]
  congr 1
  exact (endEquivTop_apply k (ringEquivEnd k x)).symm.trans (endEquivTop_ringEquivEnd k x)

/-- The bijection `Hom(𝒪, F) ≃ Γ(F)` given by evaluation at `1` is `k`-linear. -/
noncomputable def homLinearEquiv (F : (Spec (CommRingCat.of k)).Modules) :
    (ModuleCat.restrictScalars
      (ringEquivEnd k).toRingHom).obj ((preadditiveCoyonedaObj (unitK k)).obj F) ≃ₗ[k]
        (moduleSpecΓFunctor (R := CommRingCat.of k)).obj F :=
  { evalOne k F with
    map_add' := evalOne_add k
    map_smul' := fun x u => by
      refine (evalOne_smul k x u).trans ?_
      rw [← presheaf_map_leTop k ((gammaEquiv k).symm x)]
      rfl }

/-- The functors `Hom(𝒪, -)` and `Γ` agree once scalars are restricted along
`k ≃ End(𝒪)ᵐᵒᵖ`. -/
noncomputable def homIsoGamma :
    preadditiveCoyonedaObj (unitK k) ⋙
        ModuleCat.restrictScalars (ringEquivEnd k).toRingHom ≅
      moduleSpecΓFunctor (R := CommRingCat.of k) :=
  NatIso.ofComponents (fun G => (homLinearEquiv k G).toModuleIso) (fun v => by
    ext u
    exact evalOne_comp k u v)

/-- `Hom(𝒪, -)` is an equivalence between `𝒪_{Spec k}`-modules and modules over
`End(𝒪)ᵐᵒᵖ`. -/
instance isEquivalence_hom :
    (preadditiveCoyonedaObj (unitK k)).IsEquivalence := by
  have composite : (preadditiveCoyonedaObj (unitK k) ⋙ ModuleCat.restrictScalars
      (ringEquivEnd k).toRingHom).IsEquivalence :=
    Functor.isEquivalence_of_iso <| Iso.symm (homIsoGamma k)
  have restriction : (ModuleCat.restrictScalars
      (ringEquivEnd k).toRingHom).IsEquivalence :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ringEquivEnd k)).isEquivalence_functor
  exact Functor.isEquivalence_of_comp_right
    (preadditiveCoyonedaObj (unitK k)) (ModuleCat.restrictScalars (ringEquivEnd k).toRingHom)

/-- Finiteness of a module over `B` can be tested over `k` when `k ≃ B` as
rings. -/
theorem finite_restrictScalars_iff
    {B : Type} [Ring B] (θ : k ≃+* B) (W : ModuleCat.{0} B) :
    Module.Finite k ((ModuleCat.restrictScalars θ.toRingHom).obj W) ↔
      Module.Finite B W := by
  constructor
  · rintro ⟨gens, hgens⟩
    refine ⟨⟨gens, eq_top_iff.2
      fun (x : (ModuleCat.restrictScalars θ.toRingHom).obj W) (_triv : _) => ?_⟩⟩
    clear _triv
    have hx : x ∈ Submodule.span k
        (gens : Set ((ModuleCat.restrictScalars θ.toRingHom).obj W)) :=
      hgens ▸ trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy => exact Submodule.smul_mem _ (θ c) hy
  · rintro ⟨gens, hgens⟩
    refine ⟨⟨gens, eq_top_iff.2 fun (x : W) (_triv : _) => ?_⟩⟩
    clear _triv
    have hx : x ∈ Submodule.span B (gens : Set W) := hgens ▸ trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul b y _ hy =>
      obtain ⟨c, rfl⟩ := θ.surjective b
      exact Submodule.smul_mem _ c hy

instance isNoetherianRing_end :
    IsNoetherianRing (End (unitK k))ᵐᵒᵖ := by
  have scalars := ringEquivEnd k
  exact isNoetherianRing_of_ringEquiv k scalars

/-- `Hom(𝒪, F)` is finitely presented over `End(𝒪)ᵐᵒᵖ` exactly when `Γ(F)` is
finite over `k`. -/
theorem finitePresentation_hom_iff (F : (Spec (CommRingCat.of k)).Modules) :
    Module.FinitePresentation (End (unitK k))ᵐᵒᵖ
        ((preadditiveCoyonedaObj (unitK k)).obj F) ↔
      Module.Finite k ((moduleSpecΓFunctor (R := CommRingCat.of k)).obj F) := by
  rw [Module.finitePresentation_iff_finite]
  refine (finite_restrictScalars_iff k (ringEquivEnd k)
    ((preadditiveCoyonedaObj (unitK k)).obj F)).symm.trans ?_
  constructor
  · intro _
    exact Module.Finite.equiv (homLinearEquiv k F)
  · intro _
    exact Module.Finite.equiv (homLinearEquiv k F).symm

/-- A module `F` with `Γ(F)` of finite dimension `n` is a copy of `𝒪ⁿ`, and so is
coherent. -/
theorem coherent_of_finite (F : (Spec (CommRingCat.of k)).Modules)
    (fin : Module.Finite k ((moduleSpecΓFunctor (R := CommRingCat.of k)).obj F)) :
    (Spec (CommRingCat.of k)).coherent F := by
  have counit : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of k) F) := by
    refine (isIso_fromTildeΓ_iff_isLocalizing F).mpr ?_
    exact isLocalizing k F
  let V := (moduleSpecΓFunctor (R := CommRingCat.of k)).obj F
  let b := Module.finBasis k V
  let counitIso := asIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of k) F)
  let toFree : F ≅ SheafOfModules.free (Fin (Module.finrank k V)) :=
    (show F ≅ (tilde.functor (CommRingCat.of k)).obj (ModuleCat.of k V) from
      counitIso.symm) ≪≫
      (tilde.functor (CommRingCat.of k)).mapIso b.repr.toModuleIso ≪≫
      tildeFinsupp _
  refine (SheafOfModules.isFinitePresentation _).prop_of_iso toFree.symm ?_
  exact Scheme.Modules.isFinitePresentation_free _

/-- If the whole space `V = ⊤` carries finitely many generating sections of `F`, then `F`
receives an epimorphism from a free module of finite rank. -/
theorem exists_epi_free_of_top
    {F : (Spec (CommRingCat.of k)).Modules}
    (V : (Spec (CommRingCat.of k)).Opens) (full : V = ⊤)
    (gen : (F.over V).GeneratingSections) [gen.IsFiniteType] :
    ∃ (I : Type) (_ : Finite I)
      (q : (SheafOfModules.free I : (Spec (CommRingCat.of k)).Modules) ⟶ F), Epi q := by
  subst full
  let S := Spec (CommRingCat.of k)
  let i := S.homOfLE (U := ⊤) (V := ⊤) le_rfl
  -- We carry modules over `⊤` to modules on `S` by functors that preserve colimits.
  have presI : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.restrictFunctor i) := inferInstance
  have presTop : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.restrictFunctor S.topIso.inv) := by infer_instance
  let T := (Scheme.Modules.overEquiv (⊤ : S.Opens)).functor ⋙ Scheme.Modules.restrictFunctor i
  let H := T ⋙ Scheme.Modules.restrictFunctor S.topIso.inv
  have presOver : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.overEquiv (⊤ : S.Opens)).functor := by infer_instance
  have presT : PreservesColimitsOfSize.{0, 0} T := inferInstance
  have presH : PreservesColimitsOfSize.{0, 0} H := inferInstance
  have presH' : PreservesColimitsOfSize.{0, 0} (D := SheafOfModules.{0} S.ringCatSheaf)
      (C := SheafOfModules.{0} (Sheaf.over S.ringCatSheaf ⊤)) H := presH
  -- Structure sheaves correspond under these functors.
  let oneT : SheafOfModules.unit _ ≅ T.obj (SheafOfModules.unit _) :=
    Scheme.Modules.restrictUnitIso _ |>.symm
  let oneH : SheafOfModules.unit _ ≅ H.obj (SheafOfModules.unit _) :=
    Iso.trans (Scheme.Modules.restrictUnitIso _).symm
      ((Scheme.Modules.restrictFunctor S.topIso.inv).mapIso oneT)
  -- Restricting to `⊤` and then transporting back gives the original module.
  let undoT : SheafOfModules.overFunctor S.ringCatSheaf _ ⋙ T ≅ Scheme.Modules.restrictFunctor
      (Scheme.Opens.ι ⊤) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Scheme.Modules.overFunctorEquiv _) _ ≪≫ (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr (by simp [i]))
  let undoH : SheafOfModules.overFunctor S.ringCatSheaf _ ⋙ H ≅ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight undoT _ ≪≫
      (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫ Scheme.Modules.restrictFunctorCongr
        S.toIso_inv_ι ≪≫ Scheme.Modules.restrictFunctorId
  let gen' :=
    @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ gen H presH oneH
  refine ⟨gen.I, inferInstance, gen'.π ≫ (undoH.app F).hom, ?_⟩
  exact @epi_comp _ _ _ _ _ gen'.π gen'.epi
    (undoH.app F).hom (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _))

/-- `Γ(F)` has finite dimension over `k` whenever `F` is coherent on `Spec k`. -/
theorem finite_of_coherent (F : (Spec (CommRingCat.of k)).Modules)
    (coh : (Spec (CommRingCat.of k)).coherent F) :
    Module.Finite k ((moduleSpecΓFunctor (R := CommRingCat.of k)).obj F) := by
  have fp : SheafOfModules.IsFinitePresentation
      (R := (Spec (CommRingCat.of k)).ringCatSheaf) F := coh
  obtain ⟨data, finData⟩ := fp.exists_quasicoherentData
  have finGen := fun a => (finData.isFinite_presentation a).isFiniteType_generators
  have cover := data.coversTop
  rw [Opens.coversTop_iff] at cover
  -- The space has one point, so a member of the cover containing it is the whole space.
  have pt : (default : Spec (CommRingCat.of k)) ∈
      (⊤ : (Spec (CommRingCat.of k)).Opens) := trivial
  rw [← cover] at pt
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp pt
  have full : data.X a = ⊤ := eq_top_iff.mpr fun x _ => Subsingleton.elim _ x ▸ ha
  obtain ⟨I, finI, q, epiQ⟩ := @exists_epi_free_of_top k _ F (data.X a) full
    (data.presentation a).generators (finGen a)
  -- Now `Γ(q)` is a surjection onto `Γ(F)` from a copy of `k^I`.
  let sectionsFree : ModuleCat.of k (I →₀ k) ≅
      (moduleSpecΓFunctor (R := CommRingCat.of k)).obj (SheafOfModules.free I) :=
    (tilde.toTildeΓNatIso (R := CommRingCat.of k)).app (ModuleCat.of k (I →₀ k)) ≪≫
      (moduleSpecΓFunctor (R := CommRingCat.of k)).mapIso (tildeFinsupp I)
  have finFree : Module.Finite k ((moduleSpecΓFunctor (R := CommRingCat.of k)).obj
      (SheafOfModules.free I : (Spec (CommRingCat.of k)).Modules)) :=
    Module.Finite.equiv sectionsFree.toLinearEquiv
  have leftAdj : (moduleSpecΓFunctor (R := CommRingCat.of k)).IsLeftAdjoint :=
    (moduleSpecΓFunctor (R := CommRingCat.of k)).asEquivalence.toAdjunction.isLeftAdjoint
  have epiΓ : Epi ((moduleSpecΓFunctor (R := CommRingCat.of k)).map q) :=
    @Functor.map_epi _ _ _ _ (moduleSpecΓFunctor (R := CommRingCat.of k))
      (Functor.preservesEpimorphisms_of_isLeftAdjoint _) _ _ q epiQ
  exact Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective _).mp epiΓ)

/-- `F` is coherent exactly when `Hom(𝒪, F)` is finitely presented over `End(𝒪)ᵐᵒᵖ`. -/
theorem coherent_iff (F : (Spec (CommRingCat.of k)).Modules) :
    (Spec (CommRingCat.of k)).coherent F ↔
      Module.FinitePresentation (End (unitK k))ᵐᵒᵖ
        ((preadditiveCoyonedaObj (unitK k)).obj F) := by
  refine Iff.trans ?_ (finitePresentation_hom_iff k F).symm
  exact ⟨finite_of_coherent k F, coherent_of_finite k F⟩

/-- The functor `Hom(𝒪, -)` from `𝒪_{Spec k}`-modules to `End(𝒪)ᵐᵒᵖ`-modules. -/
noncomputable abbrev homF :
    (Spec (CommRingCat.of k)).Modules ⥤ ModuleCat.{0} (End (unitK k))ᵐᵒᵖ :=
  preadditiveCoyonedaObj (unitK k)

theorem inverts_homComplex :
    (HomologicalComplex.quasiIso (Spec (CommRingCat.of k)).Modules
      (ComplexShape.up ℤ)).IsInvertedBy (Scheme.Modules.homComplex (unitK k)) :=
  ((homF k).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
    (ComplexShape.up ℤ)).inverts DerivedCategory.Q

/-- Since `Hom(𝒪, -)` is exact on `Spec k`, its right derived functor `RHom(𝒪, -)` exists. -/
instance hasRightDerivedFunctor_homComplex : (Scheme.Modules.homComplex
    (unitK k)).HasRightDerivedFunctor (HomologicalComplex.quasiIso
      (Spec (CommRingCat.of k)).Modules (ComplexShape.up ℤ)) := by
  have pointwise :=
    Functor.hasPointwiseRightDerivedFunctor_of_inverts _ (inverts_homComplex k)
  infer_instance

/-- The derived functor `RHom(𝒪, -)` agrees with the termwise extension of the exact functor
`Hom(𝒪, -)` to derived categories. -/
noncomputable def rHomIso :
    Scheme.Modules.rHom (unitK k) ≅ (homF k).mapDerivedCategory := by
  have ofExact := Functor.isRightDerivedFunctor_of_inverts (HomologicalComplex.quasiIso
    (Spec (CommRingCat.of k)).Modules (ComplexShape.up ℤ)) (homF k).mapDerivedCategory
      (homF k).mapDerivedCategoryFactors
  have ofRHom : (Scheme.Modules.rHom (unitK k)).IsRightDerivedFunctor
      ((Scheme.Modules.homComplex (unitK k)).totalRightDerivedUnit
        DerivedCategory.Q (HomologicalComplex.quasiIso
          (Spec (CommRingCat.of k)).Modules (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso
        (Spec (CommRingCat.of k)).Modules (ComplexShape.up ℤ)) := by
    unfold Scheme.Modules.rHom
    infer_instance
  refine Functor.rightDerivedUnique _ _
    ((Scheme.Modules.homComplex (unitK k)).totalRightDerivedUnit
      DerivedCategory.Q (HomologicalComplex.quasiIso
        (Spec (CommRingCat.of k)).Modules (ComplexShape.up ℤ)))
    (homF k).mapDerivedCategoryFactors.inv (HomologicalComplex.quasiIso
      (Spec (CommRingCat.of k)).Modules (ComplexShape.up ℤ))

/-- The functor that `Hom(𝒪, -)` induces on derived categories is an equivalence, because
`Hom(𝒪, -)` is itself an exact equivalence. -/
instance isEquivalence_mapDerivedCategory :
    (homF k).mapDerivedCategory.IsEquivalence := by
  let Φ := (homF k).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  have onComplexes : Φ.functor.IsEquivalence :=
    ((homF k).asEquivalence.mapHomologicalComplex
      (ComplexShape.up ℤ)).isEquivalence_functor
  have induced : Φ.IsInduced := by
    refine ⟨?_⟩
    ext K L f
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (homF k)
  have localized : Φ.IsLocalizedEquivalence := Φ.isLocalizedEquivalence_of_isInduced
  have square : CatCommSq Φ.functor DerivedCategory.Q DerivedCategory.Q
      (homF k).mapDerivedCategory := ⟨(homF k).mapDerivedCategoryFactors |>.symm⟩
  exact Φ.isEquivalence DerivedCategory.Q DerivedCategory.Q _

/-- Taking cohomology commutes with `Hom(𝒪, -)`, that is
`H^i RHom(𝒪, E) ≅ Hom(𝒪, H^i E)`. -/
noncomputable def homologyIso
    (E : DerivedCategory (Spec (CommRingCat.of k)).Modules) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj ((Scheme.Modules.rHom (unitK k)).obj E) ≅
      (homF k).obj ((DerivedCategory.homologyFunctor _ i).obj E) :=
  let P := DerivedCategory.Q.objPreimage E
  let r : DerivedCategory.Q.obj P ≅ E := DerivedCategory.Q.objObjPreimageIso E
  (DerivedCategory.homologyFunctor _ i).mapIso ((rHomIso k).app E ≪≫
    (homF k).mapDerivedCategory.mapIso r.symm ≪≫ (homF k).mapDerivedCategoryFactors.app P) ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _ ≪≫ (P.sc i).mapHomologyIso (homF k) ≪≫
    (homF k).mapIso (((DerivedCategory.homologyFunctorFactors _ i).app P).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso r)

theorem isZero_of_isZero_homF (F : (Spec (CommRingCat.of k)).Modules)
    (zero : IsZero ((homF k).obj F)) :
    IsZero F := by
  have back := (homF k).asEquivalence.inverse.map_isZero zero
  exact IsZero.of_iso back ((homF k).asEquivalence.unitIso.app F)

/-- Over a noetherian ring, a module isomorphic to a finitely presented one is finitely
presented. -/
theorem finitePresentation_of_iso {B : Type} [Ring B] [IsNoetherianRing B]
    {X Y : ModuleCat.{0} B} (f : X ≅ Y) (fp : Module.FinitePresentation B X) :
    Module.FinitePresentation B Y := by
  have finX : Module.Finite B X := by
    rwa [Module.finitePresentation_iff_finite] at fp
  rw [Module.finitePresentation_iff_finite]
  exact Module.Finite.equiv f.toLinearEquiv

/-- The structure sheaf of `Spec k` is a tilting generator of `D^b(Coh(Spec k))`. -/
theorem isTiltingGenerator_unitK :
    (unitK k).IsTiltingGenerator where
  coherent := (SheafOfModules.isFinitePresentation _).prop_of_iso (coproductUniqueIso
    (fun _ : PUnit.{1} => SheafOfModules.unit _)) (Scheme.Modules.isFinitePresentation_free
      PUnit.{1})
  mapsTo E hE := by
    obtain ⟨⟨⟨lo, hlo⟩, ⟨up, hup⟩⟩, coh⟩ := hE
    have vanish (i : ℤ) (zero : IsZero ((DerivedCategory.homologyFunctor _ i).obj E)) :
        IsZero ((DerivedCategory.homologyFunctor _ i).obj
          ((Scheme.Modules.rHom (unitK k)).obj E)) :=
      ((homF k).map_isZero zero).of_iso (homologyIso k E i)
    refine ⟨⟨⟨lo, ?_⟩, ⟨up, ?_⟩⟩, fun i => ?_⟩
    · exact (((Scheme.Modules.rHom (unitK k)).obj E).isGE_iff lo).mpr fun i out =>
        vanish i ((E.isGE_iff lo).mp hlo i out)
    · exact (((Scheme.Modules.rHom (unitK k)).obj E).isLE_iff up).mpr fun i out =>
        vanish i ((E.isLE_iff up).mp hup i out)
    · exact finitePresentation_of_iso (homologyIso k E i).symm
        ((coherent_iff k _).mp (coh i))
  full := by
    have rFull := Functor.Full.of_iso (rHomIso k).symm
    infer_instance
  faithful := by
    have rFaithful := Functor.Faithful.of_iso (rHomIso k).symm
    infer_instance
  essSurj L hL := by
    have rEssSurj := Functor.essSurj_of_iso (rHomIso k).symm
    obtain ⟨⟨⟨lo, hlo⟩, ⟨up, hup⟩⟩, fp⟩ := hL
    let E := (Scheme.Modules.rHom (unitK k)).objPreimage L
    let image := (Scheme.Modules.rHom (unitK k)).objObjPreimageIso L
    -- Cohomology of `L` is `Hom(𝒪, -)` of that of `E`, which bounds `E` and makes it coherent.
    let compare (i : ℤ) : (homF k).obj ((DerivedCategory.homologyFunctor _ i).obj E) ≅
        (DerivedCategory.homologyFunctor _ i).obj L :=
      (homologyIso k E i).symm ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso image
    have vanish (i : ℤ) (zero : IsZero ((DerivedCategory.homologyFunctor _ i).obj L)) :
        IsZero ((DerivedCategory.homologyFunctor _ i).obj E) :=
      isZero_of_isZero_homF k _ (zero.of_iso (compare i))
    refine ⟨E, ⟨⟨⟨lo, ?_⟩, ⟨up, ?_⟩⟩, fun i => ?_⟩, ⟨image⟩⟩
    · exact (E.isGE_iff lo).mpr fun i out => vanish i ((L.isGE_iff lo).mp hlo i out)
    · exact (E.isLE_iff up).mpr fun i out => vanish i ((L.isLE_iff up).mp hup i out)
    · exact (coherent_iff k _).mpr (finitePresentation_of_iso (compare i).symm (fp i))

/-- `IsTiltingGenerator` has a model: on `Spec ℚ` the structure sheaf `𝒪` is a tilting generator
of `D^b(Coh(Spec ℚ))`, and `RHom(𝒪, -) = RΓ` identifies this category with `D^b(mod ℚ)`. It is the
case of the affine base `X = Spec k` in Bezrukavnikov–Mirković, *Representations of semisimple Lie
algebras in prime characteristic and the noncommutative Springer resolution*, §1.4.2. -/
theorem isTiltingGenerator_unitSpecRat :
    (unitK ℚ).IsTiltingGenerator := isTiltingGenerator_unitK ℚ

end RT.Witnesses.RepresentationTheory.Springer.Exotic.TiltingGenerator
