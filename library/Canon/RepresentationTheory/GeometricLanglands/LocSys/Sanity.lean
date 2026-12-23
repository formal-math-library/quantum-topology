import Canon.RepresentationTheory.GeometricLanglands.LocSys
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Module

universe v u

open CategoryTheory Limits MonoidalCategory Opposite ChangeOfRings

noncomputable section

namespace CategoryTheory.Limits.CategoricalPullback

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D] {F : A ⥤ B}
  {G : C ⥤ B} {E : B ⥤ D} {H : C ⥤ D}

/-- Postcomposing the cospan `F, G` with `E : B ⥤ D` (and `G ⋙ E ≅ H`) compares
`A ×_B C` with `A ×_D C`, `(a, c, φ) ↦ (a, c, E φ)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def postcomp (e : G ⋙ E ≅ H) : CategoricalPullback F G ⥤ CategoricalPullback (F ⋙ E) H where
  obj x := ⟨x.fst, x.snd, E.mapIso x.iso ≪≫ e.app x.snd⟩
  map {x y} g := ⟨g.fst, g.snd, by
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, g.w, Functor.map_comp_assoc]
    exact congrArg _ (e.hom.naturality g.snd)⟩

/-- The comparison `A ×_B C ⥤ A ×_D C` is faithful.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem postcomp_faithful (e : G ⋙ E ≅ H) : (postcomp (F := F) e).Faithful where
  map_injective {_ _ _ _} h := by
    have h₁ := congrArg Hom.fst h
    have h₂ := congrArg Hom.snd h
    exact hom_ext h₁ h₂

/-- For `E` fully faithful the comparison `A ×_B C ⥤ A ×_D C` is full.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem postcomp_full (hE : E.FullyFaithful) (e : G ⋙ E ≅ H) : (postcomp (F := F) e).Full where
  map_surjective {x y} g := ⟨⟨g.fst, g.snd, hE.map_injective (by
    have := g.w
    rw [← cancel_mono (e.hom.app y.snd)]
    simp only [postcomp, Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Category.assoc, Functor.map_comp] at this ⊢
    rw [this]
    exact congrArg _ (e.hom.naturality g.snd).symm)⟩, rfl⟩

/-- For `E` fully faithful the comparison `A ×_B C ⥤ A ×_D C` is essentially
surjective.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem postcomp_essSurj (hE : E.FullyFaithful) (e : G ⋙ E ≅ H) :
    (postcomp (F := F) e).EssSurj where
  mem_essImage y := ⟨⟨y.fst, y.snd, hE.preimageIso (y.iso ≪≫ e.symm.app y.snd)⟩,
    ⟨mkIso (Iso.refl _) (Iso.refl _) (by
      simp only [postcomp, Functor.comp_obj, Iso.refl_hom, Functor.comp_map, Functor.map_id,
        Category.id_comp, Iso.trans_hom, Functor.mapIso_hom, Functor.FullyFaithful.preimageIso_hom,
        Iso.app_hom, Iso.symm_hom, Functor.FullyFaithful.map_preimage, Category.assoc,
        Iso.inv_hom_id_app, Category.comp_id])⟩⟩

end CategoryTheory.Limits.CategoricalPullback

namespace AlgebraicGeometry

attribute [local instance] Over.grpObjMkPullbackSnd

variable {X S G : Scheme.{u}} (p : X ⟶ S) (f : G ⟶ S) [GrpObj (Over.mk f)]

/-- The restriction `Bun_G(X) → Bun_G(X)` to the whole curve, `U = X`, `j = 𝟙`, with
comparison maps `ι = 𝟙` (natural since the functor is the identity).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def BunGRestriction.self : BunGRestriction p (𝟙 X) p f (Category.id_comp p) where
  functor := 𝟭 _
  overBase := Iso.refl _
  ι _ := 𝟙 _
  ι_w _ := by simp only [Functor.id_obj, Category.comp_id, Category.id_comp]
  isPullback a := by
    convert IsPullback.id_horiz a.torsor.proj.left using 1
    all_goals first | rfl | exact pullback.map_id (f := a.base.hom) (g := p)
  smul_ι _ := by simp only [Functor.id_obj, pullback.map_id, Category.id_comp, Category.comp_id]
  ι_naturality _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Degenerate: the restriction `Bun_G(X) → Bun_G(U)` at `X = S = G = Spec ℤ` (the trivial group
over the base, `U = X`, `j = 𝟙`): the identity functor, with comparison maps `ι = 𝟙`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def bunGRestriction_degenerate :
    letI : GrpObj (Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))) :=
      inferInstanceAs (GrpObj (𝟙_ (Over (Spec (CommRingCat.of ℤ)))))
    BunGRestriction (𝟙 (Spec (CommRingCat.of ℤ))) (𝟙 _) (𝟙 _) (𝟙 (Spec (CommRingCat.of ℤ)))
      (Category.id_comp _) :=
  letI : GrpObj (Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))) :=
    inferInstanceAs (GrpObj (𝟙_ (Over (Spec (CommRingCat.of ℤ)))))
  BunGRestriction.self _ _

/-- Degenerate: for `U = X`, `LocSys_G(X; X) ≃ LocSys_G(X)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem locSysOverOpen_self {L : Type*} [Category L] (forget : L ⥤ BunG p f) :
    Nonempty (LocSysOverOpen p (𝟙 X) p f forget (BunGRestriction.self p f) ≌ L) :=
  ⟨CategoryTheory.Equivalence.mk (CategoricalPullback.π₁ _ _)
    { obj l := ⟨l, forget.obj l, Iso.refl _⟩
      map g := ⟨g, forget.map g, by
        simp only [BunGRestriction.self, Iso.refl_hom, Functor.id_map, Category.comp_id,
          Category.id_comp]⟩ }
    (NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) x.iso.symm
      (by
        show forget.map (𝟙 x.fst) ≫ 𝟙 (forget.obj x.fst) = x.iso.hom ≫ x.iso.inv
        rw [Category.comp_id, Iso.hom_inv_id]
        exact forget.map_id _))
      (fun g => by ext; exacts [(Category.comp_id _).trans (Category.id_comp _).symm, g.w']))
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun g => (Category.comp_id g).trans (Category.id_comp g).symm))⟩

variable {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (pU : U ⟶ S) (hj : j ≫ p = pU)

/-- Characterisation: `LocSys_G(X; U)` sits in a 2-commutative square over `Bun_G(U)`, with a
projection to `LocSys_G(U)` and one to `Bun_G(X)` (the bundle on all of `X`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem locSysOverOpen_square {L : Type*} [Category L] (forget : L ⥤ BunG pU f)
    (res : BunGRestriction p j pU f hj) :
    ∃ (π₁ : LocSysOverOpen p j pU f forget res ⥤ L)
      (π₂ : LocSysOverOpen p j pU f forget res ⥤ BunG p f),
      Nonempty (π₁ ⋙ forget ≅ π₂ ⋙ res.functor) :=
  ⟨CategoricalPullback.π₁ _ _, CategoricalPullback.π₂ _ _,
    ⟨NatIso.ofComponents (fun x => x.iso) (fun g => g.w)⟩⟩

/-- Non-instance: with no local systems on `U`, there are none defined over `U`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem locSysOverOpen_isEmpty {L : Type*} [Category L] [IsEmpty L] (forget : L ⥤ BunG pU f)
    (res : BunGRestriction p j pU f hj) : IsEmpty (LocSysOverOpen p j pU f forget res) :=
  ⟨fun x => IsEmpty.false x.fst⟩

section EmptyOpen

variable {Z : Scheme.{u}} [IsEmpty Z]

/-- An object over the empty scheme has empty total space.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem Over.isEmpty_left_of_isEmpty (A : Over Z) : IsEmpty A.left :=
  ⟨fun x => isEmptyElim (A.hom x)⟩

attribute [local instance] Over.isEmpty_left_of_isEmpty

/-- Over the empty scheme there is at most one morphism between two objects.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem Over.subsingleton_hom_of_isEmpty (A B : Over Z) : Subsingleton (A ⟶ B) :=
  ⟨fun _ _ => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩

attribute [local instance] Over.subsingleton_hom_of_isEmpty

/-- The morphism between two objects over the empty scheme (out of the empty scheme).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def Over.homOfIsEmpty (A B : Over Z) : A ⟶ B :=
  Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)

/-- Every morphism over the empty scheme is an isomorphism.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem Over.isIso_of_isEmpty {A B : Over Z} (g : A ⟶ B) : IsIso g :=
  ⟨Over.homOfIsEmpty B A, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

attribute [local instance] Over.isIso_of_isEmpty

/-- A commutative square of schemes whose top-left and bottom-left corners are empty is
cartesian.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem isPullback_of_isEmpty {P Y₁ Y₂ W : Scheme.{u}} {fst : P ⟶ Y₁} {snd : P ⟶ Y₂}
    {g₁ : Y₁ ⟶ W} {g₂ : Y₂ ⟶ W} [IsEmpty P] [IsEmpty Y₂] (w : fst ≫ g₁ = snd ≫ g₂) :
    IsPullback fst snd g₁ g₂ :=
  haveI : ∀ s : PullbackCone g₁ g₂, IsEmpty s.pt := fun s => ⟨fun x => isEmptyElim (s.snd x)⟩
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk w (fun _s => isInitialOfIsEmpty.to _)
    (fun _ => isInitialOfIsEmpty.hom_ext _ _) (fun _ => isInitialOfIsEmpty.hom_ext _ _)
    (fun _ _ _ _ => isInitialOfIsEmpty.hom_ext _ _))

/-- The (empty) torsor over an object `Y` over the empty scheme: `P = Y`, `π = 𝟙`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def Scheme.Torsor.ofIsEmpty (𝒢 : Over Z) [GrpObj 𝒢] (Y : Over Z) : Scheme.Torsor 𝒢 Y where
  tot := Y
  modObj := { smul := Over.homOfIsEmpty _ _, one_smul := by subsingleton,
              mul_smul := by subsingleton }
  proj := 𝟙 Y
  smul_proj := Subsingleton.elim _ _
  isIso_act := inferInstance
  flat := by rw [Over.id_left]; infer_instance
  surjective := by rw [Over.id_left]; infer_instance
  locallyOfFinitePresentation := by rw [Over.id_left]; infer_instance

/-- Degenerate: the restriction `Bun_G(X) → Bun_G(∅)` along the empty open `j : ∅ ⟶ X`,
`(T, P) ↦ (T, ∅)`: every torsor over `∅ ×_S T` is empty, and `ι` (with its naturality) is the map
out of the empty scheme.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def BunGRestriction.empty :
    BunGRestriction p (Scheme.emptyTo X) (Scheme.emptyTo S) f (Scheme.empty_ext _ _) where
  functor :=
    { obj a := ⟨a.base, Scheme.Torsor.ofIsEmpty _ _⟩
      map g :=
        { base := g.base, tot := Over.homOfIsEmpty _ _, isModHom := ⟨Subsingleton.elim _ _⟩
          isPullback := IsPullback.of_vert_isIso ⟨Subsingleton.elim _ _⟩ }
      map_id _ := Bun.Hom.ext rfl (Subsingleton.elim _ _)
      map_comp _ _ := Bun.Hom.ext rfl (Subsingleton.elim _ _) }
  overBase := Iso.refl _
  ι _ := isInitialOfIsEmpty.to _
  ι_w _ := isInitialOfIsEmpty.hom_ext _ _
  isPullback _ := isPullback_of_isEmpty (isInitialOfIsEmpty.hom_ext _ _)
  smul_ι _ := isInitialOfIsEmpty.hom_ext _ _
  ι_naturality _ := isInitialOfIsEmpty.hom_ext _ _

/-- `Bun.toBase : Bun_G(∅) ⥤ Sch/S` is faithful.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem bunG_empty_toBase_faithful :
    (Bun.toBase : BunG (Scheme.emptyTo S) f ⥤ Over S).Faithful where
  map_injective {_ _ _ _} h := Bun.Hom.ext h (Subsingleton.elim _ _)

/-- `Bun.toBase : Bun_G(∅) ⥤ Sch/S` is full.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem bunG_empty_toBase_full : (Bun.toBase : BunG (Scheme.emptyTo S) f ⥤ Over S).Full where
  map_surjective g :=
    ⟨{ base := g, tot := Over.homOfIsEmpty _ _, isModHom := ⟨Subsingleton.elim _ _⟩
       isPullback := IsPullback.of_vert_isIso ⟨Subsingleton.elim _ _⟩ }, rfl⟩

attribute [local instance] bunG_empty_toBase_faithful bunG_empty_toBase_full

/-- `Bun_G(∅) ≌ Sch/S` via `Bun.toBase`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem bunG_empty_toBase_isEquivalence :
    (Bun.toBase : BunG (Scheme.emptyTo S) f ⥤ Over S).IsEquivalence where
  essSurj := ⟨fun T => ⟨⟨T, Scheme.Torsor.ofIsEmpty _ _⟩, ⟨Iso.refl _⟩⟩⟩

/-- Degenerate: for the empty open `j : ∅ ⟶ X`, where `Bun_G(∅) ≌ Sch/S` via `Bun.toBase`,
`LocSys_G(X; ∅)` is the 2-fibre product of `LocSys_G(∅) → Sch/S` and `Bun_G(X) → Sch/S`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem locSysOverOpen_empty {L : Type*} [Category L] (forget : L ⥤ BunG (Scheme.emptyTo S) f) :
    Nonempty (LocSysOverOpen p (Scheme.emptyTo X) (Scheme.emptyTo S) f forget
        (BunGRestriction.empty p f) ≌
      CategoricalPullback (forget ⋙ Bun.toBase) (Bun.toBase : BunG p f ⥤ Over S)) :=
  have := CategoricalPullback.postcomp_faithful (F := forget) (BunGRestriction.empty p f).overBase
  have := CategoricalPullback.postcomp_full (F := forget)
    (Functor.FullyFaithful.ofFullyFaithful Bun.toBase) (BunGRestriction.empty p f).overBase
  have := CategoricalPullback.postcomp_essSurj (F := forget)
    (Functor.FullyFaithful.ofFullyFaithful Bun.toBase) (BunGRestriction.empty p f).overBase
  have : (CategoricalPullback.postcomp (F := forget)
    (BunGRestriction.empty p f).overBase).IsEquivalence := { }
  ⟨(CategoricalPullback.postcomp (F := forget) (BunGRestriction.empty p f).overBase).asEquivalence⟩

end EmptyOpen

end AlgebraicGeometry

namespace CategoryTheory.OpenRestriction

section General

variable {QC QC' : Type*} [Category QC] [Category QC'] [MonoidalCategory QC]
  [MonoidalCategory QC'] (ρ : OpenRestriction QC QC')

/-- Characterisation: restricting the extension `ȷ_*M` of a sheaf `M` on the open gives back `M`.
See more: glc-i-construction-functor, §6.3.3, unnumbered.
Catalogue: rt-con-restriction-e-xi-irreducible-locus. -/
theorem restrict_push (M : QC') : Nonempty (ρ.restrict (ρ.push.obj M) ≅ M) := by
  have e := asIso (ρ.adj.counit.app M)
  exact ⟨e⟩

/-- Characterisation: the restriction of the structure sheaf is the structure sheaf.
See more: glc-i-construction-functor, §6.3.3, unnumbered.
Catalogue: rt-con-restriction-e-xi-irreducible-locus. -/
theorem restrict_unit : Nonempty (ρ.restrict (𝟙_ QC) ≅ 𝟙_ QC') :=
  ⟨(Functor.Monoidal.εIso ρ.pull).symm⟩

/-- Characterisation: the restriction of the unit algebra `𝒪` is the unit algebra.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
theorem restrictMon_trivial : Nonempty ((ρ.restrictMon (Mon.trivial QC)).X ≅ 𝟙_ QC') :=
  ⟨(Functor.Monoidal.εIso ρ.pull).symm⟩

end General

/-- Restriction to the whole space, `ȷ = 𝟙`.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
def self (C : Type*) [Category C] [MonoidalCategory C] : OpenRestriction C C where
  pull := 𝟭 C
  push := 𝟭 C
  adj := Adjunction.id

/-- Restriction of scalars along a localisation `R → S⁻¹R` is full (an `R`-linear map of
`S⁻¹R`-modules is `S⁻¹R`-linear), i.e. `ȷ_*` is fully faithful for the open `Spec S⁻¹R`.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
theorem restrictScalars_full {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (S : Submonoid R) [IsLocalization S A] :
    (ModuleCat.restrictScalars.{0} (algebraMap R A)).Full where
  map_surjective {M N} g := by
    let _ : Module R M := Module.compHom M (algebraMap R A)
    let _ : Module R N := Module.compHom N (algebraMap R A)
    have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let g' : M →ₗ[R] N := g.hom
    exact ⟨ModuleCat.ofHom (g'.extendScalarsOfIsLocalization S A), rfl⟩

/-- Extension of scalars along `φ : R → A` preserves monomorphisms when `A` is flat over
`R` (`ȷ^*` is exact for a flat `ȷ : Spec A → Spec R`).
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
theorem extendScalars_preservesMonomorphisms {R A : Type} [CommRing R] [CommRing A]
    (φ : R →+* A) [Module.Flat R ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A A))] :
    (ModuleCat.extendScalars φ : ModuleCat.{0} R ⥤ ModuleCat.{0} A).PreservesMonomorphisms where
  preserves {M N} g hg := by
    rw [ModuleCat.mono_iff_injective] at hg ⊢
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (M := (ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)) g.hom hg

/-- An `R`-algebra `A` flat over `R` is flat as the `R`-module `(restrictScalars φ) A`.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
theorem flat_restrictScalars_algebraMap {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (h : Module.Flat R A) :
    Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) :=
  Module.Flat.of_linearEquiv (M := A)
    { toFun := fun x => x, invFun := fun x => x, map_add' := fun _ _ => rfl,
      map_smul' := by
        intro r x
        exact (Algebra.smul_def (A := A) r x).symm,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Restriction of quasi-coherent sheaves along the basic open `D(2) ↪ Spec ℤ`, i.e.
`ȷ^* = ℤ[1/2] ⊗_ℤ - : Mod_ℤ ⥤ Mod_{ℤ[1/2]}` (monoidal) with the fully faithful right adjoint
`ȷ_*`, restriction of scalars; `ȷ^*` is exact since `ℤ[1/2]` is flat. The open is proper:
`ȷ^*(ℤ/2) = 0`
(`RT.Witnesses.RepresentationTheory.GeometricLanglands.LocSys.restrict_zmod_two`).
See more: glc-v-multiplicity-one, §1.3.4, unnumbered (restriction to an open, `ȷ^* ȷ_* ≅ 𝟭`).
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
def awayTwo : OpenRestriction (ModuleCat.{0} ℤ) (ModuleCat.{0} (Localization.Away (2 : ℤ))) where
  pull := ModuleCat.extendScalars (algebraMap ℤ (Localization.Away (2 : ℤ)))
  push := ModuleCat.restrictScalars (algebraMap ℤ (Localization.Away (2 : ℤ)))
  adj := ModuleCat.extendRestrictScalarsAdj _
  preservesMono :=
    haveI := flat_restrictScalars_algebraMap
      (IsLocalization.flat (Localization.Away (2 : ℤ)) (Submonoid.powers (2 : ℤ)))
    extendScalars_preservesMonomorphisms (algebraMap ℤ (Localization.Away (2 : ℤ)))
  full := restrictScalars_full (Submonoid.powers 2)

/-- Non-instance: the closed immersion `Spec 𝔽₂ ↪ Spec ℤ` is not an `OpenRestriction`. Its data
(`ȷ^* = 𝔽₂ ⊗_ℤ -`, `ȷ_*` restriction of scalars, full since `ℤ → 𝔽₂` is surjective) fails the
flatness field: `𝔽₂ ⊗ -` sends the mono `2 : ℤ → ℤ` to the zero map on `𝔽₂ ⊗ ℤ ≅ 𝔽₂ ≠ 0`.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
theorem not_exists_pull_zmod_two :
    ¬ ∃ ρ : OpenRestriction (ModuleCat.{0} ℤ) (ModuleCat.{0} (ZMod 2)),
      ρ.pull = ModuleCat.extendScalars (algebraMap ℤ (ZMod 2)) := by
  rintro ⟨ρ, hρ⟩
  have h := ρ.preservesMono
  rw [hρ] at h
  let two : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  have hm : Mono two := (ModuleCat.mono_iff_injective _).2 fun x y hxy =>
    mul_left_cancel₀ two_ne_zero (by
      simpa only [two, ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul] using hxy)
  have hi := (ModuleCat.mono_iff_injective _).1 (h.preserves two)
  let M2 :=
    (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  let one : M2 := (1 : ZMod 2)
  have key : (ModuleCat.extendScalars (algebraMap ℤ (ZMod 2))).map two (one ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
    change one ⊗ₜ[ℤ] ((1 : ℤ) + 1) = 0
    rw [TensorProduct.tmul_add, ← TensorProduct.add_tmul,
      show one + one = 0 from (by decide : (1 + 1 : ZMod 2) = 0), TensorProduct.zero_tmul]
  have h1 : one ⊗ₜ[ℤ] (1 : ℤ) = (0 : TensorProduct ℤ M2 ℤ) := hi (key.trans (map_zero _).symm)
  have h2 := congrArg (TensorProduct.rid ℤ M2) h1
  rw [TensorProduct.rid_tmul, map_zero] at h2
  exact (by decide : (1 : ZMod 2) ≠ 0) h2

/-- Degenerate: restricting the algebra `ℤ/2` (an algebra object of `Type`) to the whole space
leaves its underlying object, with two elements.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
theorem restrictMon_self_card :
    Nat.card ((self (Type)).restrictMon
      (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Multiplicative (Fin 2))))).X = 2 := by
  change Nat.card (Multiplicative (Fin 2)) = 2
  rw [Nat.card_congr Multiplicative.toAdd]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

end CategoryTheory.OpenRestriction

namespace CategoryTheory.MonoidalCategory

section General

variable {QC A : Type*} [Category.{v} QC] [Category.{v} A] [MonoidalCategory QC]
  [MonoidalLeftAction QC A]

/-- Characterisation: global sections of the enriched `Hom(F, G)` are `Hom(F, G)`:
`Hom(𝒪, Hom(F, G)) ≃ Hom(𝒪 ⋆ F, G) ≃ Hom(F, G)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.8, p. 277, unnumbered.
Catalogue: rt-con-quasi-coherent-enrichment-hom-via-spectral-action. -/
theorem actionInternalHom_unit_equiv (F G : A) [(actionHomFunctor QC F G).IsRepresentable] :
    Nonempty ((𝟙_ QC ⟶ actionInternalHom QC F G) ≃ (F ⟶ G)) :=
  ⟨((actionHomFunctor QC F G).reprW.app (op (𝟙_ QC))).toEquiv.trans
    ((MonoidalLeftActionStruct.actionUnitIso (C := QC) F).homCongr (Iso.refl G))⟩

end General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C]

/-- For the action of a braided closed monoidal category on itself, the internal Hom
`ihom F G` represents `Q ↦ Hom(Q ⊗ F, G)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.8, p. 277, unnumbered.
Catalogue: rt-con-quasi-coherent-enrichment-hom-via-spectral-action. -/
def ihomRepresentableBy (F G : C) :
    (actionHomFunctor C F G).RepresentableBy ((ihom F).obj G) where
  homEquiv {Q} := ((ihom.adjunction F).homEquiv Q G).symm.trans
    ((β_ Q F).symm.homCongr (Iso.refl G))
  homEquiv_comp {Q Q'} g h := by
    change (β_ Q F).hom ≫ ((ihom.adjunction F).homEquiv Q G).symm (g ≫ h) ≫ 𝟙 G =
      g ▷ F ≫ (β_ Q' F).hom ≫ ((ihom.adjunction F).homEquiv Q' G).symm h ≫ 𝟙 G
    rw [Adjunction.homEquiv_naturality_left_symm, BraidedCategory.braiding_naturality_left_assoc]
    simp only [curriedTensor_obj_obj, curriedTensor_obj_map, Category.comp_id]

/-- Agreement: for a braided closed monoidal category acting on itself, the enriched Hom is
Mathlib's internal Hom `ihom F G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.8, p. 277, unnumbered.
Catalogue: rt-con-quasi-coherent-enrichment-hom-via-spectral-action. -/
theorem actionInternalHom_self (F G : C) [(actionHomFunctor C F G).IsRepresentable] :
    Nonempty (actionInternalHom C F G ≅ (ihom F).obj G) :=
  ⟨(actionHomFunctor C F G).representableBy.uniqueUpToIso (ihomRepresentableBy F G)⟩

end CategoryTheory.MonoidalCategory
