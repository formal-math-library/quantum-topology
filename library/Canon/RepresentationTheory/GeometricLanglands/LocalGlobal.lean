import Canon.AlgebraicGeometry.RanSpace.Unital
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Pi.Basic

universe w v u u₁ v₁ v₂ v₃ v₄ u₂ u₃ u₄

open CategoryTheory
open scoped Bicategory
noncomputable section

namespace CategoryTheory.Monad
/-- A map of monads `T → T'` along `L : C ⥤ D`: `L T → T' L` compatible with `η`, `μ`.
See more: GLC II (Kac–Moody localization and the FLE), §13.3.3, diagrams (13.17)–(13.18).
Catalogue: rt-con-maps-monads-m-loc-m-inf-ran-m-glob-ran-between-rep-qcoh-d-mo. -/
structure LaxHom {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] (T : Monad C)
    (T' : Monad D) (L : C ⥤ D) where
  app : (T : C ⥤ C) ⋙ L ⟶ L ⋙ (T' : D ⥤ D)
  app_η (X : C) : L.map (T.η.app X) ≫ app.app X = T'.η.app (L.obj X)
  app_μ (X : C) : L.map (T.μ.app X) ≫ app.app X =
    app.app (T.obj X) ≫ T'.map (app.app X) ≫ T'.μ.app (L.obj X)
end CategoryTheory.Monad

namespace AlgebraicGeometry.RanSpace
variable {B : Type u} [Bicategory.{w, v} B] {ι : Type u₁}

/-- On `X = C^glob ⊗ D-mod(Z)`, `Y = C^glob ⊗ D-mod(Z⊆)`: `(diag_Z)_! ⊣ (diag_Z)^!`,
`(pr_small)_! ⊣ (pr_small)^!` (`small`; `Push ⊣ Pull`) and `(pr_small)_!(diag_Z)_! ≃ Id`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
structure SmallDiagonal (X Y : B) where
  diagPush : X ⟶ Y
  diagPull : Y ⟶ X
  diagAdj : Bicategory.Adjunction diagPush diagPull
  smallPush : Y ⟶ X
  smallPull : X ⟶ Y
  smallAdj : Bicategory.Adjunction smallPush smallPull
  smallDiag : diagPush ≫ smallPush ≅ 𝟙 X

/-- The 2-cell `(diag)^! → (pr_small)_!` through which (11.18) factors:
`(diag)^! ≃ (pr_small)_!(diag)_!(diag)^! → (pr_small)_!`, by `smallDiag` and the counit.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
def SmallDiagonal.kappa {X Y : B} (D : SmallDiagonal X Y) : D.diagPull ⟶ D.smallPush :=
  (ρ_ D.diagPull).inv ≫ D.diagPull ◁ D.smallDiag.inv ⊗≫ D.diagAdj.counit ▷ D.smallPush ⊗≫ 𝟙 _

/-- For `e : (diag)^! ∘ Φ ≃ F`, the map (11.18) `F ≃ (diag)^! Φ ≃
(pr_small)_!(diag)_!(diag)^! Φ → (pr_small)_! Φ`, by the counit of `(diag)_! ⊣ (diag)^!`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
def SmallDiagonal.unitMap {X Y L : B} (D : SmallDiagonal X Y) {F : L ⟶ X} {Φ : L ⟶ Y}
    (e : Φ ≫ D.diagPull ≅ F) : F ⟶ Φ ≫ D.smallPush :=
  e.inv ⊗≫ (Φ ≫ D.diagPull) ◁ D.smallDiag.inv ⊗≫ Φ ◁ (D.diagAdj.counit ▷ D.smallPush) ⊗≫ 𝟙 _

variable (B ι) in
/-- A local unital structure over test spaces `ι`: `C^loc_Z`, `C^glob ⊗ D-mod(Z)`, `Z⊆`,
`ins.unit_Z : C^loc_Z → C^loc_{Z⊆}`, `(diag_Z)^!`, (11.7) `(diag_Z)^! ∘ ins.unit_Z ≃ Id`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
structure LocalUnitalSetting where
  loc : ι → B
  glob : ι → B
  sub : ι → ι
  insUnit (i : ι) : loc i ⟶ loc (sub i)
  diagLoc (i : ι) : loc (sub i) ⟶ loc i
  diagIns (i : ι) : insUnit i ≫ diagLoc i ≅ 𝟙 (loc i)
  small (i : ι) : SmallDiagonal (glob i) (glob (sub i))

/-- A local-to-global functor, given by its values `F_Z`, with
`(Id ⊗ (diag_Z)^!) ∘ F_{Z⊆} ≃ F_Z ∘ (diag_Z)^!` (`F` is a map of crystals).
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
structure LocalGlobalFunctor (U : LocalUnitalSetting B ι) where
  app (i : ι) : U.loc i ⟶ U.glob i
  diagComm (i : ι) : app (U.sub i) ≫ (U.small i).diagPull ≅ U.diagLoc i ≫ app i

/-- The endofunctor `∫ins.unit` (11.15), `F_Z ↦ (Id ⊗ (pr_small,Z)_!) ∘ F_{Z⊆} ∘ ins.unit_Z`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
def LocalUnitalSetting.insUnitIntegral (U : LocalUnitalSetting B ι) :
    (∀ i, U.loc i ⟶ U.glob i) ⥤ (∀ i, U.loc i ⟶ U.glob i) where
  obj F i := (U.insUnit i ≫ F (U.sub i)) ≫ (U.small i).smallPush
  map α i := (U.insUnit i ◁ α (U.sub i)) ▷ (U.small i).smallPush
  map_id F := funext fun i => by
    simp only [Pi.id_apply, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight]
  map_comp α β := funext fun i => by
    simp only [Pi.comp_apply, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]

namespace LocalGlobalFunctor
variable {U : LocalUnitalSetting B ι} (F : LocalGlobalFunctor U)

/-- `(diag_Z)^! F_{Z⊆} ins.unit_Z ≃ F_Z (diag_Z)^! ins.unit_Z ≃ F_Z`, by `diagComm`, (11.7).
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
def diagInsIso (i : ι) : (U.insUnit i ≫ F.app (U.sub i)) ≫ (U.small i).diagPull ≅ F.app i :=
  α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso (U.insUnit i) (F.diagComm i) ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (U.diagIns i) (F.app i) ≪≫ λ_ _

/-- The component (11.17) `F_Z → F_Z^{∫ins.unit}` of `Id → ∫ins.unit` (11.16), built as (11.18).
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
def insUnitUnit (i : ι) : F.app i ⟶ (U.insUnit i ≫ F.app (U.sub i)) ≫ (U.small i).smallPush :=
  (U.small i).unitMap (F.diagInsIso i)

/-- Global Unitality Axiom 1: (11.40) `F_Z → (pr_small)_! F_{Z⊆} ins.unit_Z` is invertible, all `Z`.
See more: GLC II (Kac–Moody localization and the FLE), Definition 11.8.2.
Catalogue: rt-def-global-unitality-axiom-1. -/
def GlobalUnitalityAxiomOne : Prop := ∀ i, IsIso (F.insUnitUnit i)

/-- The map (11.41) `F_{Z⊆} ∘ ins.unit_Z → (Id ⊗ (pr_small,Z)^!) ∘ F_Z`: the inverse of (11.40)
transposed along `(pr_small,Z)_! ⊣ (pr_small,Z)^!`.
See more: GLC II (Kac–Moody localization and the FLE), Definition 11.8.4.
Catalogue: rt-def-global-unitality-axiom-2. -/
def axiomTwoMap (i : ι) [IsIso (F.insUnitUnit i)] :
    U.insUnit i ≫ F.app (U.sub i) ⟶ F.app i ≫ (U.small i).smallPull :=
  (U.small i).smallAdj.homEquiv₂ (g := U.insUnit i ≫ F.app (U.sub i)) (inv (F.insUnitUnit i))

/-- Global Unitality Axiom 2: (11.41) is invertible at every `Z` where (11.40) is (all, by Axiom 1).
See more: GLC II (Kac–Moody localization and the FLE), Definition 11.8.4.
Catalogue: rt-def-global-unitality-axiom-2. -/
def GlobalUnitalityAxiomTwo : Prop := ∀ i (_ : IsIso (F.insUnitUnit i)), IsIso (F.axiomTwoMap i)

/-- The global unital property: `F` satisfies Global Unitality Axioms 1 and 2.
See more: GLC II (Kac–Moody localization and the FLE), Definition 11.8.5.
Catalogue: rt-def-global-unital-property. -/
def IsGlobalUnital : Prop := F.GlobalUnitalityAxiomOne ∧ F.GlobalUnitalityAxiomTwo

/-- The integrated functor `F_{∫_Z} = (C^c_•(Z, −) ⊗ Id) ∘ F_Z : C^loc_Z → C^glob`, for `Z`
pseudo-proper: `C^c_•(Z, −) ⊗ Id` is the left adjoint of `ω = Id ⊗ ω_Z` (`F_{∫_Ran}`: `Z = Ran`).
See more: GLC II (Kac–Moody localization and the FLE), §11.1.3–11.1.4, unnumbered.
Catalogue: rt-con-integrated-functor-f-z-f-ran. -/
def integrated (i : ι) {G : B} (ω : G ⟶ U.glob i) [Bicategory.IsRightAdjoint ω] : U.loc i ⟶ G :=
  F.app i ≫ Bicategory.leftAdjoint ω

/-- A morphism `F → G` of local-to-global functors: 2-cells `α_Z : F_Z → G_Z` compatible
with the `(diag_Z)^!`-compatibilities,
`α_{Z⊆} (diag_Z)^! ≫ G.diagComm = F.diagComm ≫ (diag_Z)^! α_Z`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
@[ext]
structure Hom (F G : LocalGlobalFunctor U) where
  app (i : ι) : F.app i ⟶ G.app i
  comm (i : ι) : app (U.sub i) ▷ (U.small i).diagPull ≫ (G.diagComm i).hom =
    (F.diagComm i).hom ≫ U.diagLoc i ◁ app i

/-- The category `Funct^{loc→glob}` of local-to-global functors, composition objectwise.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
instance : Category (LocalGlobalFunctor U) where
  Hom := Hom
  id F := ⟨fun _ => 𝟙 _, fun _ => by
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]⟩
  comp α β := ⟨fun i => α.app i ≫ β.app i, fun i => by
    rw [Bicategory.comp_whiskerRight, Category.assoc, β.comm, reassoc_of% α.comm,
      Bicategory.whiskerLeft_comp]⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

variable (U) in
/-- The forgetful functor `F ↦ (F_Z)_Z` to component families, on which `∫ins.unit` acts.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
def forget : LocalGlobalFunctor U ⥤ (∀ i, U.loc i ⟶ U.glob i) where
  obj F := F.app
  map α := α.app

variable (U) in
/-- The natural transformation `Id → ∫ins.unit` (11.16), `F ↦ (11.17)`, on the forgetful image.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.1–11.4.4.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob. -/
def insUnitUnitNatTrans : forget U ⟶ forget U ⋙ U.insUnitIntegral where
  app F := F.insUnitUnit
  naturality F G α := funext fun i => by
    have hd : (F.diagInsIso i).hom ≫ α.app i =
        ((U.insUnit i ◁ α.app (U.sub i)) ▷ (U.small i).diagPull) ≫ (G.diagInsIso i).hom := by
      simp only [diagInsIso, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
      rw [← Bicategory.leftUnitor_naturality, ← Bicategory.whisker_exchange_assoc,
        ← Bicategory.associator_inv_naturality_right_assoc, ← Bicategory.whiskerLeft_comp_assoc,
        ← α.comm i, Bicategory.whiskerLeft_comp_assoc,
        ← Bicategory.associator_naturality_middle_assoc]
    have hk : ∀ {L : B} {E : L ⟶ U.glob i} {Φ : L ⟶ U.glob (U.sub i)}
        (e : Φ ≫ (U.small i).diagPull ≅ E),
        (U.small i).unitMap e = e.inv ≫ Φ ◁ (U.small i).kappa := fun _ => by
      unfold SmallDiagonal.unitMap SmallDiagonal.kappa
      bicategory
    have hn : α.app i ≫ G.insUnitUnit i = F.insUnitUnit i ≫ (U.insUnitIntegral.map α.app) i := by
      have h' : α.app i ≫ (G.diagInsIso i).inv =
          (F.diagInsIso i).inv ≫ ((U.insUnit i ◁ α.app (U.sub i)) ▷ (U.small i).diagPull) := by
        rw [Iso.eq_inv_comp, ← Category.assoc, hd, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      simp only [insUnitUnit, hk, LocalUnitalSetting.insUnitIntegral]
      rw [reassoc_of% h', Category.assoc, Bicategory.whisker_exchange]
    exact hn
end LocalGlobalFunctor

/-- The unital Ran data at each `Z`: `C^glob ⊗ D-mod(Z⊆,untl)`, `diag^untl`,
the unital small pushforward (`smallPush` of `smallUntl`), `t^!` to `C^glob ⊗ D-mod(Z⊆)`,
an identification of the unital small pushforward with `(pr_small)_! ∘ t^!` (taken as a
parameter), `(diag^untl)^! ≃ (diag)^! ∘ t^!` (`t ∘ diag = diag^untl`), and the
compatibility of the two `kappa`s (`diag`, counit, `smallDiag`) along them.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
structure UnitalRefinement (U : LocalUnitalSetting B ι) where
  globUntl : ι → B
  smallUntl (i : ι) : SmallDiagonal (U.glob i) (globUntl i)
  restrict (i : ι) : globUntl i ⟶ U.glob (U.sub i)
  pushRestrict (i : ι) : (smallUntl i).smallPush ≅ restrict i ≫ (U.small i).smallPush
  diagRestrict (i : ι) : (smallUntl i).diagPull ≅ restrict i ≫ (U.small i).diagPull
  kappa_restrict (i : ι) : (smallUntl i).kappa ≫ (pushRestrict i).hom =
    (diagRestrict i).hom ≫ restrict i ◁ (U.small i).kappa

/-- A lax unital local-to-global functor: its forgetful image (11.14), the lax functor
(11.30) `C^loc_Z → C^glob ⊗ D-mod(Z⊆,untl)` (a 1-cell: its lax structure is not represented), its
restrictions along `diag^untl` and `t`, the first obtained from the second through `t ∘ diag`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
structure LaxUnitalLocalGlobalFunctor {U : LocalUnitalSetting B ι} (V : UnitalRefinement U)
    extends LocalGlobalFunctor U where
  lax (i : ι) : U.loc i ⟶ V.globUntl i
  laxDiag (i : ι) : lax i ≫ (V.smallUntl i).diagPull ≅ app i
  laxRestrict (i : ι) : lax i ≫ V.restrict i ≅ U.insUnit i ≫ app (U.sub i)
  laxDiag_eq (i : ι) : laxDiag i = Bicategory.whiskerLeftIso (lax i) (V.diagRestrict i) ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (laxRestrict i) _ ≪≫
    LocalGlobalFunctor.diagInsIso ⟨app, diagComm⟩ i

namespace LaxUnitalLocalGlobalFunctor
variable {U : LocalUnitalSetting B ι} {V : UnitalRefinement U} (F : LaxUnitalLocalGlobalFunctor V)

/-- `F^{untl,∫ins.unit}` (11.32): the lax functor (11.30) followed by the unital small
pushforward (`smallPush` of `smallUntl`).
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
def insUnitIntegral (i : ι) : U.loc i ⟶ U.glob i := F.lax i ≫ (V.smallUntl i).smallPush

/-- The transformation (11.25) `F → F^{untl,∫ins.unit}`, built as (11.18) with `diag^untl`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
def insUnitUnit (i : ι) : F.app i ⟶ F.lax i ≫ (V.smallUntl i).smallPush :=
  (V.smallUntl i).unitMap (F.laxDiag i)

/-- The square (11.24): `F^{untl,∫ins.unit} ≃ (pr_small)_! F_{Z⊆} ins.unit_Z`, the value of
`∫ins.unit` (`LocalUnitalSetting.insUnitIntegral`) at the forgetful image of `F`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
def insUnitIntegralIso (i : ι) :
    F.lax i ≫ (V.smallUntl i).smallPush ≅ (U.insUnit i ≫ F.app (U.sub i)) ≫ (U.small i).smallPush :=
  Bicategory.whiskerLeftIso (F.lax i) (V.pushRestrict i) ≪≫ (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (F.laxRestrict i) _

/-- A morphism `F → G` of lax unital local-to-global functors: a morphism of forgetful
images and 2-cells `lax_F → lax_G` compatible with `laxDiag` and `laxRestrict`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
@[ext]
structure Hom (F G : LaxUnitalLocalGlobalFunctor V) where
  base : F.toLocalGlobalFunctor ⟶ G.toLocalGlobalFunctor
  lax (i : ι) : F.lax i ⟶ G.lax i
  laxDiag_comm (i : ι) : lax i ▷ (V.smallUntl i).diagPull ≫ (G.laxDiag i).hom =
    (F.laxDiag i).hom ≫ base.app i
  laxRestrict_comm (i : ι) : lax i ▷ V.restrict i ≫ (G.laxRestrict i).hom =
    (F.laxRestrict i).hom ≫ U.insUnit i ◁ base.app (U.sub i)

/-- The category `Funct^{loc→glob,lax-untl}`, composition componentwise.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
instance : Category (LaxUnitalLocalGlobalFunctor V) where
  Hom := Hom
  id F := ⟨𝟙 F.toLocalGlobalFunctor, fun _ => 𝟙 _, fun _ => by
    simp only [Bicategory.id_whiskerRight, Category.id_comp]; exact (Category.comp_id _).symm,
    fun _ => by
    change _ = _ ≫ U.insUnit _ ◁ 𝟙 _
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]⟩
  comp α β := ⟨α.base ≫ β.base, fun i => α.lax i ≫ β.lax i, fun i => by
    rw [Bicategory.comp_whiskerRight, Category.assoc, β.laxDiag_comm,
      reassoc_of% α.laxDiag_comm]; rfl, fun i => by
    rw [Bicategory.comp_whiskerRight, Category.assoc, β.laxRestrict_comm,
      reassoc_of% α.laxRestrict_comm, ← Bicategory.whiskerLeft_comp]; rfl⟩
  id_comp _ := Hom.ext (Category.id_comp _) (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (funext fun _ => Category.assoc _ _ _)

variable (V) in
/-- The forgetful functor (11.14) `Funct^{loc→glob,lax-untl} → Funct^{loc→glob}`.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
def forget : LaxUnitalLocalGlobalFunctor V ⥤ LocalGlobalFunctor U where
  obj F := F.toLocalGlobalFunctor
  map α := α.base

variable (V) in
/-- `∫ins.unit` (11.23) on the component families: `F ↦ (F^{untl,∫ins.unit}_Z)_Z` (11.32), its
value written out (definitionally `F.insUnitIntegral`).
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
def insUnitIntegralFunctor : LaxUnitalLocalGlobalFunctor V ⥤ (∀ i, U.loc i ⟶ U.glob i) where
  obj F i := F.lax i ≫ (V.smallUntl i).smallPush
  map α i := α.lax i ▷ (V.smallUntl i).smallPush
  map_id _ := funext fun _ => Bicategory.id_whiskerRight _ _
  map_comp _ _ := funext fun _ => Bicategory.comp_whiskerRight _ _ _

variable (V) in
/-- The natural transformation `Id → ∫ins.unit` (11.25), `F ↦ insUnitUnit`, on component families.
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
def insUnitUnitNatTrans :
    forget V ⋙ LocalGlobalFunctor.forget U ⟶ insUnitIntegralFunctor V where
  app F := F.insUnitUnit
  naturality F G α := funext fun i => by
    have hk : ∀ {L : B} {E : L ⟶ U.glob i} {Φ : L ⟶ V.globUntl i}
        (e : Φ ≫ (V.smallUntl i).diagPull ≅ E),
        (V.smallUntl i).unitMap e = e.inv ≫ Φ ◁ (V.smallUntl i).kappa := fun _ => by
      unfold SmallDiagonal.unitMap SmallDiagonal.kappa
      bicategory
    have hn : α.base.app i ≫ G.insUnitUnit i =
        F.insUnitUnit i ≫ α.lax i ▷ (V.smallUntl i).smallPush := by
      have h' : α.base.app i ≫ (G.laxDiag i).inv =
          (F.laxDiag i).inv ≫ α.lax i ▷ (V.smallUntl i).diagPull := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← α.laxDiag_comm i, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      simp only [insUnitUnit, hk]
      rw [reassoc_of% h', Category.assoc, Bicategory.whisker_exchange]
    exact hn

variable (V) in
/-- The square (11.24) as a natural isomorphism of functors to component families: `∫ins.unit` on
`Funct^{loc→glob,lax-untl}`, then forget, is `∫ins.unit` on `Funct^{loc→glob}` after (11.14).
See more: GLC II (Kac–Moody localization and the FLE), §§11.4.6–11.4.7, 11.5.6–11.5.7.
Catalogue: rt-con-endofunctor-ins-unit-functloc-glob-lax-untl-compatible-ins-u. -/
def insUnitIntegralNatIso :
    insUnitIntegralFunctor V ≅ forget V ⋙ LocalGlobalFunctor.forget U ⋙ U.insUnitIntegral :=
  NatIso.ofComponents (fun F => Pi.isoMk F.insUnitIntegralIso) fun {F G} α => funext fun i => by
    have hn : α.lax i ▷ (V.smallUntl i).smallPush ≫ (G.insUnitIntegralIso i).hom =
        (F.insUnitIntegralIso i).hom ≫
          (U.insUnit i ◁ α.base.app (U.sub i)) ▷ (U.small i).smallPush := by
      simp only [insUnitIntegralIso, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
      rw [← Bicategory.whisker_exchange_assoc, Bicategory.associator_inv_naturality_left_assoc,
        ← Bicategory.comp_whiskerRight, α.laxRestrict_comm i, Bicategory.comp_whiskerRight]
    exact hn
end LaxUnitalLocalGlobalFunctor

/-- The maps of monads `M^loc_κ → M^glob → M^inf`: `M^loc_κ = oblv ∘ ind` on `Rep(L⁺(G))_{Ran⊆}`;
on `QCoh(Bun_G) ⊗ D-mod(Ran⊆)`, `M^inf = (oblv ∘ ind) ⊗ Id` (§13.2.4), the monad of the Kac–Moody
adjunction `kmAdj : (ind ⊗ Id) ⊣ (oblv ⊗ Id)`, and `M^glob` (§13.2.2, the Hecke forgetful monad).
The first map is along `Loc` (not required invertible); `M^glob → M^inf` comes from (13.2).
See more: GLC II (Kac–Moody localization and the FLE), §13.3.3, diagrams (13.17)–(13.18).
Catalogue: rt-con-maps-monads-m-loc-m-inf-ran-m-glob-ran-between-rep-qcoh-d-mo. -/
structure KacMoodyMonadMaps {Rep : Type u₁} {KL : Type u₂} {Q : Type u₃} {Q' : Type u₄}
    [Category.{v₁} Rep] [Category.{v₂} KL] [Category.{v₃} Q] [Category.{v₄} Q']
    {ind : Rep ⥤ KL} {oblv : KL ⥤ Rep} (indAdj : Adjunction ind oblv) {kmInd : Q ⥤ Q'}
    {kmOblv : Q' ⥤ Q} (kmAdj : Adjunction kmInd kmOblv) (loc : Rep ⥤ Q) where
  glob : Monad Q
  locGlob : indAdj.toMonad.LaxHom glob loc
  globInf : glob ⟶ kmAdj.toMonad

end AlgebraicGeometry.RanSpace

namespace SSet.UnitalRanSheaf.RightLaxUnitalFunctor
/-- `η : F₀ → F` exhibits `F` as the unitalization of the lax unital `F₀`: `F` is strictly unital
and every map from `F₀` to a strictly unital functor factors uniquely through `η`.
See more: GLC II (Kac–Moody localization and the FLE), §0.2.5, unnumbered.
Catalogue: rt-con-unitalization-lax-unital-local-global-functor. -/
def IsUnitalization {P : Type u} {A : UnitalRanSheaf P} {G : QCat.{u}}
    {F₀ F : A.RightLaxUnitalFunctor G} (η : F₀.Hom F) : Prop :=
  F.IsStrict ∧ ∀ {F' : A.RightLaxUnitalFunctor G}, F'.IsStrict → ∀ α : F₀.Hom F',
    ∃! β : F.Hom F', η.comp β = α
end SSet.UnitalRanSheaf.RightLaxUnitalFunctor
