import Canon.AlgebraicGeometry.Stack.BunG.Higgs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Sanity

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Matrix.GeneralLinearGroup

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Higgs

variable {Y : Scheme.{u}} {Ω : Y.Modules}

/-- `𝒪_Y`-modules as presheaves of modules over `Y.presheaf ⋙ forget₂`, as in
`Scheme.Modules.sheafTensorRight`. -/
def toP (Y : Scheme.{u}) :
    Y.Modules ⥤ _root_.PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  Scheme.Modules.toPresheafOfModules Y ⋙
    (𝟭 _ : Y.PresheafOfModules ⥤
      _root_.PresheafOfModules (Y.presheaf ⋙ forget₂ CommRingCat RingCat))

/-- The canonical map `M ⟶ M ⊗ Ω` attached to a global section `ω : 𝒪_Y ⟶ Ω`, `m ↦ m ⊗ ω`. -/
def tensorSection (ω : SheafOfModules.unit Y.ringCatSheaf ⟶ Ω) (M : Y.Modules) :
    M ⟶ (Scheme.Modules.sheafTensorRight Ω).obj M :=
  letI := Presheaf.isLocallyInjective_of_injective (Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ _ _ h => h
  letI := Presheaf.isLocallySurjective_of_surjective (J := Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ x => ⟨x, rfl⟩
  (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit).inv.app M ≫
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
      ((ρ_ ((toP Y).obj M)).inv ≫ (toP Y).obj M ◁ (toP Y).map ω)

/-- In a monoidal category, `x ↦ x ⊗ w` for `w : 𝟙 ⟶ Ω` is natural in `x`. -/
theorem rightUnitor_inv_whisker {C : Type*} [Category C] [MonoidalCategory C] {X X' Ω : C}
    (w : 𝟙_ C ⟶ Ω) (f : X ⟶ X') :
    ((ρ_ X).inv ≫ X ◁ w) ≫ f ▷ Ω = f ≫ (ρ_ X').inv ≫ X' ◁ w := by
  rw [Category.assoc, whisker_exchange, ← Category.assoc, ← rightUnitor_inv_naturality,
    Category.assoc]

/-- `m ↦ m ⊗ ω` is natural in `M`. -/
theorem tensorSection_naturality (ω : SheafOfModules.unit Y.ringCatSheaf ⟶ Ω) {M M' : Y.Modules}
    (φ : M ⟶ M') :
    tensorSection ω M ≫ (Scheme.Modules.sheafTensorRight Ω).map φ = φ ≫ tensorSection ω M' := by
  let := Presheaf.isLocallyInjective_of_injective (Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ _ _ h => h
  let := Presheaf.isLocallySurjective_of_surjective (J := Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ x => ⟨x, rfl⟩
  have h1 : ((ρ_ ((toP Y).obj M)).inv ≫ (toP Y).obj M ◁ (toP Y).map ω) ≫
      MonoidalCategory.whiskerRight ((toP Y).map φ) ((toP Y).obj Ω) =
      (toP Y).map φ ≫ (ρ_ ((toP Y).obj M')).inv ≫ (toP Y).obj M' ◁ (toP Y).map ω :=
    rightUnitor_inv_whisker _ _
  have h2 : (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).counit).inv.app M ≫
      (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map ((toP Y).map φ) =
      φ ≫ (asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 Y.ringCatSheaf.obj)).counit).inv.app M' :=
    ((asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).counit).inv.naturality φ).symm
  change (_ ≫ (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map _) ≫
    (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map
      (MonoidalCategory.whiskerRight ((toP Y).map φ) ((toP Y).obj Ω)) = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map h1).trans
        (Functor.map_comp _ _ _)))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (Category.assoc _ _ _))))

/-- The affine line `𝔸¹_ℂ = Spec ℂ[t]`. -/
abbrev affineLine : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℂ))

/-- `dt`: the generator of `Ω_{𝔸¹} = 𝒪·dt`, a free module of rank one. -/
def dt :
    SheafOfModules.unit affineLine.ringCatSheaf ⟶ SheafOfModules.unit affineLine.ringCatSheaf :=
  𝟙 _

/-- The nilpotent endomorphism `e₀₁` of `𝒪²`: `e₁ ↦ e₀`, `e₀ ↦ 0`. -/
def e01 (Y : Scheme.{0}) : HiggsSanity.freeMod Y 2 ⟶ HiggsSanity.freeMod Y 2 :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _) fun i : ULift (Fin 2) =>
    if i.down = 1 then SheafOfModules.ιFree ⟨0⟩ else
      (0 : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ HiggsSanity.freeMod Y 2)

/-- `f⁻¹` preserves the terminal open `⊤`. -/
instance preservesTerminal_opensMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesLimit (Functor.empty.{0} Y.Opens) (TopologicalSpace.Opens.map f.base) :=
  preservesLimit_of_preserves_limit_cone (t := asEmptyCone ⊤) isTerminalTop
    ((isLimitMapConeEmptyConeEquiv _ _).symm isTerminalTop)

/-- The Higgs pair `(𝒪², e₀₁ dt)` on `Y` for a one-form `ω : 𝒪_Y ⟶ Ω`. -/
def nilpotentPair (Y : Scheme.{0}) {Ω : Y.Modules}
    (ω : SheafOfModules.unit Y.ringCatSheaf ⟶ Ω) : HiggsPair Y Ω 2 where
  bundle := HiggsSanity.freeMod Y 2
  isLocallyFreeOfRank := HiggsSanity.isLocallyFreeOfRank_free Y 2
  field := e01 Y ≫ tensorSection ω _

/-- The nilpotent Higgs bundle `(𝒪², θ = [[0, dt], [0, 0]])` on the affine line `𝔸¹_ℂ`, with
`Ω_{𝔸¹} = 𝒪·dt`.
Catalogue: rt-def-higgs-bundle-moduli. -/
def nilPair : HiggsPair affineLine (SheafOfModules.unit affineLine.ringCatSheaf) 2 :=
  nilpotentPair affineLine dt

/-- `e₀₁` commutes with the Higgs field `e₀₁ ⊗ ω`. -/
def nilpotentPairEnd (Y : Scheme.{0}) {Ω : Y.Modules}
    (ω : SheafOfModules.unit Y.ringCatSheaf ⟶ Ω) :
    HiggsPair.Hom (nilpotentPair Y ω) (nilpotentPair Y ω) where
  hom := e01 Y
  comm := (Category.assoc _ _ _).trans
    (congrArg (e01 Y ≫ ·) (tensorSection_naturality ω (e01 Y)))

/-- The non-invertible, nonzero endomorphism `e₀₁` of the nilpotent Higgs bundle on `𝔸¹_ℂ`.
Catalogue: rt-def-higgs-bundle-moduli. -/
def nilEnd : HiggsPair.Hom nilPair nilPair :=
  nilpotentPairEnd affineLine dt

/-- On a nonempty scheme, `𝒪_Y` is not the zero module. -/
theorem id_unit_ne_zero (Y : Scheme.{0}) [Nonempty Y] :
    𝟙 (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≠ 0 := fun h =>
  haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  haveI : Nontrivial Γ(Y, ⊤) := Scheme.component_nontrivial Y ⊤
  one_ne_zero (α := Γ(Y, ⊤))
    (congrArg (fun φ : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ _ =>
      (Scheme.Modules.Hom.app φ ⊤).hom (show Γ(Y, ⊤) from 1)) h)

/-- `ιFree i ≫ e₀₁`. -/
theorem ιFree_e01 (Y : Scheme.{0}) (i : ULift.{0} (Fin 2)) :
    SheafOfModules.ιFree i ≫ e01 Y =
      if i.down = 1 then SheafOfModules.ιFree ⟨0⟩ else
        (0 : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ HiggsSanity.freeMod Y 2) :=
  Cofan.IsColimit.fac _ _ i

/-- The projection `𝒪² ⟶ 𝒪` onto the `e₀`-coordinate. -/
def proj0 (Y : Scheme.{0}) :
    HiggsSanity.freeMod Y 2 ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _) fun i : ULift (Fin 2) =>
    if i.down = 0 then 𝟙 (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) else 0

/-- `e₀₁ ≠ 0` on a nonempty scheme: it sends `e₁` to `e₀`. -/
theorem e01_ne_zero (Y : Scheme.{0}) [Nonempty Y] : e01 Y ≠ 0 := fun h =>
  have h3 : SheafOfModules.ιFree ⟨0⟩ =
      (0 : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ HiggsSanity.freeMod Y 2) :=
    (if_pos rfl).symm.trans ((ιFree_e01 Y ⟨1⟩).symm.trans
      ((congrArg (SheafOfModules.ιFree ⟨1⟩ ≫ ·) h).trans comp_zero))
  have h2 : SheafOfModules.ιFree ⟨0⟩ ≫ proj0 Y = 𝟙 _ :=
    (Cofan.IsColimit.fac _ _ _).trans (if_pos rfl)
  id_unit_ne_zero Y (h2.symm.trans ((congrArg (· ≫ proj0 Y) h3).trans zero_comp))

/-- `e₀₁² = 0`: the Higgs field is nilpotent. -/
theorem e01_comp_e01 (Y : Scheme.{0}) : e01 Y ≫ e01 Y = 0 := by
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _ fun i => ?_
  change SheafOfModules.ιFree i ≫ e01 Y ≫ e01 Y = SheafOfModules.ιFree i ≫ 0
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ comp_zero.symm)
  refine (congrArg (· ≫ e01 Y) (ιFree_e01 Y i)).trans ?_
  by_cases hi : i.down = 1
  · exact (congrArg (· ≫ e01 Y) (if_pos hi)).trans ((ιFree_e01 Y ⟨0⟩).trans (if_neg (by decide)))
  · exact (congrArg (· ≫ e01 Y) (if_neg hi)).trans zero_comp

/-- On a nonempty scheme, the Higgs field `e₀₁ ⊗ ω` is not zero when the one-form `ω : 𝒪 ⟶ Ω` is
invertible (`Ω` free of rank one with generator `ω`). -/
theorem nilpotentPair_field_ne_zero (Y : Scheme.{0}) [Nonempty Y] {Ω : Y.Modules}
    (ω : SheafOfModules.unit Y.ringCatSheaf ⟶ Ω) [IsIso ω] : (nilpotentPair Y ω).field ≠ 0 := by
  let := Presheaf.isLocallyInjective_of_injective (Opens.grothendieckTopology Y)
    (𝟙 Y.ringCatSheaf.obj) fun _ _ _ h => h
  let := Presheaf.isLocallySurjective_of_surjective
    (J := Opens.grothendieckTopology Y) (𝟙 Y.ringCatSheaf.obj)
    fun _ x => ⟨x, rfl⟩
  intro h
  have : IsIso (tensorSection ω (HiggsSanity.freeMod Y 2)) :=
    have i1 : IsIso ((asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 Y.ringCatSheaf.obj)).counit).inv.app (HiggsSanity.freeMod Y 2)) :=
      inferInstanceAs (IsIso ((asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 Y.ringCatSheaf.obj)).counit).app (HiggsSanity.freeMod Y 2)).inv)
    have i0 : IsIso ((toP Y).map ω) := by
      haveI : @IsIso Y.Modules _ _ _ ω := ‹IsIso ω›
      exact (toP Y).map_isIso ω
    have i2 : IsIso ((ρ_ ((toP Y).obj (HiggsSanity.freeMod Y 2))).inv ≫
        (toP Y).obj (HiggsSanity.freeMod Y 2) ◁ (toP Y).map ω) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _)
        (whiskerLeft_isIso (f := (toP Y).map ω) _)
    @IsIso.comp_isIso _ _ _ _ _ _ _ i1 (@Functor.map_isIso _ _ _ _ _ _ _ _ i2)
  exact e01_ne_zero Y ((cancel_mono (tensorSection ω _)).1 (h.trans zero_comp.symm))

/-- The Higgs field `e₀₁ dt` of the nilpotent Higgs bundle on `𝔸¹_ℂ` is not zero. -/
theorem nilPair_field_ne_zero : nilPair.field ≠ 0 :=
  haveI : IsIso dt := inferInstanceAs (IsIso (𝟙 _))
  nilpotentPair_field_ne_zero affineLine dt

/-- The endomorphism `e₀₁` of the nilpotent Higgs bundle on `𝔸¹_ℂ` is not zero. -/
theorem nilEnd_hom_ne_zero : nilEnd.hom ≠ 0 :=
  e01_ne_zero affineLine

/-- The structure map `𝔸¹_ℂ ⟶ Spec ℂ`. -/
def affineLineToPoint : affineLine ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

/-- `𝒪_X ≅ f^*𝒪_Y`, the inverse of `f^*𝒪_Y ⟶ 𝒪_X`. -/
def unitToPullbackUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules.unit X.ringCatSheaf ⟶
      (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  letI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  @inv _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit.{u} f.toRingCatSheafHom)
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (φ := f.toRingCatSheafHom))

/-- `𝒪_X ⟶ f^*𝒪_Y` is invertible. -/
theorem isIso_unitToPullbackUnit {X Y : Scheme.{u}} (f : X ⟶ Y) : IsIso (unitToPullbackUnit f) :=
  letI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  @IsIso.inv_isIso _ _ _ _ _
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (φ := f.toRingCatSheafHom))

/-- The one-form `dt` on `𝔸¹ ×_S T` pulled back from `𝔸¹`, through `g^*𝒪 ≅ 𝒪`. -/
def pulledBackDt (T : Over (Spec (CommRingCat.of ℂ))) :
    SheafOfModules.unit ((Over.pullback affineLineToPoint).obj T).left.ringCatSheaf ⟶
      (Scheme.Modules.pullback ((Over.pullback affineLineToPoint).obj T).hom).obj
        (SheafOfModules.unit affineLine.ringCatSheaf) :=
  unitToPullbackUnit _

/-- The `ℂ`-point of `T^*Bun_2(𝔸¹_ℂ / ℂ)` given by the nilpotent Higgs bundle `(𝒪², e₀₁ dt)` on
`𝔸¹ ×_ℂ ℂ`: the point `(T = ℂ, 𝒪²)` of `Bun_2` with the Higgs field `e₀₁ dt`.
Catalogue: rt-def-higgs-bundle-moduli. -/
def nilPoint :
    HiggsModuli affineLineToPoint (SheafOfModules.unit affineLine.ringCatSheaf) 2 where
  toBunVect :=
    ⟨⟨⟨Over.mk (𝟙 _), HiggsSanity.freeMod _ 2⟩⟩, HiggsSanity.isLocallyFreeOfRank_free _ 2⟩
  field := (nilpotentPair _ (pulledBackDt (Over.mk (𝟙 _)))).field

/-- `𝔸¹ ×_ℂ ℂ` is nonempty: `𝔸¹` maps to it. -/
instance nonempty_fibre : Nonempty ((Over.pullback affineLineToPoint).obj
    (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))).left :=
  ⟨(pullback.lift affineLineToPoint (𝟙 affineLine) (by simp)).base
    (Classical.arbitrary affineLine)⟩

/-- The point `nilPoint` of `T^*Bun_2` has a nonzero Higgs field. -/
theorem nilPoint_field_ne_zero : nilPoint.pair.field ≠ 0 :=
  @nilpotentPair_field_ne_zero _ nonempty_fibre _ _ (isIso_unitToPullbackUnit _)

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Higgs
