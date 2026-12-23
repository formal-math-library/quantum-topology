import Canon.RepresentationTheory.GeometricLanglands.LocalGlobal

universe w v u u₁

open CategoryTheory
open scoped Bicategory
noncomputable section

namespace AlgebraicGeometry.RanSpace
variable {B : Type u} [Bicategory.{w, v} B] {ι : Type u₁}

/-- The composition map `comp_Z : Z⊆⊆ → Z⊆`, `(z, x₂, x₃) ↦ (z, x₃)`: its `!`-pullbacks on
`C^loc` and `C^glob`, `ins.unit_{Z⊆} ∘ ins.unit_Z ≃ comp^! ∘ ins.unit_Z` (`x₁ ⊆ x₂ ⊆ x₃` is
`x₁ ⊆ x₃`) and `(pr_small,Z⊆)^! ∘ (pr_small,Z)^! ≃ comp^! ∘ (pr_small,Z)^!` (both are pullback to
`Z`).
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
structure UnitalComposition (U : LocalUnitalSetting B ι) where
  compLoc (i : ι) : U.loc (U.sub i) ⟶ U.loc (U.sub (U.sub i))
  compGlob (i : ι) : U.glob (U.sub i) ⟶ U.glob (U.sub (U.sub i))
  insUnitComp (i : ι) : U.insUnit i ≫ U.insUnit (U.sub i) ≅ U.insUnit i ≫ compLoc i
  smallPullComp (i : ι) : (U.small i).smallPull ≫ (U.small (U.sub i)).smallPull ≅
    (U.small i).smallPull ≫ compGlob i

namespace LocalGlobalFunctor
variable {U : LocalUnitalSetting B ι} (F : LocalGlobalFunctor U)

/-- The action `∫ins.unit F → F`, `(pr_small)_! F_{Z⊆} ins.unit_Z → F_Z`, transposed from a left-lax
structure map `F_{Z⊆} ∘ ins.unit_Z → (pr_small,Z)^! ∘ F_Z` along `(pr_small)_! ⊣ (pr_small)^!`.
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
def leftLaxAction (i : ι) (β : U.insUnit i ≫ F.app (U.sub i) ⟶ F.app i ≫ (U.small i).smallPull) :
    (U.insUnit i ≫ F.app (U.sub i)) ≫ (U.small i).smallPush ⟶ F.app i :=
  ((U.small i).smallAdj.homEquiv₂).symm β

/-- The unit datum: at every `Z`, the action `∫ins.unit F → F` of `β` is a retraction of the
component (11.17) `F_Z → F_Z^{∫ins.unit}` of the unit (11.16).
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
def IsLeftLaxUnital (β : ∀ i, U.insUnit i ≫ F.app (U.sub i) ⟶ F.app i ≫ (U.small i).smallPull) :
    Prop :=
  ∀ i, F.insUnitUnit i ≫ F.leftLaxAction i (β i) = 𝟙 _

/-- The associativity datum over `Z⊆⊆`: `F_{x₃} α₂₃ α₁₂ → F_{x₂} α₁₂ → F_{x₁}` (`β` at `Z⊆`, then at
`Z`) equals `F_{x₃} α₁₃ → F_{x₁}` (`β` at `Z` pulled back along `comp`), through
`insUnitComp`, the square `c` of `F` along `comp^!` and `smallPullComp`.
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
def IsLeftLaxAssociative (T : UnitalComposition U)
    (c : ∀ i, F.app (U.sub i) ≫ T.compGlob i ≅ T.compLoc i ≫ F.app (U.sub (U.sub i)))
    (β : ∀ i, U.insUnit i ≫ F.app (U.sub i) ⟶ F.app i ≫ (U.small i).smallPull) : Prop :=
  ∀ i, U.insUnit i ◁ β (U.sub i) ≫ (α_ _ _ _).inv ≫ β i ▷ (U.small (U.sub i)).smallPull ≫
      (α_ _ _ _).hom =
    (α_ _ _ _).inv ≫ (T.insUnitComp i).hom ▷ F.app (U.sub (U.sub i)) ≫ (α_ _ _ _).hom ≫
      U.insUnit i ◁ (c i).inv ≫ (α_ _ _ _).inv ≫ β i ▷ T.compGlob i ≫ (α_ _ _ _).hom ≫
      F.app i ◁ (T.smallPullComp i).inv
end LocalGlobalFunctor

/-- A left-lax unital local-to-global functor: a local-to-global functor `F`, its square along
`comp^!`, and 2-cells `β_Z : F_{Z⊆} ∘ ins.unit_Z → (pr_small,Z)^! ∘ F_Z` with the unit and
associativity data (`F` a module over the monad `∫ins.unit`).
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
structure LeftLaxUnitalLocalGlobalFunctor {U : LocalUnitalSetting B ι} (T : UnitalComposition U)
    extends LocalGlobalFunctor U where
  compComm (i : ι) : app (U.sub i) ≫ T.compGlob i ≅ T.compLoc i ≫ app (U.sub (U.sub i))
  str (i : ι) : U.insUnit i ≫ app (U.sub i) ⟶ app i ≫ (U.small i).smallPull
  isLeftLaxUnital : LocalGlobalFunctor.IsLeftLaxUnital ⟨app, diagComm⟩ str
  isLeftLaxAssociative : LocalGlobalFunctor.IsLeftLaxAssociative ⟨app, diagComm⟩ T compComm str

namespace LeftLaxUnitalLocalGlobalFunctor
variable {U : LocalUnitalSetting B ι} {T : UnitalComposition U}

/-- A morphism `F → G` of left-lax unital local-to-global functors: a morphism of
local-to-global functors compatible with the squares along `comp^!` and with the left-lax
structure maps.
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
@[ext]
structure Hom (F G : LeftLaxUnitalLocalGlobalFunctor T) where
  base : F.toLocalGlobalFunctor ⟶ G.toLocalGlobalFunctor
  compComm_comm (i : ι) : base.app (U.sub i) ▷ T.compGlob i ≫ (G.compComm i).hom =
    (F.compComm i).hom ≫ T.compLoc i ◁ base.app (U.sub (U.sub i))
  str_comm (i : ι) : F.str i ≫ base.app i ▷ (U.small i).smallPull =
    U.insUnit i ◁ base.app (U.sub i) ≫ G.str i

/-- The category of left-lax unital local-to-global functors, with composition defined
componentwise.
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
instance instCategory : Category (LeftLaxUnitalLocalGlobalFunctor T) where
  Hom := Hom
  id F :=
    { base := ⟨fun _ => 𝟙 _, (𝟙 F.toLocalGlobalFunctor : _ ⟶ _).comm⟩
      compComm_comm := fun _ => by
        simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
          Category.comp_id]
      str_comm := fun _ => by
        simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
          Category.comp_id] }
  comp α β :=
    { base := ⟨fun i => α.base.app i ≫ β.base.app i, (α.base ≫ β.base).comm⟩
      compComm_comm := fun i => by
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
          β.compComm_comm i, reassoc_of% (α.compComm_comm i)]
      str_comm := fun i => by
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
          reassoc_of% (α.str_comm i), β.str_comm i] }
  id_comp f := Hom.ext (LocalGlobalFunctor.Hom.ext (funext fun _ => Category.id_comp _))
  comp_id f := Hom.ext (LocalGlobalFunctor.Hom.ext (funext fun _ => Category.comp_id _))
  assoc f g h := Hom.ext (LocalGlobalFunctor.Hom.ext (funext fun _ => Category.assoc _ _ _))

variable (T) in
/-- The forgetful functor from left-lax unital local-to-global functors to `Funct^{loc→glob}`.
See more: GLC II (Kac–Moody localization and the FLE), §I.1.6, unnumbered.
Catalogue: rt-def-category-left-lax-unital-local-global-functors. -/
def forget : LeftLaxUnitalLocalGlobalFunctor T ⥤ LocalGlobalFunctor U where
  obj F := F.toLocalGlobalFunctor
  map α := α.base
  map_id _ := rfl
  map_comp _ _ := rfl
end LeftLaxUnitalLocalGlobalFunctor

end AlgebraicGeometry.RanSpace
