import Canon.AlgebraicGeometry.FarguesFontaine.SpectralAction.WeilTensorFunctor
import Canon.CategoryTheory.Presentable.Basic
import Canon.Lemmas.CategoryTheory.LinearEndofunctors
import Canon.Lemmas.Links2.GroupFunctor.RestrictColimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.RepresentationTheory.Rep.Res

universe u u₁ u₂ u₃ u₄ v w v' w'

open CategoryTheory MonoidalCategory Limits Published2

noncomputable section

namespace GeometricLanglands

/-- Restriction `Rep(G) ⥤ Rep(H)` along a group homomorphism `f : H →* G` is strict
monoidal: the restriction of `V ⊗ W` is `res V ⊗ res W`, and of the unit is the unit, on the nose.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
@[instance_reducible]
def resFunctorMonoidal {k : Type u₁} [CommRing k] {G : Type u₂} {H : Type u₃} [Group G]
    [Group H] (f : H →* G) : (Rep.resFunctor.{u₁} (k := k) f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := by ext : 1; rfl
      μIso_hom_natural_right _ _ := by ext : 1; rfl
      associativity _ _ _ := by
        erw [Iso.refl_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.id_comp]
      left_unitality _ := by
        erw [Iso.refl_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.id_comp]
        ext : 1; rfl
      right_unitality _ := by
        erw [Iso.refl_hom, Iso.refl_hom, whiskerLeft_id, Category.id_comp, Category.id_comp]
        ext : 1; rfl }

/-- `I ↦ Rep(G)^{⊗I} = Rep(G^I)` as a strict functor `fSet ⥤ Cat`, for a constant group
scheme, given by an abstract group `G`: all representations of `G^I` are algebraic. `f : I → J`
restricts along `G^J → G^I`, `g ↦ g ∘ f` (tensor product along the fibres of `f`). For other affine
group schemes, such as those of the source, see `ComplementaryLemmas.algebraicRepPowersFunctor`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
def repPowersFunctor (k : Type u₁) [CommRing k] (G : Type u₂) [Group G] :
    FintypeCat.{u} ⥤ Cat.{u₁, max (u₁ + 1) u u₂} where
  obj I := Cat.of (Rep.{u₁} k (I → G))
  map f := (Rep.resFunctor
    { toFun := fun g i => g (f i), map_one' := rfl, map_mul' := fun _ _ => rfl }).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fSet-indexed diagram `I ↦ Rep(G)^{⊗I} = Rep(G^I)` of a constant group scheme as a
Mathlib pseudofunctor `fSet → Cat` (the strict functor `repPowersFunctor`, promoted by
`Functor.toPseudofunctor'`).
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
abbrev repPowers (k : Type u₁) [CommRing k] (G : Type u₂) [Group G] :
    Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{u₁, max (u₁ + 1) u u₂} :=
  (repPowersFunctor k G).toPseudofunctor'

/-- `Rep(G)^{⊗I} = Rep(G^I)` carries the tensor product of representations.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
instance repPowersMonoidal (k : Type u₁) [CommRing k] (G : Type u₂) [Group G]
    (I : LocallyDiscrete FintypeCat.{u}) : MonoidalCategory ((repPowers.{u} k G).obj I) :=
  inferInstanceAs (MonoidalCategory (Rep.{u₁} k (I.as → G)))

/-- The transition functors `Rep(G^I) ⥤ Rep(G^J)` of `I ↦ Rep(G)^{⊗I}` are (strict)
monoidal.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
instance repPowersMapMonoidal (k : Type u₁) [CommRing k] (G : Type u₂) [Group G]
    {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J) :
    ((repPowers.{u} k G).map f).toFunctor.Monoidal :=
  resFunctorMonoidal _

end GeometricLanglands

namespace ComplementaryLemmas

open GeometricLanglands

section LinearDiagram

/-- A diagram `I ↦ T(I)` of `k`-linear categories, indexed by the finite sets, is `k`-linear if its
transition functors are additive and `k`-linear. -/
class IsLinearDiagram (k : Type u₁) [CommRing k]
    (T : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v, w}) [∀ I, Preadditive (T.obj I)]
    [∀ I, Linear k (T.obj I)] : Prop where
  map_additive {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J) : (T.map f).toFunctor.Additive
  map_linear {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J) : (T.map f).toFunctor.Linear k

variable (k : Type u₁) [CommRing k] (G : Type u₂) [Group G]

/-- `Rep(G)^{⊗I} = Rep(G^I)` is preadditive. -/
instance repPowersPreadditive (I : LocallyDiscrete FintypeCat.{u}) :
    Preadditive ((repPowers.{u} k G).obj I) :=
  inferInstanceAs (Preadditive (Rep.{u₁} k (I.as → G)))

/-- `Rep(G)^{⊗I} = Rep(G^I)` is `k`-linear. -/
instance repPowersLinear (I : LocallyDiscrete FintypeCat.{u}) :
    Linear k ((repPowers.{u} k G).obj I) :=
  inferInstanceAs (Linear k (Rep.{u₁} k (I.as → G)))

/-- The tensor product of `Rep(G)^{⊗I}` is additive in each variable. -/
instance repPowersMonoidalPreadditive (I : LocallyDiscrete FintypeCat.{u}) :
    MonoidalPreadditive ((repPowers.{u} k G).obj I) :=
  inferInstanceAs (MonoidalPreadditive (Rep.{u₁} k (I.as → G)))

/-- The tensor product of `Rep(G)^{⊗I}` is `k`-linear in each variable. -/
instance repPowersMonoidalLinear (I : LocallyDiscrete FintypeCat.{u}) :
    MonoidalLinear k ((repPowers.{u} k G).obj I) :=
  inferInstanceAs (MonoidalLinear k (Rep.{u₁} k (I.as → G)))

instance repPowersIsLinearDiagram : IsLinearDiagram k (repPowers.{u} k G) where
  map_additive _ := inferInstanceAs (Rep.resFunctor _).Additive
  map_linear _ := inferInstanceAs ((Rep.resFunctor _).Linear k)

variable {k G} {H : Type u₃} [Group H] {I J : LocallyDiscrete FintypeCat.{u}}
  (f : (J.as → H) →* (I.as → G))

/-- Restriction along `f : H^J → G^I` is additive as a functor `Rep(G)^{⊗I} ⥤ Rep(H)^{⊗J}`. -/
instance repPowers_resFunctor_additive : @Functor.Additive ((repPowers.{u} k G).obj I)
    ((repPowers.{u} k H).obj J) (Cat.str _) (Cat.str _) _ _ (Rep.resFunctor f) :=
  inferInstanceAs (Rep.resFunctor f).Additive

/-- Restriction along `f : H^J → G^I` is `k`-linear as a functor `Rep(G)^{⊗I} ⥤ Rep(H)^{⊗J}`. -/
instance repPowers_resFunctor_linear : @Functor.Linear k _ ((repPowers.{u} k G).obj I)
    ((repPowers.{u} k H).obj J) (Cat.str _) (Cat.str _) _ _ _ _ (Rep.resFunctor f) :=
  inferInstanceAs ((Rep.resFunctor f).Linear k)

/-- Restriction along `f : H^J → G^I` preserves small colimits as a functor
`Rep(G)^{⊗I} ⥤ Rep(H)^{⊗J}`. -/
instance repPowers_resFunctor_preservesColimits :
    @PreservesColimitsOfSize.{u₁, u₁} ((repPowers.{u} k G).obj I) (Cat.str _)
      ((repPowers.{u} k H).obj J) (Cat.str _) (Rep.resFunctor f) :=
  inferInstanceAs (PreservesColimitsOfSize.{u₁, u₁} (Rep.resFunctor f))

end LinearDiagram

section AlgebraicPowers

variable (k : Type u₁) [CommRing k] (G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁})

/-- The projection `G^I → G` to the factor of `i ∈ I`. -/
def groupPowerEval {I : Type} (i : I) : LParameter.power G I ⟶ G where
  app R := GrpCat.ofHom (Pi.evalMonoidHom (fun _ : I => G.obj R) i)

/-- `I ↦ Rep(G)^{⊗I} = Rep(G^I)` as a strict functor `fSet ⥤ Cat`, for a group functor `G` over `k`,
such as an affine group scheme, and its algebraic representations; `f : I → J` restricts along
`G^J → G^I`, `g ↦ g ∘ f` (tensor product along the fibres of `f`).
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
def algebraicRepPowersFunctor : FintypeCat.{0} ⥤ Cat.{u₁, u₁ + 1} where
  obj I := Cat.of (GroupFunctor.Rep (LParameter.power G I))
  map f := (GroupFunctor.Rep.restrict (LParameter.reindex G f)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fSet-indexed diagram `I ↦ Rep(G)^{⊗I} = Rep(G^I)` of the algebraic representations of the
powers of a group functor `G`, as a Mathlib pseudofunctor `fSet → Cat`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
abbrev algebraicRepPowers : Pseudofunctor (LocallyDiscrete FintypeCat.{0}) Cat.{u₁, u₁ + 1} :=
  (algebraicRepPowersFunctor k G).toPseudofunctor'

/-- `Rep(G^I)` carries the tensor product of representations. -/
instance algebraicRepPowersMonoidal (I : LocallyDiscrete FintypeCat.{0}) :
    MonoidalCategory ((algebraicRepPowers k G).obj I) :=
  inferInstanceAs (MonoidalCategory (GroupFunctor.Rep (LParameter.power G I.as)))

/-- The transition functors `Rep(G^I) ⥤ Rep(G^J)` are monoidal. -/
instance algebraicRepPowersMapMonoidal {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J) :
    ((algebraicRepPowers k G).map f).toFunctor.Monoidal :=
  GroupFunctor.Rep.monoidalRestrict _

/-- `Rep(G^I)` is preadditive. -/
instance algebraicRepPowersPreadditive (I : LocallyDiscrete FintypeCat.{0}) :
    Preadditive ((algebraicRepPowers k G).obj I) :=
  inferInstanceAs (Preadditive (GroupFunctor.Rep (LParameter.power G I.as)))

/-- `Rep(G^I)` is `k`-linear. -/
instance algebraicRepPowersLinear (I : LocallyDiscrete FintypeCat.{0}) :
    Linear k ((algebraicRepPowers k G).obj I) :=
  inferInstanceAs (Linear k (GroupFunctor.Rep (LParameter.power G I.as)))

/-- The tensor product of `Rep(G^I)` is additive in each variable. -/
instance algebraicRepPowersMonoidalPreadditive (I : LocallyDiscrete FintypeCat.{0}) :
    MonoidalPreadditive ((algebraicRepPowers k G).obj I) :=
  inferInstanceAs (MonoidalPreadditive (GroupFunctor.Rep (LParameter.power G I.as)))

/-- The tensor product of `Rep(G^I)` is `k`-linear in each variable. -/
instance algebraicRepPowersMonoidalLinear (I : LocallyDiscrete FintypeCat.{0}) :
    MonoidalLinear k ((algebraicRepPowers k G).obj I) :=
  inferInstanceAs (MonoidalLinear k (GroupFunctor.Rep (LParameter.power G I.as)))

instance algebraicRepPowersIsLinearDiagram : IsLinearDiagram k (algebraicRepPowers k G) where
  map_additive _ := ⟨rfl⟩
  map_linear _ := ⟨fun _ _ => rfl⟩

end AlgebraicPowers

section Family

/-- A family of functors from a diagram `R` to a diagram `T` of `k`-linear categories over the
finite sets: a natural transformation from `R` to `T`. It consists of functors `R(I) ⥤ T(I)` that
are `k`-linear and preserve small colimits, and for every `f : I → J` of an invertible commutativity
datum of the square, compatible with the unitors `mapId` and compositors `mapComp` of the two
pseudofunctors.

For `R = algebraicRepPowers k G` and `T = (I ↦ C ⊗ H^{⊗I})` this is an `H`-family of functors
`Rep(G) → C`. The source works with DG categories; here `R(I)` and `T(I)` are ordinary `k`-linear
categories, and `T` is any diagram of `k`-linear categories and functors: the tensor product
`C ⊗ H^{⊗I}` is not formed, and the transition functors of `T` need not preserve colimits. The
transformation is written out by hand, since Mathlib's `Pseudofunctor.StrongTrans` needs both
pseudofunctors to land in one `Cat.{v, w}`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
structure DiagramFamily (k : Type u₁) [CommRing k]
    (R : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v', w'})
    (T : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v, w})
    [∀ I, Preadditive (R.obj I)] [∀ I, Linear k (R.obj I)] [IsLinearDiagram k R]
    [∀ I, Preadditive (T.obj I)] [∀ I, Linear k (T.obj I)] [IsLinearDiagram k T] where
  /-- The functor `R(I) ⥤ T(I)`. -/
  app (I : LocallyDiscrete FintypeCat.{u}) : R.obj I ⥤ T.obj I
  /-- The functors are additive. -/
  additive (I : LocallyDiscrete FintypeCat.{u}) : (app I).Additive := by infer_instance
  /-- The functors are `k`-linear. -/
  linear (I : LocallyDiscrete FintypeCat.{u}) : (app I).Linear k := by infer_instance
  /-- The functors preserve small colimits: direct sums and cokernels. -/
  preservesColimits (I : LocallyDiscrete FintypeCat.{u}) :
    PreservesColimitsOfSize.{u₁, u₁} (app I) := by infer_instance
  /-- The commutativity datum of the square of `f : I → J`. -/
  naturality {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J) :
    (R.map f).toFunctor ⋙ app J ≅ app I ⋙ (T.map f).toFunctor
  naturality_id (I : LocallyDiscrete FintypeCat.{u}) (V : R.obj I) :
    (naturality (𝟙 I)).hom.app V ≫ (T.mapId I).hom.toNatTrans.app ((app I).obj V) =
      (app I).map ((R.mapId I).hom.toNatTrans.app V)
  naturality_comp {I J K : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J) (g : J ⟶ K)
      (V : R.obj I) :
    (naturality (f ≫ g)).hom.app V ≫ (T.mapComp f g).hom.toNatTrans.app ((app I).obj V) =
      (app K).map ((R.mapComp f g).hom.toNatTrans.app V) ≫
        (naturality g).hom.app ((R.map f).toFunctor.obj V) ≫
          (T.map g).toFunctor.map ((naturality f).hom.app V)

/-- A family of actions: a family of functors between diagrams `R` and `T` of monoidal `k`-linear
categories with monoidal transition functors, whose components `R(I) ⥤ T(I)` and commutativity
isomorphisms are monoidal.

For `R = algebraicRepPowers k G` and `T(I) = End(C) ⊗ H^{⊗I}` this is an `H`-family of actions of
`Rep(G)` on `C`. So every `Rep(G^I)` acts `k`-linearly, and direct sums and cokernels of
representations act by those of their actions. What `DiagramFamily` says about its setting holds
here too. The unitors `T.mapId` and compositors `T.mapComp` of the target are not required to be
monoidal: that is a condition on the input `T`, not on the family, and for the targets built here
(strict functors, `Functor.toPseudofunctor'`) they are `eqToIso`s.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
structure DiagramAction (k : Type u₁) [CommRing k]
    (R : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v', w'})
    (T : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v, w})
    [∀ I, Preadditive (R.obj I)] [∀ I, Linear k (R.obj I)] [IsLinearDiagram k R]
    [∀ I, MonoidalCategory (R.obj I)]
    [∀ {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J), (R.map f).toFunctor.Monoidal]
    [∀ I, Preadditive (T.obj I)] [∀ I, Linear k (T.obj I)] [IsLinearDiagram k T]
    [∀ I, MonoidalCategory (T.obj I)]
    [∀ I, MonoidalPreadditive (T.obj I)] [∀ I, MonoidalLinear k (T.obj I)]
    [∀ {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J), (T.map f).toFunctor.Monoidal]
    extends DiagramFamily k R T where
  /-- The monoidal structure of `R(I) ⥤ T(I)`. -/
  monoidal (I : LocallyDiscrete FintypeCat.{u}) : (app I).Monoidal
  /-- The commutativity isomorphism of the square of `f : I → J` is monoidal. -/
  naturality_isMonoidal {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J) :
    letI := monoidal I
    letI := monoidal J
    NatTrans.IsMonoidal (naturality f).hom

variable {k : Type u₁} [CommRing k]
  {R : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v', w'}}
  {T : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v, w}}
  [∀ I, Preadditive (R.obj I)] [∀ I, Linear k (R.obj I)] [IsLinearDiagram k R]
  [∀ I, Preadditive (T.obj I)] [∀ I, Linear k (T.obj I)] [IsLinearDiagram k T]
  (A : DiagramFamily k R T) (I : LocallyDiscrete FintypeCat.{u})

instance diagramFamily_additive : (A.app I).Additive := A.additive I

instance diagramFamily_linear : (A.app I).Linear k := A.linear I

instance diagramFamily_preservesColimits : PreservesColimitsOfSize.{u₁, u₁} (A.app I) :=
  A.preservesColimits I

end Family

end ComplementaryLemmas

namespace GeometricLanglands

/-- An `H`-family of functors `Rep(G) → C` for a constant group scheme, given by an abstract group
`G`: a natural transformation from `I ↦ Rep(G)^{⊗I} = Rep(G^I)` to `T = (I ↦ C ⊗ H^{⊗I})`. The
general case is that of `ComplementaryLemmas.DiagramFamily`, with the algebraic representations
`ComplementaryLemmas.algebraicRepPowers` of a group functor.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
abbrev HFamily (k : Type u₁) [CommRing k] (G : Type u₂) [Group G]
    (T : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v, w}) [∀ I, Preadditive (T.obj I)]
    [∀ I, Linear k (T.obj I)] [ComplementaryLemmas.IsLinearDiagram k T] :=
  ComplementaryLemmas.DiagramFamily k (repPowers k G) T

/-- An `H`-family of actions of `Rep(G)` on `C` for a constant group scheme, given by an abstract
group `G`. The general case is that of `ComplementaryLemmas.DiagramAction`, with the algebraic
representations `ComplementaryLemmas.algebraicRepPowers` of a group functor.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
abbrev HFamilyOfActions (k : Type u₁) [CommRing k] (G : Type u₂) [Group G]
    (T : Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{v, w}) [∀ I, Preadditive (T.obj I)]
    [∀ I, Linear k (T.obj I)] [ComplementaryLemmas.IsLinearDiagram k T] [∀ I, MonoidalCategory (T.obj I)]
    [∀ I, MonoidalPreadditive (T.obj I)] [∀ I, MonoidalLinear k (T.obj I)]
    [∀ {I J : LocallyDiscrete FintypeCat.{u}} (f : I ⟶ J), (T.map f).toFunctor.Monoidal] :=
  ComplementaryLemmas.DiagramAction k (repPowers k G) T

/-- `I ↦ D ⊗ (Vect^X)^{⊗I} = Fun(Π₁(X^I), D)` as a strict functor `fSet ⥤ Cat`;
`f : I → J` pulls back along the diagonal `X^J → X^I`, `x ↦ x ∘ f`. `X^∅` is a point.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
def bettiPowersFunctor (X : Type u₃) [TopologicalSpace X] (D : Type u₄) [Category.{v} D] :
    FintypeCat.{u} ⥤ Cat.{max u u₃ v, max u u₃ u₄ v} where
  obj I := Cat.of (FundamentalGroupoid (I → X) ⥤ D)
  map f := ((Functor.whiskeringLeft _ _ D).obj
    (FundamentalGroupoid.map ⟨fun x i => x (f i), by fun_prop⟩)).toCatHom
  map_id I := by
    apply Cat.ext
    change (Functor.whiskeringLeft _ _ D).obj (FundamentalGroupoid.map (ContinuousMap.id _)) = _
    rw [FundamentalGroupoid.map_id]
    rfl
  map_comp {I J K} f g := by
    apply Cat.ext
    change (Functor.whiskeringLeft _ _ D).obj (FundamentalGroupoid.map
      ((⟨fun x i => x (f i), by fun_prop⟩ : C(J → X, I → X)).comp
        (⟨fun x j => x (g j), by fun_prop⟩ : C(K → X, J → X)))) = _
    rw [FundamentalGroupoid.map_comp]
    rfl

/-- The fSet-indexed diagram `I ↦ D ⊗ (Vect^X)^{⊗I} = Fun(Π₁(X^I), D)` as a Mathlib
pseudofunctor `fSet → Cat` (the strict functor `bettiPowersFunctor`, promoted by
`Functor.toPseudofunctor'`).
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
abbrev bettiPowers (X : Type u₃) [TopologicalSpace X] (D : Type u₄) [Category.{v} D] :
    Pseudofunctor (LocallyDiscrete FintypeCat.{u}) Cat.{max u u₃ v, max u u₃ u₄ v} :=
  (bettiPowersFunctor X D).toPseudofunctor'

end GeometricLanglands

namespace ComplementaryLemmas

open GeometricLanglands

section Endofunctors

attribute [local instance] endofunctorMonoidalCategory

variable (k : Type u₁) [CommRing k] (C : Type u₄) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The endofunctors of a `k`-linear category `C` that are `k`-linear and preserve small
colimits. -/
def linearCocontinuousEndofunctors : ObjectProperty (C ⥤ C) :=
  linearEndofunctor k C ⊓ cocontinuousEndofunctors C

/-- `End(C)`: the category of the endofunctors of a `k`-linear category `C` that are `k`-linear and
preserve small colimits. -/
abbrev LinearCocontinuousEndofunctor : Type (max u₄ v) :=
  (linearCocontinuousEndofunctors k C).FullSubcategory

instance linearCocontinuousEndofunctors_isMonoidal :
    (linearCocontinuousEndofunctors k C).IsMonoidal where
  prop_unit := ⟨(linearEndofunctor k C).prop_unit, inferInstanceAs (PreservesColimits (𝟭 C))⟩
  prop_tensor F G hF hG := by
    have : PreservesColimits F := hF.2
    have : PreservesColimits G := hG.2
    exact ⟨(linearEndofunctor k C).prop_tensor hF.1 hG.1,
      inferInstanceAs (PreservesColimits (F ⋙ G))⟩

/-- `End(C)` is monoidal under composition, `F ⊗ F' = F ⋙ F'`. -/
instance linearCocontinuousEndofunctorMonoidal :
    MonoidalCategory (LinearCocontinuousEndofunctor k C) :=
  inferInstance

instance linearCocontinuousEndofunctor_monoidalPreadditive :
    MonoidalPreadditive (LinearCocontinuousEndofunctor k C) where
  whiskerLeft_zero := by
    intros
    ext p
    rfl
  zero_whiskerRight {F _ _} := by
    have := F.property.1.1
    ext p
    exact F.obj.map_zero _ _
  whiskerLeft_add _ _ := by
    ext p
    rfl
  add_whiskerRight {F _ _} _ _ := by
    have := F.property.1.1
    ext p
    exact F.obj.map_add

instance linearCocontinuousEndofunctor_monoidalLinear :
    MonoidalLinear k (LinearCocontinuousEndofunctor k C) where
  whiskerLeft_smul _ _ _ _ _ := by
    ext p
    rfl
  smul_whiskerRight _ _ _ _ F := by
    have := F.property.1.1
    have := F.property.1.2
    ext p
    exact F.obj.map_smul _ _

end Endofunctors

section BettiPowers

variable (k : Type u₁) [CommRing k] (X : Type u₃) [TopologicalSpace X] (D : Type u₄)
  [Category.{v} D]

/-- `Fun(Π₁(X^I), D)` is monoidal pointwise. -/
instance bettiPowersMonoidal [MonoidalCategory D] (I : LocallyDiscrete FintypeCat.{u}) :
    MonoidalCategory ((bettiPowers.{u} X D).obj I) :=
  inferInstanceAs (MonoidalCategory (FundamentalGroupoid (I.as → X) ⥤ D))

/-- The pullbacks along the diagonals `X^J → X^I` are monoidal. -/
instance bettiPowersMapMonoidal [MonoidalCategory D] {I J : LocallyDiscrete FintypeCat.{u}}
    (f : I ⟶ J) : ((bettiPowers.{u} X D).map f).toFunctor.Monoidal :=
  Functor.Monoidal.whiskeringLeft D _

/-- `Fun(Π₁(X^I), D)` is preadditive pointwise. -/
instance bettiPowersPreadditive [Preadditive D] (I : LocallyDiscrete FintypeCat.{u}) :
    Preadditive ((bettiPowers.{u} X D).obj I) :=
  inferInstanceAs (Preadditive (FundamentalGroupoid (I.as → X) ⥤ D))

/-- `Fun(Π₁(X^I), D)` is `k`-linear pointwise. -/
instance bettiPowersLinear [Preadditive D] [Linear k D] (I : LocallyDiscrete FintypeCat.{u}) :
    Linear k ((bettiPowers.{u} X D).obj I) :=
  inferInstanceAs (Linear k (FundamentalGroupoid (I.as → X) ⥤ D))

instance bettiPowersIsLinearDiagram [Preadditive D] [Linear k D] :
    IsLinearDiagram k (bettiPowers.{u} X D) where
  map_additive _ := ⟨rfl⟩
  map_linear _ := ⟨fun _ _ => rfl⟩

instance bettiPowers_monoidalPreadditive [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] (I : LocallyDiscrete FintypeCat.{u}) :
    MonoidalPreadditive ((bettiPowers.{u} X D).obj I) where
  whiskerLeft_zero := NatTrans.ext (funext fun _ => MonoidalPreadditive.whiskerLeft_zero)
  zero_whiskerRight := NatTrans.ext (funext fun _ => MonoidalPreadditive.zero_whiskerRight)
  whiskerLeft_add _ _ := NatTrans.ext (funext fun _ => MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight _ _ := NatTrans.ext (funext fun _ => MonoidalPreadditive.add_whiskerRight _ _)

instance bettiPowers_monoidalLinear [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] (I : LocallyDiscrete FintypeCat.{u}) :
    MonoidalLinear k ((bettiPowers.{u} X D).obj I) where
  whiskerLeft_smul _ _ _ _ _ :=
    NatTrans.ext (funext fun _ => MonoidalLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ :=
    NatTrans.ext (funext fun _ => MonoidalLinear.smul_whiskerRight _ _ _)

end BettiPowers

end ComplementaryLemmas

namespace GeometricLanglands

/-- An action of `Rep(G)^{⊗X}` on a `k`-linear category `C` (Betti context, `X` a space): a
compatible family of monoidal functors
`Rep(G)^{⊗I} ⥤ End(C) ⊗ (Vect^X)^{⊗I} = Fun(Π₁(X^I), End(C))`, `I ∈ fSet`, that are `k`-linear and
preserve small colimits. `G` is a group functor over `k`, such as an affine group scheme, and
`Rep(G)^{⊗I} = Rep(G^I)` consists of the algebraic representations of `G^I`. `End(C)` consists of
the endofunctors of `C` that are `k`-linear and preserve small colimits, monoidal under composition
(`F ⊗ F' = F ⋙ F'`); the transition functors are the pullbacks along `X^J → X^I`.

In the source `C` is a DG category and `X` a connected space with all its homotopy groups; here `C`
is an ordinary `k`-linear category, so that only the fundamental groupoids of the `X^I` enter, and
`X` is any topological space.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
abbrev AlgebraicBettiAction (k : Type u₁) [CommRing k] (G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁})
    (X : Type u₃) [TopologicalSpace X] (C : Type u₄) [Category.{v} C] [Preadditive C]
    [Linear k C] :=
  ComplementaryLemmas.DiagramAction k (ComplementaryLemmas.algebraicRepPowers k G)
    (bettiPowers X (ComplementaryLemmas.LinearCocontinuousEndofunctor k C))

/-- An action of `Rep(G)^{⊗X}` on a `k`-linear category `C` (Betti context, `X` a space) for a
constant group scheme, given by an abstract group `G`, all of whose representations are algebraic.
For other affine group schemes, such as the reductive groups of the source, see
`AlgebraicBettiAction`, which says what the action consists of.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
abbrev BettiAction (k : Type u₁) [CommRing k] (G : Type u₂) [Group G] (X : Type u₃)
    [TopologicalSpace X] (C : Type u₄) [Category.{v} C] [Preadditive C] [Linear k C] :=
  HFamilyOfActions k G (bettiPowers.{u} X (ComplementaryLemmas.LinearCocontinuousEndofunctor k C))

/-- Nilpotent sheaves: the full subcategory of the automorphic category `A = Shv(Bun_G)` on the
objects whose singular support `SS F ⊆ Λ = T*Bun_G` lies in the nilpotent cone `N = Nilp`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
def nilpotentSheaves {A : Type u₁} [Category.{v} A] {Λ : Type u₂} (SS : A → Set Λ)
    (N : Set Λ) : ObjectProperty A :=
  fun F => SS F ⊆ N

/-- The sheaf-theoretic context of the automorphic category, Betti or étale.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
inductive SheafContext
  /-- The Betti context (sheaves of vector spaces for the analytic topology). -/
  | betti
  /-- The étale context (`ℓ`-adic sheaves). -/
  | etale

/-- The projection onto `P` on the side `s` exists: on the Betti side the inclusion `ι` of `P` has a
left adjoint (`ι` is a right adjoint), on the étale side a right adjoint (`ι` is a left adjoint).
Nothing is asked of the other side.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje,
rt-con-spectral-projection-functor-p-p-spec. -/
def ProjectorExists {A : Type u₁} [Category.{v} A] (P : ObjectProperty A) : SheafContext → Prop
  | .betti => P.ι.IsRightAdjoint
  | .etale => P.ι.IsLeftAdjoint

/-- The projection `A ⥤ P` on the side `s`: the left adjoint of the inclusion on the Betti side, its
right adjoint on the étale side.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje,
rt-con-spectral-projection-functor-p-p-spec. -/
def projector {A : Type u₁} [Category.{v} A] (P : ObjectProperty A) :
    (s : SheafContext) → ProjectorExists P s → A ⥤ P.FullSubcategory
  | .betti, h => haveI : P.ι.IsRightAdjoint := h; P.ι.leftAdjoint
  | .etale, h => haveI : P.ι.IsLeftAdjoint := h; P.ι.rightAdjoint

/-- The Beilinson nilpotent projection used as spectral projector: in the Betti context the left
adjoint of the inclusion `ι` of nilpotent sheaves, in the étale context its right adjoint. Only the
adjoint that the context uses is asked to exist (`h`): for étale sheaves `ι` has no left adjoint
with values in sheaves. That the right adjoint is the spectral projector in the étale context is a
conjecture of the source.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
def nilpotentProjection {A : Type u₁} [Category.{v} A] {Λ : Type u₂} (SS : A → Set Λ)
    (N : Set Λ) (s : SheafContext) (h : ProjectorExists (nilpotentSheaves SS N) s) :
    A ⥤ (nilpotentSheaves SS N).FullSubcategory :=
  projector (nilpotentSheaves SS N) s h

end GeometricLanglands

end
