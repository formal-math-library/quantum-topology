import Canon.Lemmas.ComplementaryLemmas.BettiAction.Action
import Canon.Lemmas.ComplementaryLemmas.Semisimple.Cocontinuous
import Canon.Lemmas.ComplementaryLemmas.TorsionModules
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Comma.Arrow

universe u₁ u₂ u₃ u₄ v w

open CategoryTheory MonoidalCategory

noncomputable section

namespace GeometricLanglands

open Limits Published2

section RepPowers

section Algebraic

variable {k : Type u₁} [CommRing k] {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}}

/-- The fold map `{0, 1} → {0}` sends the external product `V ⊠ W ∈ Rep(G²)` to the tensor
product `V ⊗ W ∈ Rep(G)` (restriction to the diagonal), i.e. `Rep(G)^{⊗2} → Rep(G)` is `⊗`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem algebraicRepPowers_map_fold_external (V W : GroupFunctor.Rep G) (R : CommAlgCat.{u₁} k)
    (g : FintypeCat.of (Fin 1) → G.obj R) :
    (((ComplementaryLemmas.algebraicRepPowers k G).map
        (FintypeCat.homMk fun _ : Fin 2 => (0 : Fin 1)).toLoc).toFunctor.obj
      (show (ComplementaryLemmas.algebraicRepPowers k G).obj ⟨FintypeCat.of (Fin 2)⟩ from
        ((GroupFunctor.Rep.externalProduct (ComplementaryLemmas.groupPowerEval k G (0 : Fin 2))
          (ComplementaryLemmas.groupPowerEval k G (1 : Fin 2))).obj V).obj W)).act R g =
      (V ⊗ W).act R (g (0 : Fin 1)) :=
  rfl

/-- Degenerate: `Rep(G)^{⊗∅} = Vect`: every representation of `G^∅` is trivial.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem algebraicRepPowers_empty_trivial
    (V : (ComplementaryLemmas.algebraicRepPowers k G).obj ⟨FintypeCat.of PEmpty⟩) (R : CommAlgCat.{u₁} k)
    (g : PEmpty → G.obj R) : V.act R g = 1 := by
  rw [Subsingleton.elim g 1]
  exact map_one (V.act R)

/-- Characterisation: for the constant group scheme of an abstract group `Γ`, `Rep(Γ^I)` consists of
all representations of `Γ^I`: taking points is an equivalence of `Rep(G)^{⊗I}` with `repPowers`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem isEquivalence_pointsPowers_constant (Γ : Type u₁) [Group Γ]
    (I : LocallyDiscrete FintypeCat.{0}) :
    (ComplementaryLemmas.pointsPowers (ComplementaryLemmas.constantGroup k Γ) I).IsEquivalence :=
  inferInstanceAs (ComplementaryLemmas.pointsFunctor
    (ComplementaryLemmas.constantGroup k (I.as → Γ))).IsEquivalence

end Algebraic

variable {k : Type u₁} [CommRing k] {G : Type u₂} [Group G]

/-- The fold map `{0, 1} → {0}` sends the external product `V ⊠ W ∈ Rep(G²)` to the tensor
product `V ⊗ W ∈ Rep(G)` (restriction to the diagonal), i.e. `Rep(G)^{⊗2} → Rep(G)` is `⊗`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem repPowers_map_fold_external (V W : Rep.{u₁} k G) (g : FintypeCat.of (Fin 1) → G) :
    (((repPowers.{0} k G).map (FintypeCat.homMk fun _ : Fin 2 => (0 : Fin 1)).toLoc).toFunctor.obj
      (show (repPowers.{0} k G).obj ⟨FintypeCat.of (Fin 2)⟩ from
        Rep.of (Representation.tprod (V.ρ.comp (Pi.evalMonoidHom (fun _ : Fin 2 => G) 0))
          (W.ρ.comp (Pi.evalMonoidHom (fun _ : Fin 2 => G) 1))))).ρ g =
      (V ⊗ W).ρ (g (0 : Fin 1)) :=
  rfl

/-- Degenerate: `Rep(G)^{⊗∅} = Vect`: every representation of `G^∅` is trivial.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem repPowers_empty_trivial (V : (repPowers.{0} k G).obj ⟨FintypeCat.of PEmpty⟩) :
    ∀ g, V.ρ g = 1 := by
  intro g
  rw [Subsingleton.elim g 1, map_one]

end RepPowers

end GeometricLanglands

namespace ComplementaryLemmas

universe v' w'

open GeometricLanglands Limits Published2

section Family

variable {k : Type u₁} [CommRing k]
  {R : Pseudofunctor (LocallyDiscrete FintypeCat.{0}) Cat.{v', w'}} [∀ I, Preadditive (R.obj I)]
  [∀ I, Linear k (R.obj I)] [IsLinearDiagram k R]
  {T : Pseudofunctor (LocallyDiscrete FintypeCat.{0}) Cat.{v, w}} [∀ I, Preadditive (T.obj I)]
  [∀ I, Linear k (T.obj I)] [IsLinearDiagram k T]

/-- Characterisation: the commutativity datum of an `H`-family at `𝟙 I`, followed by the unitor
`T(𝟙) ≅ 𝟭` of the target, is the identity (`Rep(G)^{⊗I}` has a strict unitor).
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem DiagramFamily.naturality_id_comp_mapId {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}}
    (A : DiagramFamily k (algebraicRepPowers k G) T) (I : LocallyDiscrete FintypeCat.{0})
    (V : (algebraicRepPowers k G).obj I) :
    (A.naturality (𝟙 I)).hom.app V ≫ (T.mapId I).hom.toNatTrans.app ((A.app I).obj V) = 𝟙 _ :=
  (A.naturality_id I V).trans ((A.app I).map_id V)

/-- Characterisation: the commutativity datum at `f ≫ g`, followed by the compositor
`T(f ≫ g) ≅ T(f) ⋙ T(g)`, is the pasting of the data at `f` and at `g`.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem DiagramFamily.naturality_comp_comp_mapComp {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}}
    (A : DiagramFamily k (algebraicRepPowers k G) T) {I J K : LocallyDiscrete FintypeCat.{0}}
    (f : I ⟶ J) (g : J ⟶ K) (V : (algebraicRepPowers k G).obj I) :
    (A.naturality (f ≫ g)).hom.app V ≫ (T.mapComp f g).hom.toNatTrans.app ((A.app I).obj V) =
      (A.naturality g).hom.app (((algebraicRepPowers k G).map f).toFunctor.obj V) ≫
        (T.map g).toFunctor.map ((A.naturality f).hom.app V) :=
  (A.naturality_comp f g V).trans (by
    rw [show (A.app K).map (((algebraicRepPowers k G).mapComp f g).hom.toNatTrans.app V) = 𝟙 _ from
      (A.app K).map_id _]
    exact Category.id_comp _)

/-- Characterisation: an `H`-family of functors sends the zero representation to zero; the family
that sends every representation to one nonzero object is none.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem DiagramFamily.isZero_app (A : DiagramFamily k R T) (I : LocallyDiscrete FintypeCat.{0})
    {V : R.obj I} (hV : IsZero V) : IsZero ((A.app I).obj V) :=
  (A.app I).map_isZero hV

/-- Characterisation: an `H`-family of functors is `k`-linear on morphisms.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem DiagramFamily.map_smul_add (A : DiagramFamily k R T) (I : LocallyDiscrete FintypeCat.{0})
    {V W : R.obj I} (r : k) (f g : V ⟶ W) :
    (A.app I).map (r • f + g) = r • (A.app I).map f + (A.app I).map g := by
  rw [Functor.map_add, Functor.map_smul]

/-- Characterisation: an `H`-family of functors sends the direct sum of any (small) set of
representations to the direct sum of their images.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem DiagramFamily.nonempty_isColimit_directSum (A : DiagramFamily k R T)
    (I : LocallyDiscrete FintypeCat.{0}) {J : Type u₁} {V : J → R.obj I} {P : R.obj I}
    {ι : ∀ j, V j ⟶ P} (h : IsColimit (Cofan.mk P ι)) :
    Nonempty (IsColimit (Cofan.mk ((A.app I).obj P) fun j => (A.app I).map (ι j))) :=
  ⟨isColimitCofanMkObjOfIsColimit (A.app I) V ι h⟩

/-- Characterisation: an `H`-family of functors sends the cokernel of a morphism of representations
to the cokernel of its image.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem DiagramFamily.nonempty_isColimit_cokernel (A : DiagramFamily k R T)
    (I : LocallyDiscrete FintypeCat.{0}) {V W Q : R.obj I} {f : V ⟶ W} {p : W ⟶ Q}
    {h : f ≫ p = 0} (hp : IsColimit (CokernelCofork.ofπ p h)) :
    Nonempty (IsColimit (CokernelCofork.ofπ ((A.app I).map p)
      (by rw [← Functor.map_comp, h, Functor.map_zero] : (A.app I).map f ≫ (A.app I).map p = 0))) :=
  have := PreservesColimitsOfSize.preservesFiniteColimits (A.app I)
  ⟨CokernelCofork.mapIsColimit _ hp (A.app I)⟩

/-- Characterisation: for a finite group `G` whose order is invertible in the field `k` (semisimple
representations, as in the source) the condition of an `H`-family on colimits is one on direct sums:
an additive functor on `Rep(G)^{⊗I}` that preserves direct sums preserves all small colimits.
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem preservesColimits_repPowers_of_directSums {k : Type u₁} [Field k] {G : Type u₂} [Group G]
    [Finite G] (hG : (Nat.card G : k) ≠ 0) (I : LocallyDiscrete FintypeCat.{0}) {D : Type w}
    [Category.{v} D] [Preadditive D] (F : (repPowers.{0} k G).obj I ⥤ D) [F.Additive]
    [∀ J : Type u₁, PreservesColimitsOfShape (Discrete J) F] :
    PreservesColimitsOfSize.{u₁, u₁} F := by
  have : NeZero (Nat.card (I.as → G) : k) := ⟨by
    rw [Nat.card_fun, Nat.cast_pow]
    exact pow_ne_zero _ hG⟩
  let F' : Rep.{u₁} k (I.as → G) ⥤ D := F
  have : F'.Additive := inferInstanceAs F.Additive
  have (J : Type u₁) : PreservesColimitsOfShape (Discrete J) F' :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) F)
  exact preservesColimits_of_isSplitMono F' fun _ _ f _ => isSplitMono_rep f

/-- Non-vacuity: `Rep(G)` is a `Rep(G)`-family of functors `Rep(G) → Vect` (the identity family).
See more: agkrrv-restricted-variation, §8.4.6, unnumbered.
Catalogue: rt-def-h-family-functors-rep-c. -/
theorem DiagramFamily.nonempty_id (G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}) :
    Nonempty (DiagramFamily k (algebraicRepPowers k G) (algebraicRepPowers k G)) :=
  ⟨{ app := fun _ => 𝟭 _
     naturality := fun _ => Iso.refl _
     naturality_id := fun _ _ => rfl
     naturality_comp := fun _ _ _ => rfl }⟩

variable [∀ I, MonoidalCategory (R.obj I)]
  [∀ {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J), (R.map f).toFunctor.Monoidal]
  [∀ I, MonoidalCategory (T.obj I)] [∀ I, MonoidalPreadditive (T.obj I)]
  [∀ I, MonoidalLinear k (T.obj I)]
  [∀ {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J), (T.map f).toFunctor.Monoidal]

/-- Characterisation: each component of an `H`-family of actions sends the unit representation
to the unit of `End(C) ⊗ H^{⊗I}`.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
theorem DiagramAction.nonempty_unitIso (A : DiagramAction k R T)
    (I : LocallyDiscrete FintypeCat.{0}) :
    Nonempty ((A.app I).obj (𝟙_ _) ≅ 𝟙_ (T.obj I)) :=
  letI := A.monoidal I
  ⟨(Functor.Monoidal.εIso (A.app I)).symm⟩

/-- Characterisation: each component of an `H`-family of actions carries `V ⊗ W` to the product
of the images of `V` and `W`.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
theorem DiagramAction.nonempty_tensorIso (A : DiagramAction k R T)
    (I : LocallyDiscrete FintypeCat.{0}) (V W : R.obj I) :
    Nonempty ((A.app I).obj (V ⊗ W) ≅ (A.app I).obj V ⊗ (A.app I).obj W) :=
  letI := A.monoidal I
  ⟨(Functor.Monoidal.μIso (A.app I) V W).symm⟩

/-- Non-vacuity: the identity family of `I ↦ Rep(G)^{⊗I} = Rep(G^I)` is an `H`-family of actions.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
theorem DiagramAction.nonempty_id (G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}) :
    Nonempty (DiagramAction k (algebraicRepPowers k G) (algebraicRepPowers k G)) :=
  ⟨{ app := fun _ => 𝟭 _
     naturality := fun _ => Iso.refl _
     naturality_id := fun _ _ => rfl
     naturality_comp := fun _ _ _ => rfl
     monoidal := fun _ => inferInstanceAs (𝟭 _).Monoidal
     naturality_isMonoidal := fun _ => { } }⟩

/-- Degenerate: `Rep(G)^{⊗∅} = Vect` and `End(C) ⊗ H^{⊗∅} = End(C)`: a trivial representation of
`G^I` acts through the `∅`-component, i.e. as the image under `T(∅ → I)` of the action of the
same vector space, as a representation of `G^∅ = 1`.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
theorem DiagramAction.nonempty_app_trivial_iso {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}}
    (A : DiagramAction k (algebraicRepPowers k G) T) (I : FintypeCat.{0}) (V : Type u₁)
    [AddCommGroup V] [Module k V] :
    Nonempty ((A.app ⟨I⟩).obj (GroupFunctor.Rep.trivial (LParameter.power G I) V) ≅
      (T.map (FintypeCat.homMk (fun x : PEmpty => x.elim) : FintypeCat.of PEmpty ⟶ I).toLoc
        ).toFunctor.obj ((A.app ⟨FintypeCat.of PEmpty⟩).obj
          (GroupFunctor.Rep.trivial (LParameter.power G PEmpty) V))) :=
  ⟨(A.naturality (FintypeCat.homMk (fun x : PEmpty => x.elim) : FintypeCat.of PEmpty ⟶ I).toLoc
    ).app (GroupFunctor.Rep.trivial (LParameter.power G PEmpty) V)⟩

/-- Characterisation: the comparison isomorphism of an `H`-family of actions at `V ⊗ W` is the
tensor product of the comparisons at `V` and at `W`, conjugated by the tensorators.
See more: agkrrv-restricted-variation, §8.4.1, unnumbered.
Catalogue: rt-def-h-family-actions-rep-c. -/
theorem DiagramAction.naturality_app_tensor (A : DiagramAction k R T)
    {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J) (V W : R.obj I) :
    letI := A.monoidal I
    letI := A.monoidal J
    (A.naturality f).hom.app (V ⊗ W) =
      inv (Functor.LaxMonoidal.μ ((R.map f).toFunctor ⋙ A.app J) V W) ≫
        ((A.naturality f).hom.app V ⊗ₘ (A.naturality f).hom.app W) ≫
          Functor.LaxMonoidal.μ (A.app I ⋙ (T.map f).toFunctor) V W := by
  let := A.monoidal I
  let := A.monoidal J
  have h : NatTrans.IsMonoidal (A.naturality f).hom := A.naturality_isMonoidal f
  rw [← h.tensor V W, IsIso.inv_hom_id_assoc]

end Family

end ComplementaryLemmas

namespace GeometricLanglands

open Limits Published2

section Betti

/-- Along the fold map `{0, 1} → {0}` a local system on `X²` is pulled back along the
diagonal `X → X²`, `y ↦ (y, y)`.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
theorem bettiPowers_map_fold {X : Type u₃} [TopologicalSpace X] {D : Type u₄} [Category.{v} D]
    (F : (bettiPowers.{0} X D).obj ⟨FintypeCat.of (Fin 2)⟩) (y : FintypeCat.of (Fin 1) → X) :
    (((bettiPowers.{0} X D).map (FintypeCat.homMk fun _ : Fin 2 => (0 : Fin 1)).toLoc).toFunctor.obj
        F).obj (FundamentalGroupoid.mk y) =
      F.obj (FundamentalGroupoid.mk fun _ => y (0 : Fin 1)) :=
  rfl

/-- Degenerate: `X^∅` is a point, so for `X = ∅` the `∅`-component `Fun(Π₁(X^∅), D)` is `D`, not
trivial: functors with values `true` and `false` in `D = Discrete Bool` are not isomorphic.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
theorem bettiPowers_empty_nontrivial
    (F F' : (bettiPowers.{0} PEmpty.{1} (Discrete Bool)).obj ⟨FintypeCat.of PEmpty⟩)
    (hF : ∀ x, F.obj x = ⟨true⟩) (hF' : ∀ x, F'.obj x = ⟨false⟩) : IsEmpty (F ≅ F') := by
  refine ⟨fun e => ?_⟩
  have h := Discrete.eq_of_hom (e.hom.app default)
  simp only [hF, hF', Bool.true_eq_false] at h

variable {k : Type u₁} [CommRing k] {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}} {X : Type u₃}
  [TopologicalSpace X] {C : Type u₄} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Characterisation: in a Betti action the unit representation acts at every point of `X^I` by
the identity functor of `C`.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
theorem AlgebraicBettiAction.nonempty_unit_app (A : AlgebraicBettiAction k G X C)
    (I : LocallyDiscrete FintypeCat.{0}) (x : FundamentalGroupoid (I.as → X)) :
    Nonempty ((((A.app I).obj (𝟙_ _)).obj x).obj ≅ 𝟭 C) := by
  obtain ⟨e⟩ := ComplementaryLemmas.DiagramAction.nonempty_unitIso A I
  exact ⟨(ObjectProperty.ι _).mapIso (e.app x)⟩

/-- Characterisation: in a Betti action `V ⊗ W` acts at `x ∈ X^I` by the composite of the actions
of `V` and `W` (`End(C)` is monoidal under composition).
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
theorem AlgebraicBettiAction.nonempty_tensor_app (A : AlgebraicBettiAction k G X C)
    (I : LocallyDiscrete FintypeCat.{0}) (V W : (ComplementaryLemmas.algebraicRepPowers k G).obj I)
    (x : FundamentalGroupoid (I.as → X)) :
    Nonempty ((((A.app I).obj (V ⊗ W)).obj x).obj ≅
      (((A.app I).obj V).obj x).obj ⋙ (((A.app I).obj W).obj x).obj) := by
  obtain ⟨e⟩ := ComplementaryLemmas.DiagramAction.nonempty_tensorIso A I V W
  exact ⟨(ObjectProperty.ι _).mapIso (e.app x)⟩

/-- Characterisation: in a Betti action the zero representation acts by zero: it sends every object
of `C` to a zero object, at every point of `X^I`. So the action in which every representation acts
by the identity is none, unless `C` is zero.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
theorem AlgebraicBettiAction.isZero_app_obj (A : AlgebraicBettiAction k G X C)
    (I : LocallyDiscrete FintypeCat.{0}) {V : (ComplementaryLemmas.algebraicRepPowers k G).obj I}
    (hV : IsZero V) (x : FundamentalGroupoid (I.as → X)) (c : C) :
    IsZero ((((A.app I).obj V).obj x).obj.obj c) :=
  (IsZero.iff_id_eq_zero _).2
    (congrArg (fun f => (f.app x).hom.app c) ((A.isZero_app I hV).eq_of_src (𝟙 _) 0))

/-- Characterisation: in a Betti action every representation acts, at every point of `X^I`, by an
additive endofunctor of `C`: the sum of two morphisms goes to the sum of their images.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
theorem AlgebraicBettiAction.map_smul_add (A : AlgebraicBettiAction k G X C)
    (I : LocallyDiscrete FintypeCat.{0}) (V : (ComplementaryLemmas.algebraicRepPowers k G).obj I)
    (x : FundamentalGroupoid (I.as → X)) {c d : C} (r : k) (f g : c ⟶ d) :
    (((A.app I).obj V).obj x).obj.map (r • f + g) =
      r • (((A.app I).obj V).obj x).obj.map f + (((A.app I).obj V).obj x).obj.map g := by
  have := (((A.app I).obj V).obj x).property.1.1
  have := (((A.app I).obj V).obj x).property.1.2
  rw [Functor.map_add, Functor.map_smul]

/-- Example: along a local system `σ` on `X` with group `G(k)`, `Rep(G)` acts on modules. At every
point of `X^I` a representation `V` of `G^I` acts by `− ⊗ V`, and a path acts by its monodromy.
See more: agkrrv-restricted-variation, §0.6.1, unnumbered.
Catalogue: rt-def-action-rep-x-dg-category-betti-context. -/
theorem AlgebraicBettiAction.exists_localSystem
    (σ : FundamentalGroupoid X ⥤ SingleObj (ComplementaryLemmas.PointGroup G)) :
    ∃ A : AlgebraicBettiAction k G X (ModuleCat.{u₁} k), ∀ (I : LocallyDiscrete FintypeCat.{0})
      (V : GroupFunctor.Rep (ComplementaryLemmas.LParameter.power G I.as)),
      ∃ e : ∀ x : FundamentalGroupoid (I.as → X),
        (((A.app I).obj V).obj x).obj ≅ tensorRight (ModuleCat.of k V),
        ∀ (x y : FundamentalGroupoid (I.as → X)) (p : x ⟶ y) (M : ModuleCat.{u₁} k),
          (((A.app I).obj V).map p).hom.app M ≫ (e y).hom.app M = (e x).hom.app M ≫
            M ◁ ModuleCat.ofHom (ComplementaryLemmas.pointsRepresentation V fun i => σ.map
              ((FundamentalGroupoid.map (⟨fun x => x i, continuous_apply i⟩ : C(I.as → X, X))).map
                p)) :=
  ⟨ComplementaryLemmas.algebraicLocalSystemAction σ, fun _ _ => ⟨fun _ => Iso.refl _, fun _ _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩

end Betti

section Nilpotent

variable {A : Type u₁} [Category.{v} A] {Λ : Type u₂} (SS : A → Set Λ) (N : Set Λ)

/-- Degenerate: an object with empty singular support (e.g. the zero sheaf) is nilpotent.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
theorem nilpotentSheaves_of_eq_empty (F : A) (h : SS F = ∅) : nilpotentSheaves SS N F := by
  simp only [nilpotentSheaves, h, Set.empty_subset]

/-- Non-instance: an object whose singular support leaves the nilpotent cone is not nilpotent.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
theorem not_nilpotentSheaves (F : A) (p : Λ) (h₁ : p ∈ SS F) (h₂ : p ∉ N) :
    ¬ nilpotentSheaves SS N F :=
  fun h => h₂ (h h₁)

/-- Characterisation: the Betti spectral projector is left adjoint to the inclusion of nilpotent
sheaves (so the Betti period functional is `Hom` from the period sheaf), given only that this
adjoint exists.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
theorem nilpotentProjection_betti_adj (h : ProjectorExists (nilpotentSheaves SS N) .betti) :
    Nonempty (nilpotentProjection SS N .betti h ⊣ (nilpotentSheaves SS N).ι) :=
  have : (nilpotentSheaves SS N).ι.IsRightAdjoint := h
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- Characterisation: the étale spectral projector is right adjoint to the inclusion of nilpotent
sheaves (so the étale period functional is `Hom` to the period sheaf), given only that this adjoint
exists.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
theorem nilpotentProjection_etale_adj (h : ProjectorExists (nilpotentSheaves SS N) .etale) :
    Nonempty ((nilpotentSheaves SS N).ι ⊣ nilpotentProjection SS N .etale h) :=
  have : (nilpotentSheaves SS N).ι.IsLeftAdjoint := h
  ⟨Adjunction.ofIsLeftAdjoint _⟩

end Nilpotent

section HalfLine

variable {k : Type u₁} [CommRing k]

/-- A sheaf of `k`-modules on the half-line `[0, ∞)` that is constant on `{0}` and on
`(0, ∞)` is a map from its stalk at `0` to its other stalks. Its singular support contains the
conormal direction at `0` unless this map is an isomorphism. -/
def halfLineSS (F : Arrow (ModuleCat.{u₁} k)) : Set Unit := {_u | ¬ IsIso F.hom}

/-- The sheaves on the half-line with empty singular support are the locally constant
ones. -/
theorem nilpotentSheaves_halfLineSS_iff (F : Arrow (ModuleCat.{u₁} k)) :
    nilpotentSheaves halfLineSS ∅ F ↔ IsIso F.hom := by
  simp [nilpotentSheaves, halfLineSS, Set.subset_empty_iff, Set.eq_empty_iff_forall_notMem]

/-- The constant sheaf on the half-line with stalk `M`. -/
abbrev halfLineConst (M : ModuleCat.{u₁} k) :
    (nilpotentSheaves (halfLineSS (k := k)) ∅).FullSubcategory :=
  ⟨Arrow.mk (𝟙 M), (nilpotentSheaves_halfLineSS_iff _).2 (inferInstanceAs (IsIso (𝟙 M)))⟩

/-- Maps to a constant sheaf are maps from the stalk on `(0, ∞)`. -/
def halfLineLeftEquiv (F : Arrow (ModuleCat.{u₁} k))
    (G : (nilpotentSheaves (halfLineSS (k := k)) ∅).FullSubcategory) :
    (halfLineConst F.right ⟶ G) ≃ (F ⟶ G.obj) :=
  have : IsIso G.obj.hom := (nilpotentSheaves_halfLineSS_iff _).1 G.property
  { toFun f := Arrow.homMk (F.hom ≫ f.hom.left) f.hom.right (by
      rw [Category.assoc, f.hom.w]
      exact congrArg (F.hom ≫ ·) (Category.id_comp _))
    invFun g := ObjectProperty.homMk (Arrow.homMk (g.right ≫ inv G.obj.hom) g.right (by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact (Category.id_comp _).symm))
    left_inv f := by
      have h : f.hom.left ≫ G.obj.hom = f.hom.right := f.hom.w.trans (Category.id_comp _)
      ext : 2
      · exact (IsIso.comp_inv_eq _).2 h.symm
      · rfl
    right_inv g := by
      ext : 1
      · change F.hom ≫ g.right ≫ inv G.obj.hom = g.left
        rw [← Category.assoc, IsIso.comp_inv_eq, g.w]
      · rfl }

/-- Maps from a constant sheaf are maps to the stalk at `0`. -/
def halfLineRightEquiv (G : (nilpotentSheaves (halfLineSS (k := k)) ∅).FullSubcategory)
    (F : Arrow (ModuleCat.{u₁} k)) : (G.obj ⟶ F) ≃ (G ⟶ halfLineConst F.left) :=
  have : IsIso G.obj.hom := (nilpotentSheaves_halfLineSS_iff _).1 G.property
  { toFun f := ObjectProperty.homMk (Arrow.homMk f.left (inv G.obj.hom ≫ f.left) (by
      rw [IsIso.hom_inv_id_assoc]
      exact Category.comp_id _))
    invFun g := Arrow.homMk g.hom.left (g.hom.right ≫ F.hom) (by
      rw [← Category.assoc, ← g.hom.w]
      exact congrArg (· ≫ F.hom) (Category.comp_id _).symm)
    left_inv f := by
      ext : 1
      · rfl
      · change (inv G.obj.hom ≫ f.left) ≫ F.hom = f.right
        rw [Category.assoc, IsIso.inv_comp_eq, f.w]
    right_inv g := by
      have h : g.hom.left = G.obj.hom ≫ g.hom.right := (Category.comp_id _).symm.trans g.hom.w
      ext : 2
      · rfl
      · exact (IsIso.inv_comp_eq _).2 h }

/-- Real example (Betti): sheaves of `k`-modules on the half-line that are constant on `{0}` and on
`(0, ∞)`, with the locally constant ones as nilpotent sheaves. Both projections exist; the Betti one
takes a sheaf to the constant sheaf at its stalk on `(0, ∞)`, the étale one to the constant sheaf at
its stalk at `0`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
theorem nilpotentProjection_halfLine (F : Arrow (ModuleCat.{u₁} k)) :
    (∃ h, Nonempty (((nilpotentProjection halfLineSS ∅ .betti h).obj F).obj ≅
      Arrow.mk (𝟙 F.right))) ∧
    ∃ h, Nonempty (((nilpotentProjection halfLineSS ∅ .etale h).obj F).obj ≅
      Arrow.mk (𝟙 F.left)) := by
  let P := nilpotentSheaves (halfLineSS (k := k)) ∅
  let l := Adjunction.adjunctionOfEquivLeft (G := P.ι) halfLineLeftEquiv fun _ _ _ _ _ => by
    ext : 1
    · exact (Category.assoc _ _ _).symm
    · rfl
  let r := Adjunction.adjunctionOfEquivRight (F := P.ι) halfLineRightEquiv fun G' G F f g => by
    have : IsIso G'.obj.hom := (nilpotentSheaves_halfLineSS_iff _).1 G'.property
    have : IsIso G.obj.hom := (nilpotentSheaves_halfLineSS_iff _).1 G.property
    ext : 2
    · rfl
    · change inv G'.obj.hom ≫ f.hom.left ≫ g.left = f.hom.right ≫ inv G.obj.hom ≫ g.left
      rw [IsIso.inv_comp_eq, ← reassoc_of% f.hom.w, IsIso.hom_inv_id_assoc]
  have hl := l.isRightAdjoint
  have hr := r.isLeftAdjoint
  exact ⟨⟨hl, ⟨P.ι.mapIso (((Adjunction.ofIsRightAdjoint _).leftAdjointUniq l).app F)⟩⟩,
    ⟨hr, ⟨P.ι.mapIso (((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq r).app F)⟩⟩⟩

end HalfLine

section Torsion

variable {R : Type u₁} [CommRing R] [IsDomain R]

/-- Real example (étale): the modules over a domain `R` whose support misses the generic point are
the torsion modules (for `R = k[x, x⁻¹]`: the locally finite representations of the fundamental
group `ℤ` of a circle among all of them). The étale projection exists and is the torsion submodule.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
theorem nilpotentProjection_etale_torsion (M : ModuleCat.{u₁} R) :
    ∃ h, Nonempty (((nilpotentProjection (fun M : ModuleCat.{u₁} R => Module.support R M) {⊥}ᶜ
      .etale h).obj M).obj ≅ ModuleCat.of R (Submodule.torsion R M)) := by
  have h : (ComplementaryLemmas.torsionModules R).ι.IsLeftAdjoint := inferInstance
  let adj := Adjunction.adjunctionOfEquivRight (F := (ComplementaryLemmas.torsionModules R).ι)
    ComplementaryLemmas.homTorsionPartEquiv fun _ _ _ _ _ => rfl
  exact ⟨h, ⟨(ComplementaryLemmas.torsionModules R).ι.mapIso
    (((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq adj).app M)⟩⟩

/-- Non-instance (étale): the left adjoint, which the étale projection does not use, need not exist:
for the torsion modules over a domain that is not a field there is none.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.1, unnumbered, prose.
Catalogue: rt-def-nilpotent-sheaves-bun-g-left-right-beilinson-nilpotent-proje. -/
theorem not_projectorExists_betti_torsion (hR : ¬ IsField R) :
    ¬ ProjectorExists (nilpotentSheaves (fun M : ModuleCat.{u₁} R => Module.support R M) {⊥}ᶜ)
      .betti :=
  ComplementaryLemmas.not_isRightAdjoint_torsionModules_ι hR

end Torsion

section IotaRToP

variable {A : Type u₁} {N : Type u₂} [Category.{v} A] [Category.{w} N] {ι : N ⥤ A}
  {P R : A ⥤ N} (adjL : P ⊣ ι) (adjR : ι ⊣ R) [ι.Full] [ι.Faithful]

/-- Characterisation: on `x ∈ ShvNilp`, the unit `x → ι^R ι x` followed by `ι^R → P` is the inverse
of the counit `P ι x → x`.
See more: agkrrv-restricted-variation, Sect. 17.2.1, equation (17.1).
Catalogue: rt-con-natural-transformation-iota-r-p. -/
theorem unit_comp_rightToLeft_app (x : N) :
    adjR.unit.app x ≫ (Adjunction.Triple.mk adjL adjR).rightToLeft.app (ι.obj x) =
      (inv adjL.counit).app x := by
  apply ι.map_injective
  rw [← cancel_mono (ι.map (adjL.counit.app x))]
  simp only [Functor.id_obj, Functor.comp_obj, Functor.map_comp,
    Adjunction.Triple.map_rightToLeft_app, Adjunction.left_triangle_components_assoc,
    Adjunction.right_triangle_components, NatIso.isIso_inv_app, Functor.map_inv,
    Adjunction.inv_counit_map]

/-- Characterisation: on nilpotent sheaves `ι^R → P` is an isomorphism (both restrict to the
identity of `ShvNilp`).
See more: agkrrv-restricted-variation, Sect. 17.2.1, equation (17.1).
Catalogue: rt-con-natural-transformation-iota-r-p. -/
theorem isIso_rightToLeft_app (x : N) :
    IsIso ((Adjunction.Triple.mk adjL adjR).rightToLeft.app (ι.obj x)) := by
  have h : (Adjunction.Triple.mk adjL adjR).rightToLeft.app (ι.obj x) =
      inv (adjR.unit.app x) ≫ (inv adjL.counit).app x := by
    rw [← unit_comp_rightToLeft_app adjL adjR x, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

end IotaRToP

end GeometricLanglands

end
