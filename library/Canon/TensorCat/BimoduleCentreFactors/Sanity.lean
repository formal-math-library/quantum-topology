/-
Tests for the functors from the two centres to the centre of the bimodule endofunctors.
-/
import Canon.FurtherTheory.MonoidalRightModule.Sanity
import Canon.Lemmas.BraidedDualizability.ThreeCells.PairSection
import Canon.Lemmas.FurtherTheory.TensorCat.CentralizeOpposite
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.Lemmas.TensorCat.TCSep.ActCenterFullyFaithful
import Canon.TensorCat.BimoduleCentreFactors
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite.Sanity

/-!
# Tests for the two factors of the centre functor of a bimodule category

* `leftCentreFunctor` and `rightCentreFunctor` act by the left and the right action, their
  half-braidings are the lineators of the other functor, and their own lineators come from the
  half-braidings and the middle associator.
* They are linear, the left one is braided and the right one is braided for the reversed
  braiding; for the toric code neither can be changed. The images centralize each other.
* Each functor is determined up to isomorphism by its underlying objects and half-braidings.
* On the identity bimodule category both functors are faithful and identify the centre with
  the bimodule endofunctors; so do they on every bimodule category equivalent to it.
* `leftCentreModule` and `rightCentreModule` have these functors and monoidal structures: their
  tensorators, braidings and mutual centralisation are computed, and on the identity bimodule
  category each identifies the centre with the bimodule endofunctors; for the toric code neither
  is a module for the other orientation of the braiding.
* With `F ⊗ G = F ∘ G` the `Z(D)`–`Z(C)`-bimodule `rightCentreModule` becomes the source's
  `Z(C)`–`Z(D)`-bimodule.
-/

noncomputable section

namespace TensorCat.BimoduleEndCentreSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
open FinBimodCat Functor.LaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- The bimodule functor under a central object of the endofunctors. -/
abbrev endo (X : DrinfeldCenter M.oppositeEndCat) : M ⟶ M :=
  (oppositeEndCat.toHom M).obj ((DrinfeldCenter.forget _).obj X)

theorem leftCentreFunctor_obj (z : DrinfeldCenter C.carrier) (m : M.carrier) :
    (endo M (M.leftCentreFunctor.obj z)).toFunctor.obj m =
      ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m : M.carrier) :=
  rfl

theorem rightCentreFunctor_obj (w : DrinfeldCenter D.carrier) (m : M.carrier) :
    (endo M (M.rightCentreFunctor.obj w)).toFunctor.obj m =
      (m ⊙ᵣ (DrinfeldCenter.forget D.carrier).obj w : M.carrier) :=
  rfl

theorem leftCentreFunctor_map {z z' : DrinfeldCenter C.carrier} (f : z ⟶ z') (m : M.carrier) :
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (M.leftCentreFunctor.map f))).1.app m =
      (DrinfeldCenter.forget C.carrier).map f ⊵ₗ m :=
  rfl

theorem leftCentreFunctor_lineators (z : DrinfeldCenter C.carrier) (c : C.carrier)
    (m : M.carrier) (d : D.carrier) :
    δₗ (endo M (M.leftCentreFunctor.obj z)).toFunctor c m =
        (αₗ ((DrinfeldCenter.forget C.carrier).obj z) c m).inv ≫
          (DrinfeldCenter.halfBraiding z c).hom ⊵ₗ m ≫
            (αₗ c ((DrinfeldCenter.forget C.carrier).obj z) m).hom ∧
      δᵣ (endo M (M.leftCentreFunctor.obj z)).toFunctor m d =
        (BimoduleCategory.middleAssocIso ((DrinfeldCenter.forget C.carrier).obj z) m d).inv :=
  ⟨rfl, rfl⟩

theorem rightCentreFunctor_lineators (w : DrinfeldCenter D.carrier) (c : C.carrier)
    (m : M.carrier) (d : D.carrier) :
    δₗ (endo M (M.rightCentreFunctor.obj w)).toFunctor c m =
        (BimoduleCategory.middleAssocIso c m ((DrinfeldCenter.forget D.carrier).obj w)).hom ∧
      δᵣ (endo M (M.rightCentreFunctor.obj w)).toFunctor m d =
        (αᵣ m d ((DrinfeldCenter.forget D.carrier).obj w)).inv ≫
          m ⊴ᵣ (DrinfeldCenter.halfBraiding w d).inv ≫
            (αᵣ m ((DrinfeldCenter.forget D.carrier).obj w) d).hom :=
  ⟨rfl, rfl⟩

theorem leftCentreFunctor_halfBraiding (z : DrinfeldCenter C.carrier) (G : M.oppositeEndCat)
    (m : M.carrier) :
    ((oppositeEndCat.toHom M).map
        (DrinfeldCenter.halfBraiding (M.leftCentreFunctor.obj z) G).hom).1.app m =
      δₗ ((oppositeEndCat.toHom M).obj G).toFunctor ((DrinfeldCenter.forget C.carrier).obj z)
        m :=
  rfl

theorem rightCentreFunctor_halfBraiding (w : DrinfeldCenter D.carrier) (G : M.oppositeEndCat)
    (m : M.carrier) :
    ((oppositeEndCat.toHom M).map
        (DrinfeldCenter.halfBraiding (M.rightCentreFunctor.obj w) G).hom).1.app m =
      δᵣ ((oppositeEndCat.toHom M).obj G).toFunctor m ((DrinfeldCenter.forget D.carrier).obj w) :=
  rfl

theorem leftCentreFunctor_tensorator (a b : DrinfeldCenter C.carrier) (m : M.carrier) :
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (μ M.leftCentreFunctor a b))).1.app m =
      (αₗ ((DrinfeldCenter.forget C.carrier).obj b) ((DrinfeldCenter.forget C.carrier).obj a)
          m).inv ≫
        (DrinfeldCenter.halfBraiding b ((DrinfeldCenter.forget C.carrier).obj a)).hom ⊵ₗ m :=
  rfl

theorem rightCentreFunctor_tensorator (a b : DrinfeldCenter D.carrier) (m : M.carrier) :
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (μ M.rightCentreFunctor a b))).1.app m =
      (αᵣ m ((DrinfeldCenter.forget D.carrier).obj a)
          ((DrinfeldCenter.forget D.carrier).obj b)).inv :=
  rfl

theorem left_right_centralize (z : DrinfeldCenter C.carrier) (w : DrinfeldCenter D.carrier) :
    (β_ (M.leftCentreFunctor.obj z) (M.rightCentreFunctor.obj w)).hom ≫
        (β_ (M.rightCentreFunctor.obj w) (M.leftCentreFunctor.obj z)).hom = 𝟙 _ :=
  M.centralize_leftCentre_rightCentre z w

/-- The source's datum on the second factor: `rightCentreFunctor` with its monoidal structure is
`k`-linear and carries the reversed braiding of `Z(D)` to the braiding of the centre. -/
theorem rightCentreFunctor_linear_braided :
    (∃ _ : M.rightCentreFunctor.Additive, M.rightCentreFunctor.Linear k) ∧
      ∀ a b : DrinfeldCenter D.carrier,
        μ M.rightCentreFunctor a b ≫ M.rightCentreFunctor.map (β_ b a).inv =
          (β_ (M.rightCentreFunctor.obj a) (M.rightCentreFunctor.obj b)).hom ≫
            μ M.rightCentreFunctor b a :=
  ⟨⟨{ map_add := fun {_ _ f g} => DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
        ext m
        exact @Functor.map_add _ _ _ _ _ _ _ (M.rightAction_bilinear.2 m).1 _ _ f.f g.f)) },
    { map_smul := fun f r => DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
        ext m
        have := (M.rightAction_bilinear.2 m).2.1
        exact ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_smul r
          f.f)) }⟩,
    fun a b =>
    letI : BraidedCategory (Center D.carrier) := reverseBraiding (Center D.carrier)
    letI := M.rightCentreBraided
    Functor.LaxBraided.braided (F := M.rightCentre) a b⟩

/-- The source's datum on the first factor: `leftCentreFunctor` with its monoidal structure is
`k`-linear and carries the braiding of `Z(C)` to the braiding of the centre. -/
theorem leftCentreFunctor_linear_braided :
    (∃ _ : M.leftCentreFunctor.Additive, M.leftCentreFunctor.Linear k) ∧
      ∀ a b : DrinfeldCenter C.carrier,
        μ M.leftCentreFunctor a b ≫ M.leftCentreFunctor.map (β_ a b).hom =
          (β_ (M.leftCentreFunctor.obj a) (M.leftCentreFunctor.obj b)).hom ≫
            μ M.leftCentreFunctor b a :=
  ⟨⟨{ map_add := fun {_ _ f g} => DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
        ext m
        exact @Functor.map_add _ _ _ _ _ _ _ (M.leftAction_bilinear.2 m).1 _ _ f.f g.f)) },
    { map_smul := fun f r => DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
        ext m
        have := (M.leftAction_bilinear.2 m).2.1
        exact ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_smul r
          f.f)) }⟩,
    fun a b =>
    letI := M.leftCentreBraided
    Functor.LaxBraided.braided (F := M.leftCentre) a b⟩

theorem leftCentreFunctor_regular_faithful (C : FinTensorCat.{w, v, u} k) :
    (regular C).leftCentreFunctor.Faithful where
  map_injective {z z'} f g h := by
    have h' := congrArg (fun t => ((oppositeEndCat.toHom _).map
      ((DrinfeldCenter.forget _).map t)).1.app (𝟙_ C.carrier)) h
    exact DrinfeldCenter.hom_ext ((MonoidalCategory.whiskerRight_iff _ _).1 h')

/-- The source's identification. On the identity bimodule category `leftCentreFunctor`, followed
by forgetting the half-braidings, is an equivalence of the centre of `C` with the category of
bimodule endofunctors of `C`. -/
theorem leftCentreFunctor_regular_isEquivalence (C : FinTensorCat.{w, v, u} k) :
    ((regular C).leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
      oppositeEndCat.toHom (regular C)).IsEquivalence := by
  have : ∀ X : C.carrier, PreservesFiniteColimits (tensorLeft X) := fun X =>
    (C.tensor_bilinear.1 X).2.2
  let e : RegularEnd.ofCenter (C := C.carrier) k ≅
      (regular C).leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
        oppositeEndCat.toHom (regular C) :=
    NatIso.ofComponents (fun z => isoMk₂ (M := regular C) (N := regular C) (fun m => Iso.refl _)
      (fun g => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun c m => by
        refine Eq.trans ?_ (Category.id_comp _).symm
        refine (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id (C := C.carrier) _ _)).trans ?_
        exact Category.comp_id _)
      (fun m d => by
        refine Eq.trans ?_ (Category.id_comp _).symm
        refine (congrArg (_ ≫ ·) (MonoidalCategory.id_whiskerRight (C := C.carrier) _ _)).trans ?_
        exact Category.comp_id _))
      (fun {z z'} f => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
        (Category.comp_id _).trans (Category.id_comp _).symm)))
  have hE : (RegularEnd.ofCenter (C := C.carrier) k).IsEquivalence :=
    (RegularEnd.equivalence (k := k) (C := C.carrier)).isEquivalence_functor
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ e hE

theorem rightCentreFunctor_regular_faithful (C : FinTensorCat.{w, v, u} k) :
    (regular C).rightCentreFunctor.Faithful where
  map_injective {z z'} f g h := by
    have h' := congrArg (fun t => ((oppositeEndCat.toHom _).map
      ((DrinfeldCenter.forget _).map t)).1.app (𝟙_ C.carrier)) h
    exact DrinfeldCenter.hom_ext ((MonoidalCategory.whiskerLeft_iff _ _).1 h')

/-- On the identity bimodule category `rightCentreFunctor` too, followed by forgetting the
half-braidings, is an equivalence: the half-braiding of `z` exchanges it with the left functor. -/
theorem rightCentreFunctor_regular_isEquivalence (C : FinTensorCat.{w, v, u} k) :
    ((regular C).rightCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
      oppositeEndCat.toHom (regular C)).IsEquivalence := by
  have := leftCentreFunctor_regular_isEquivalence C
  let e : (regular C).leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
        oppositeEndCat.toHom (regular C) ≅
      (regular C).rightCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
        oppositeEndCat.toHom (regular C) :=
    NatIso.ofComponents (fun z => regularActCenterIso C z)
      (fun f => regularActCenterIso_hom_naturality C f)
  exact Functor.isEquivalence_of_iso e

/-- The data determine `leftCentreFunctor`: a functor to the centre with the same bimodule
functors, whose half-braidings at every `G` are the left lineators of `G`, is isomorphic to it. -/
theorem nonempty_iso_leftCentreFunctor
    (F : DrinfeldCenter C.carrier ⥤ DrinfeldCenter M.oppositeEndCat)
    (e : F ⋙ DrinfeldCenter.forget _ ≅ M.leftCentreFunctor ⋙ DrinfeldCenter.forget _)
    (h : ∀ (z : DrinfeldCenter C.carrier) (G : M.oppositeEndCat) (m : M.carrier),
      ((oppositeEndCat.toHom M).map (DrinfeldCenter.halfBraiding (F.obj z) G).hom).1.app m ≫
          ((oppositeEndCat.toHom M).map (e.hom.app z)).1.app
            (((oppositeEndCat.toHom M).obj G).toFunctor.obj m) =
        ((oppositeEndCat.toHom M).obj G).toFunctor.map
            (((oppositeEndCat.toHom M).map (e.hom.app z)).1.app m) ≫
          δₗ ((oppositeEndCat.toHom M).obj G).toFunctor
            ((DrinfeldCenter.forget C.carrier).obj z) m) :
    Nonempty (F ≅ M.leftCentreFunctor) := by
  let f : ∀ z, F.obj z ⟶ M.leftCentreFunctor.obj z := fun z =>
    DrinfeldCenter.homMk (e.hom.app z) fun G => BimoduleFunctor.hom_ext (by
      ext m
      exact (h z G m).symm)
  have : ∀ z, IsIso (f z) := fun z =>
    haveI : IsIso ((DrinfeldCenter.forget _).map (f z)) :=
      inferInstanceAs (IsIso (e.app z).hom)
    isIso_of_reflects_iso (f z) (DrinfeldCenter.forget _)
  exact ⟨NatIso.ofComponents (fun z => asIso (f z)) fun g =>
    DrinfeldCenter.hom_ext (by
      rw [Functor.map_comp, Functor.map_comp]
      exact e.hom.naturality g)⟩

/-- The data determine `rightCentreFunctor`: a functor to the centre with the same bimodule
functors, whose half-braidings at every `G` are the right lineators of `G`, is isomorphic to
it. -/
theorem nonempty_iso_rightCentreFunctor
    (F : DrinfeldCenter D.carrier ⥤ DrinfeldCenter M.oppositeEndCat)
    (e : F ⋙ DrinfeldCenter.forget _ ≅ M.rightCentreFunctor ⋙ DrinfeldCenter.forget _)
    (h : ∀ (w : DrinfeldCenter D.carrier) (G : M.oppositeEndCat) (m : M.carrier),
      ((oppositeEndCat.toHom M).map (DrinfeldCenter.halfBraiding (F.obj w) G).hom).1.app m ≫
          ((oppositeEndCat.toHom M).map (e.hom.app w)).1.app
            (((oppositeEndCat.toHom M).obj G).toFunctor.obj m) =
        ((oppositeEndCat.toHom M).obj G).toFunctor.map
            (((oppositeEndCat.toHom M).map (e.hom.app w)).1.app m) ≫
          δᵣ ((oppositeEndCat.toHom M).obj G).toFunctor m
            ((DrinfeldCenter.forget D.carrier).obj w)) :
    Nonempty (F ≅ M.rightCentreFunctor) := by
  let f : ∀ w, F.obj w ⟶ M.rightCentreFunctor.obj w := fun w =>
    DrinfeldCenter.homMk (e.hom.app w) fun G => BimoduleFunctor.hom_ext (by
      ext m
      exact (h w G m).symm)
  have : ∀ w, IsIso (f w) := fun w =>
    haveI : IsIso ((DrinfeldCenter.forget _).map (f w)) :=
      inferInstanceAs (IsIso (e.app w).hom)
    isIso_of_reflects_iso (f w) (DrinfeldCenter.forget _)
  exact ⟨NatIso.ofComponents (fun w => asIso (f w)) fun g =>
    DrinfeldCenter.hom_ext (by
      rw [Functor.map_comp, Functor.map_comp]
      exact e.hom.naturality g)⟩

section Regular

variable (C : FinTensorCat.{w, v, u} k)

/-- On the identity bimodule category evaluation at the unit turns the right functor into the
forgetful monoidal functor of the centre: its tensorator is the identity up to unitors. -/
theorem rightCentreFunctor_regular_value (a b : Center C.carrier) :
    ((oppositeEndCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (μ (regular C).rightCentreFunctor a b))).1.app (𝟙_ C.carrier) ≫
        (λ_ (a.1 ⊗ b.1)).hom =
      (λ_ a.1).hom ▷ b.1 := by
  change (α_ (𝟙_ C.carrier) a.1 b.1).hom ≫ (λ_ (a.1 ⊗ b.1)).hom = _
  monoidal

/-- On the identity bimodule category evaluation at the unit turns the tensorator of the left
functor into the braiding `c_{b,a}`, the products being reversed. -/
theorem leftCentreFunctor_regular_value (a b : Center C.carrier) :
    ((oppositeEndCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (μ (regular C).leftCentreFunctor a b))).1.app (𝟙_ C.carrier) ≫
        (ρ_ (a.1 ⊗ b.1)).hom =
      b.1 ◁ (ρ_ a.1).hom ≫ (β_ b a).hom.f := by
  change ((α_ b.1 a.1 (𝟙_ C.carrier)).inv ≫ (b.2.β a.1).hom ▷ 𝟙_ C.carrier) ≫ _ =
    _ ≫ (b.2.β a.1).hom
  rw [Category.assoc, rightUnitor_naturality]
  monoidal

end Regular

/-- For the toric code the right functor is braided for the reversed braiding and not for the
braiding. -/
theorem rightCentreFunctor_toric_reversed :
    (∀ a b : DrinfeldCenter toric.carrier,
      μ (regular toric).rightCentreFunctor a b ≫
          (regular toric).rightCentreFunctor.map (β_ b a).inv =
        (β_ ((regular toric).rightCentreFunctor.obj a)
          ((regular toric).rightCentreFunctor.obj b)).hom ≫
          μ (regular toric).rightCentreFunctor b a) ∧
    ∃ a b : DrinfeldCenter toric.carrier,
      μ (regular toric).rightCentreFunctor a b ≫
          (regular toric).rightCentreFunctor.map (β_ a b).hom ≠
        (β_ ((regular toric).rightCentreFunctor.obj a)
          ((regular toric).rightCentreFunctor.obj b)).hom ≫
          μ (regular toric).rightCentreFunctor b a := by
  have hb : ∀ a b : DrinfeldCenter toric.carrier,
      μ (regular toric).rightCentreFunctor a b ≫
          (regular toric).rightCentreFunctor.map (β_ b a).inv =
        (β_ ((regular toric).rightCentreFunctor.obj a)
          ((regular toric).rightCentreFunctor.obj b)).hom ≫
          μ (regular toric).rightCentreFunctor b a := fun a b => by
    exact @Functor.LaxBraided.braided (DrinfeldCenter toric.carrier) _ _
      (reverseBraiding _) _ _ _ _ (regular toric).rightCentre
      (@Functor.Braided.toLaxBraided _ _ _ (reverseBraiding _) _ _ _ _ _
        (regular toric).rightCentreBraided) a b
  refine ⟨hb, ?_⟩
  obtain ⟨a, b, hab⟩ := toric_braiding_ne_reversed
  refine ⟨a, b, fun e => hab ?_⟩
  have e' := (cancel_epi _).1 (e.trans (hb a b).symm)
  have hf : (regular toric).rightCentreFunctor.Faithful := ⟨fun {z z'} f g h => by
    have h' := congrArg (fun t => ((oppositeEndCat.toHom _).map
      ((DrinfeldCenter.forget _).map t)).1.app (𝟙_ toric.carrier)) h
    exact DrinfeldCenter.hom_ext ((MonoidalCategory.whiskerLeft_iff _ _).1 h')⟩
  exact hf.map_injective e'

/-- For the toric code the left functor is not braided for the reversed braiding. -/
theorem leftCentreFunctor_toric_not_reversed :
    ∃ a b : DrinfeldCenter toric.carrier,
      μ (regular toric).leftCentreFunctor a b ≫
          (regular toric).leftCentreFunctor.map (β_ b a).inv ≠
        (β_ ((regular toric).leftCentreFunctor.obj a)
          ((regular toric).leftCentreFunctor.obj b)).hom ≫
          μ (regular toric).leftCentreFunctor b a := by
  obtain ⟨a, b, hab⟩ := toric_braiding_ne_reversed
  refine ⟨a, b, fun e => hab ?_⟩
  have e' := (cancel_epi _).1
    (e.trans ((leftCentreFunctor_linear_braided (regular toric)).2 a b).symm)
  exact ((leftCentreFunctor_regular_faithful toric).map_injective e').symm

/-- For a bimodule category equivalent to the identity one, and so invertible, `leftCentreFunctor`
followed by forgetting the half-braidings identifies the centre with the bimodule endofunctors. -/
theorem leftCentreFunctor_isEquivalence_of_equivalence {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C C)
    (Φ : Bicategory.Equivalence M (regular C)) :
    (M.leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙ oppositeEndCat.toHom M).IsEquivalence := by
  let F := M.leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙ oppositeEndCat.toHom M
  have hf : F.Full := by
    refine ⟨fun {X Y} g => ?_⟩
    obtain ⟨f, hf⟩ := (full_actCenter_of_equivalence Φ).map_surjective g
    exact ⟨f, hf⟩
  have hfa : F.Faithful :=
    ⟨fun {X Y} f g h => (faithful_actCenter_of_equivalence Φ).map_injective h⟩
  have hs : F.EssSurj := ⟨fun G => by
    have := leftCentreFunctor_regular_isEquivalence C
    let R := (regular C).leftCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
      oppositeEndCat.toHom (regular C)
    obtain ⟨z, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := R) (Φ.inv ≫ G ≫ Φ.hom)
    refine ⟨z, ⟨?_⟩⟩
    calc M.actCenterObj z
      _ ≅ M.actCenterObj z ≫ Φ.hom ≫ Φ.inv :=
          (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ Φ.unit
      _ ≅ (M.actCenterObj z ≫ Φ.hom) ≫ Φ.inv := (Bicategory.associator _ _ _).symm
      _ ≅ (Φ.hom ≫ Φ.inv ≫ G ≫ Φ.hom) ≫ Φ.inv := Bicategory.whiskerRightIso
          (M.actCenterBraidIso z Φ.hom ≪≫ Bicategory.whiskerLeftIso Φ.hom i) _
      _ ≅ ((Φ.hom ≫ Φ.inv) ≫ G ≫ Φ.hom) ≫ Φ.inv :=
          Bicategory.whiskerRightIso (Bicategory.associator _ _ _).symm _
      _ ≅ (𝟙 M ≫ G ≫ Φ.hom) ≫ Φ.inv := Bicategory.whiskerRightIso
          (Bicategory.whiskerRightIso Φ.unit.symm _) _
      _ ≅ (G ≫ Φ.hom) ≫ Φ.inv := Bicategory.whiskerRightIso (Bicategory.leftUnitor _) _
      _ ≅ G ≫ 𝟙 M := Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ Φ.unit.symm
      _ ≅ G := Bicategory.rightUnitor _⟩
  exact { }

/-- On such a bimodule category `rightCentreFunctor` too, followed by forgetting the
half-braidings, identifies the centre with the bimodule endofunctors. -/
theorem rightCentreFunctor_isEquivalence_of_equivalence {C : FinTensorCat.{w, v, u} k}
    (M : FinBimodCat k C C) (Φ : Bicategory.Equivalence M (regular C)) :
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙ oppositeEndCat.toHom M).IsEquivalence := by
  have := rightCentreFunctor_regular_isEquivalence C
  have := BraidedDualizability.ThreeCells.isEquivalence_precomp (regular C) Φ
  have := BraidedDualizability.ThreeCells.isEquivalence_postcomp M Φ
  let R := (regular C).rightCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙
    oppositeEndCat.toHom (regular C)
  let e : R ⋙ Bicategory.precomp (regular C) Φ.hom ≅
      (M.rightCentreFunctor ⋙ DrinfeldCenter.forget _ ⋙ oppositeEndCat.toHom M) ⋙
        Bicategory.postcomp M Φ.hom :=
    (NatIso.ofComponents (fun z => M.actCenterRightBraidIso z Φ.hom) fun f =>
      BimoduleFunctor.hom_ext (by
        ext m
        exact δᵣ_naturality_right Φ.hom.toFunctor m f.f)).symm
  have := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_right _ (Bicategory.postcomp M Φ.hom)

section Modules

open FurtherTheory

/-- The functor of `leftCentreModule` is `leftCentreFunctor`, with the same monoidal structure. -/
theorem leftCentreModule_underlying :
    (leftCentreModule M).functor = M.leftCentreFunctor ∧
      (leftCentreModule M).monoidal = M.leftCentreFunctorMonoidal :=
  ⟨rfl, rfl⟩

/-- The functor of `rightCentreModule` is `rightCentreFunctor`, with the same monoidal
structure. -/
theorem rightCentreModule_underlying :
    (letI := reverseBraiding (DrinfeldCenter D.carrier)
    (rightCentreModule M).functor = M.rightCentreFunctor ∧
      (rightCentreModule M).monoidal = M.rightCentreFunctorMonoidal) :=
  ⟨rfl, rfl⟩

/-- The module of `Z(C)` acts by `z ⊙ₗ -`, and its tensorator exchanges the factors by the
half-braiding. -/
theorem leftCentreModule_value (a b : DrinfeldCenter C.carrier) (m : M.carrier) :
    (endo M ((leftCentreModule M).functor.obj a)).toFunctor.obj m =
        ((DrinfeldCenter.forget C.carrier).obj a ⊙ₗ m : M.carrier) ∧
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (μ (leftCentreModule M).functor a b))).1.app m =
      (αₗ ((DrinfeldCenter.forget C.carrier).obj b) ((DrinfeldCenter.forget C.carrier).obj a)
          m).inv ≫
        (DrinfeldCenter.halfBraiding b ((DrinfeldCenter.forget C.carrier).obj a)).hom ⊵ₗ m :=
  ⟨rfl, rfl⟩

/-- The module of `Z(D)` acts by `- ⊙ᵣ w`, and its tensorator is the associator of the action. -/
theorem rightCentreModule_value (a b : DrinfeldCenter D.carrier) (m : M.carrier) :
    (letI := reverseBraiding (DrinfeldCenter D.carrier)
    (endo M ((rightCentreModule M).functor.obj a)).toFunctor.obj m =
        (m ⊙ᵣ (DrinfeldCenter.forget D.carrier).obj a : M.carrier) ∧
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (μ (rightCentreModule M).functor a b))).1.app m =
      (αᵣ m ((DrinfeldCenter.forget D.carrier).obj a)
          ((DrinfeldCenter.forget D.carrier).obj b)).inv) :=
  ⟨rfl, rfl⟩

/-- The images of the two modules centralise each other. -/
theorem modules_centralize (z : DrinfeldCenter C.carrier) (w : DrinfeldCenter D.carrier) :
    (letI l := (leftCentreModule M).functor.obj z
    letI r := (letI := reverseBraiding (DrinfeldCenter D.carrier)
      (rightCentreModule M).functor.obj w)
    (β_ l r).hom ≫ (β_ r l).hom = 𝟙 _) :=
  (rightCentreModule M).centralize w z

/-- The source's example, with its tensor product: with `F ⊗ G = F ∘ G` the bimodule endofunctors
are a monoidal `Z(C)`–`Z(D)`-bimodule, where `w` acts by `- ⊙ᵣ w` and `z` as in
`leftCentreModule`. -/
def compositionBimodule :
    MonoidalBimodule (DrinfeldCenter C.carrier) (braiding := inferInstance)
      (MonoidalRightModuleSanity.endofunctorRightModule M) where
  toMonoidalRightModule := MonoidalRightModuleSanity.reverseModule (leftCentreModule M)
  centralize z w := centralize_toMonoidalOpposite ((rightCentreModule M).centralize w z).symm

/-- In the source's example a central object `z` of `C` acts by `z ⊙ₗ -` and a central object `w`
of `D` by `- ⊙ᵣ w`. -/
theorem compositionBimodule_value (z : DrinfeldCenter C.carrier) (w : DrinfeldCenter D.carrier)
    (m : M.carrier) :
    (letI := reverseBraiding (DrinfeldCenter C.carrier)
    ((endCat.toHom M).obj ((DrinfeldCenter.forget _).obj
        ((compositionBimodule M).functor.obj z))).toFunctor.obj m =
      ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m : M.carrier)) ∧
    ((endCat.toHom M).obj ((DrinfeldCenter.forget _).obj
        ((MonoidalRightModuleSanity.endofunctorRightModule M).functor.obj w))).toFunctor.obj m =
      (m ⊙ᵣ (DrinfeldCenter.forget D.carrier).obj w : M.carrier) :=
  ⟨rfl, rfl⟩

/-- On the identity bimodule category the functor of either module, followed by forgetting the
half-braidings, identifies the centre with the bimodule endofunctors. -/
theorem modules_regular_isEquivalence (C : FinTensorCat.{w, v, u} k) :
    ((leftCentreModule (regular C)).functor ⋙ DrinfeldCenter.forget _ ⋙
      oppositeEndCat.toHom (regular C)).IsEquivalence ∧
    (letI := reverseBraiding (DrinfeldCenter C.carrier)
    ((rightCentreModule (regular C)).functor ⋙ DrinfeldCenter.forget _ ⋙
      oppositeEndCat.toHom (regular C)).IsEquivalence) :=
  ⟨leftCentreFunctor_regular_isEquivalence C, rightCentreFunctor_regular_isEquivalence C⟩

/-- On the identity bimodule category evaluation at the unit turns the tensorator of the module
of `Z(C)` into the braiding `c_{b,a}` of the centre. -/
theorem leftCentreModule_regular_value (C : FinTensorCat.{w, v, u} k) (a b : Center C.carrier) :
    ((oppositeEndCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (μ (leftCentreModule (regular C)).functor a b))).1.app (𝟙_ C.carrier) ≫
        (ρ_ (a.1 ⊗ b.1)).hom =
      b.1 ◁ (ρ_ a.1).hom ≫ (β_ b a).hom.f :=
  leftCentreFunctor_regular_value C a b

/-- On the identity bimodule category evaluation at the unit turns the tensorator of the module
of `Z(D)` into the identity, up to unitors: there it is the forgetful functor of the centre. -/
theorem rightCentreModule_regular_value (C : FinTensorCat.{w, v, u} k) (a b : Center C.carrier) :
    (letI := reverseBraiding (DrinfeldCenter C.carrier)
    ((oppositeEndCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (μ (rightCentreModule (regular C)).functor a b))).1.app (𝟙_ C.carrier)) ≫
        (λ_ (a.1 ⊗ b.1)).hom =
      (λ_ a.1).hom ▷ b.1 :=
  rightCentreFunctor_regular_value C a b

/-- For the toric code neither module is a module for the other orientation of the braiding: no
module over the reversed braiding has the functor and monoidal structure of `leftCentreModule`,
and none over the braiding has those of `rightCentreModule`. -/
theorem modules_toric_orientation :
    (letI R := reverseBraiding (DrinfeldCenter toric.carrier)
    ∀ B : BraidedCategory (DrinfeldCenter toric.carrier), B = R →
      ¬ ∃ S : MonoidalRightModule ℚ (DrinfeldCenter toric.carrier) (regular toric).oppositeEndCat,
        S.functor = (regular toric).leftCentreFunctor ∧
          HEq S.monoidal (regular toric).leftCentreFunctorMonoidal) ∧
    ¬ ∃ S : MonoidalRightModule ℚ (DrinfeldCenter toric.carrier) (regular toric).oppositeEndCat,
      S.functor = (regular toric).rightCentreFunctor ∧
        HEq S.monoidal (regular toric).rightCentreFunctorMonoidal := by
  constructor
  · obtain ⟨a, b, hab⟩ := leftCentreFunctor_toric_not_reversed
    rintro _ rfl ⟨S, e, hm⟩
    obtain ⟨F, _, _, _, hb⟩ := S
    subst e
    obtain rfl := eq_of_heq hm
    exact hab (hb a b)
  · obtain ⟨-, a, b, hab⟩ := rightCentreFunctor_toric_reversed
    rintro ⟨S, e, hm⟩
    obtain ⟨F, _, _, _, hb⟩ := S
    subst e
    obtain rfl := eq_of_heq hm
    exact hab (hb a b)

end Modules

end TensorCat.BimoduleEndCentreSanity

end
