import Canon.PrTensor.Presentation.Proofs.Model4.Small.DenseAgreement
import Canon.PrTensor.SubBrTens

/-!
# A small set of 3-morphisms of BrFus

A 3-morphism of BrFus is fixed up to isomorphism by the functor that it induces between codes of
compact objects and by the values of its lineators at compact objects, so a small set of them
meets every class.

## Main results

* `BraidedDualizability.BrTensModel.Small.isBimoduleTransformation_of_generators`
* `BraidedDualizability.BrTensModel.Small.exists_small_functors`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace BraidedDualizability.BrTensModel.Small

open PrTensor

variable {k : Type u} [Field k]

/-- A natural transformation of cocontinuous bimodule functors that respects the lineators at
compact dense subcategories is a bimodule transformation. -/
theorem isBimoduleTransformation_of_generators {C D : TensCat k} {M N : BimodCatB C D}
    {ℬ ℰ ℰ' : Type u} [SmallCategory ℬ] [SmallCategory ℰ] [SmallCategory ℰ']
    {j : ℬ ⥤ M.carrier} {e : ℰ ⥤ C.carrier} {e' : ℰ' ⥤ D.carrier} (hj : IsCompactDense j)
    (he : IsCompactDense e) (he' : IsCompactDense e') (f g : M ⟶ N)
    (η : f.toBimoduleFunctor.toFunctor ⟶ g.toBimoduleFunctor.toFunctor)
    (hl : ∀ a b, δₗ f.toBimoduleFunctor.toFunctor (e.obj a) (j.obj b) ≫
        (e.obj a ⊴ₗ η.app (j.obj b)) =
      η.app (e.obj a ⊙ₗ j.obj b) ≫ δₗ g.toBimoduleFunctor.toFunctor (e.obj a) (j.obj b))
    (hr : ∀ a b, δᵣ f.toBimoduleFunctor.toFunctor (j.obj b) (e'.obj a) ≫
        (η.app (j.obj b) ⊵ᵣ e'.obj a) =
      η.app (j.obj b ⊙ᵣ e'.obj a) ≫ δᵣ g.toBimoduleFunctor.toFunctor (j.obj b) (e'.obj a)) :
    TensorCat.IsBimoduleTransformation C.carrier D.carrier η := by
  let F := f.toBimoduleFunctor.toFunctor
  let G := g.toBimoduleFunctor.toFunctor
  have : PreservesColimitsOfSize.{u, u} F := f.preservesColimits
  constructor
  · intro c m
    refine family_ext₂ he hj
      (MonoidalLeftAction.curriedAction C.carrier M.carrier ⋙
        (Functor.whiskeringRight M.carrier M.carrier N.carrier).obj F)
      (MonoidalLeftAction.curriedAction C.carrier N.carrier ⋙
        (Functor.whiskeringLeft M.carrier N.carrier N.carrier).obj G)
      (fun x => ?_) (fun y => ?_) (fun c m => δₗ F c m ≫ (c ⊴ₗ η.app m))
      (fun c m => η.app (c ⊙ₗ m) ≫ δₗ G c m) (fun {x x'} p y => ?_) (fun x {y y'} p => ?_)
      (fun {x x'} p y => ?_) (fun x {y y'} p => ?_) hl c m
    · have := (M.leftAction_bilinear.1 x).2.2
      exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj x ⋙ F))
    · have := (M.leftAction_bilinear.2 y).2.2
      exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj y ⋙ F))
    · change F.map (p ⊵ₗ y) ≫ δₗ F x' y ≫ (x' ⊴ₗ η.app y) =
        (δₗ F x y ≫ (x ⊴ₗ η.app y)) ≫ (p ⊵ₗ G.obj y)
      rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange]
    · change F.map (x ⊴ₗ p) ≫ δₗ F x y' ≫ (x ⊴ₗ η.app y') =
        (δₗ F x y ≫ (x ⊴ₗ η.app y)) ≫ (x ⊴ₗ G.map p)
      rw [δₗ_naturality_right_assoc, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
        η.naturality, MonoidalLeftAction.actionHomRight_comp]
    · change F.map (p ⊵ₗ y) ≫ η.app (x' ⊙ₗ y) ≫ δₗ G x' y =
        (η.app (x ⊙ₗ y) ≫ δₗ G x y) ≫ (p ⊵ₗ G.obj y)
      rw [reassoc_of% η.naturality (p ⊵ₗ y), Category.assoc, δₗ_naturality_left]
    · change F.map (x ⊴ₗ p) ≫ η.app (x ⊙ₗ y') ≫ δₗ G x y' =
        (η.app (x ⊙ₗ y) ≫ δₗ G x y) ≫ (x ⊴ₗ G.map p)
      rw [reassoc_of% η.naturality (x ⊴ₗ p), Category.assoc, δₗ_naturality_right]
  · intro m d
    refine family_ext₂ he' hj
      (MonoidalRightAction.curriedAction D.carrier M.carrier ⋙
        (Functor.whiskeringRight M.carrier M.carrier N.carrier).obj F)
      (MonoidalRightAction.curriedAction D.carrier N.carrier ⋙
        (Functor.whiskeringLeft M.carrier N.carrier N.carrier).obj G)
      (fun x => ?_) (fun y => ?_) (fun d m => δᵣ F m d ≫ (η.app m ⊵ᵣ d))
      (fun d m => η.app (m ⊙ᵣ d) ≫ δᵣ G m d) (fun {x x'} p y => ?_) (fun x {y y'} p => ?_)
      (fun {x x'} p y => ?_) (fun x {y y'} p => ?_) hr d m
    · have := (M.rightAction_bilinear.1 x).2.2
      exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalRightAction.curriedAction D.carrier M.carrier).obj x ⋙ F))
    · have := (M.rightAction_bilinear.2 y).2.2
      exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj y ⋙ F))
    · change F.map (y ⊴ᵣ p) ≫ δᵣ F y x' ≫ (η.app y ⊵ᵣ x') =
        (δᵣ F y x ≫ (η.app y ⊵ᵣ x)) ≫ (G.obj y ⊴ᵣ p)
      rw [δᵣ_naturality_right_assoc, Category.assoc, MonoidalRightAction.action_exchange]
    · change F.map (p ⊵ᵣ x) ≫ δᵣ F y' x ≫ (η.app y' ⊵ᵣ x) =
        (δᵣ F y x ≫ (η.app y ⊵ᵣ x)) ≫ (G.map p ⊵ᵣ x)
      rw [δᵣ_naturality_left_assoc, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
        η.naturality, MonoidalRightAction.comp_actionHomLeft]
    · change F.map (y ⊴ᵣ p) ≫ η.app (y ⊙ᵣ x') ≫ δᵣ G y x' =
        (η.app (y ⊙ᵣ x) ≫ δᵣ G y x) ≫ (G.obj y ⊴ᵣ p)
      rw [reassoc_of% η.naturality (y ⊴ᵣ p), Category.assoc, δᵣ_naturality_right]
    · change F.map (p ⊵ᵣ x) ≫ η.app (y' ⊙ᵣ x) ≫ δᵣ G y' x =
        (η.app (y ⊙ᵣ x) ≫ δᵣ G y x) ≫ (G.map p ⊵ᵣ x)
      rw [reassoc_of% η.naturality (p ⊵ᵣ x), Category.assoc, δᵣ_naturality_left]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A small set of 3-morphisms between two 2-morphisms of `BrFus` meets every isomorphism
class. -/
theorem exists_small_functors (S : SubBrTens k) (hS : S.IsBrFus) {X Y : S.Obj} {C D : S.One X Y}
    (M N : S.Two C D) :
    ∃ R : Set (S.Three M N), Small.{u} R ∧ ∀ f : S.Three M N, ∃ g ∈ R, Nonempty (f.1 ≅ g.1) := by
  classical
  obtain ⟨c, G, _, hj⟩ := exists_linCover k (M := M.1.carrier) ((hS.2.2.2.1 M.1).1 M.2)
  obtain ⟨d, G', _, -⟩ := exists_linCover k (M := N.1.carrier) ((hS.2.2.2.1 N.1).1 N.2)
  obtain ⟨a, e, -, -, he⟩ := exists_linCode k (M := C.1.carrier)
    (Closure.isFiniteSemisimple_of_isPrMultifusion C.1.toTensCat ((hS.2.2.1 C.1).1 C.2))
  obtain ⟨a', e', -, -, he'⟩ := exists_linCode k (M := D.1.carrier)
    (Closure.isFiniteSemisimple_of_isPrMultifusion D.1.toTensCat ((hS.2.2.1 D.1).1 D.2))
  let j : c.Obj ⥤ M.1.carrier := G ⋙ (isCardinalPresentable M.1.carrier Cardinal.aleph0.{u}).ι
  let j' : d.Obj ⥤ N.1.carrier := G' ⋙ (isCardinalPresentable N.1.carrier Cardinal.aleph0.{u}).ι
  let U (f : S.Three M N) : M.1.carrier ⥤ N.1.carrier := f.1.toHom.toBimoduleFunctor.toFunctor
  let P (G₀ : c.Obj ⥤ d.Obj) (f : S.Three M N) : Prop := Nonempty (j ⋙ U f ≅ G₀ ⋙ j')
  have hP (f : S.Three M N) : ∃ G₀, P G₀ f := by
    let L : c.Obj ⥤ Compacts N.1.carrier :=
      ObjectProperty.lift _ (j ⋙ U f) fun b ↦ ((hS.2.2.2.2 f.1).1 f.2) _ (G.obj b).property
    exact ⟨L ⋙ G'.inv, ⟨(ObjectProperty.liftCompιIso _ (j ⋙ U f) _).symm ≪≫
      Functor.isoWhiskerRight (L.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft L
        G'.asEquivalence.counitIso.symm ≪≫ (Functor.associator _ _ _).symm)
        (isCardinalPresentable N.1.carrier Cardinal.aleph0.{u}).ι ≪≫
      Functor.associator _ _ _⟩⟩
  let T := {G₀ : c.Obj ⥤ d.Obj // ∃ f, P G₀ f}
  let f₀ (t : T) : S.Three M N := t.2.choose
  have hnat (t : T) (f : S.Three M N) (h : P t.1 f) : Nonempty (U f ≅ U (f₀ t)) := by
    have (f : S.Three M N) : PreservesFilteredColimitsOfSize.{u, u} (U f) :=
      have : PreservesColimitsOfSize.{u, u} (U f) := f.1.toHom.preservesColimits
      ⟨fun J _ _ ↦ inferInstance⟩
    obtain ⟨η, -⟩ := exists_natIso hj (U f) (U (f₀ t)) (h.some ≪≫ t.2.choose_spec.some.symm)
    exact ⟨η⟩
  let V (t : T) : Type u :=
    (∀ (p : a.Obj) (b : c.Obj), (U (f₀ t)).obj (e.obj p ⊙ₗ j.obj b) ⟶
      e.obj p ⊙ₗ (U (f₀ t)).obj (j.obj b)) ×
    (∀ (p : a'.Obj) (b : c.Obj), (U (f₀ t)).obj (j.obj b ⊙ᵣ e'.obj p) ⟶
      (U (f₀ t)).obj (j.obj b) ⊙ᵣ e'.obj p)
  let Q (s : Σ t : T, V t) (f : S.Three M N) : Prop := ∃ η : U f ≅ U (f₀ s.1),
    (∀ p b, δₗ (U f) (e.obj p) (j.obj b) ≫ (e.obj p ⊴ₗ η.hom.app (j.obj b)) =
      η.hom.app _ ≫ s.2.1 p b) ∧
    ∀ p b, δᵣ (U f) (j.obj b) (e'.obj p) ≫ (η.hom.app (j.obj b) ⊵ᵣ e'.obj p) =
      η.hom.app _ ≫ s.2.2 p b
  let R := {s : Σ t : T, V t // ∃ f, Q s f}
  refine ⟨Set.range fun s : R ↦ s.2.choose, small_range _, fun f ↦ ?_⟩
  obtain ⟨G₀, hG₀⟩ := hP f
  let t : T := ⟨G₀, f, hG₀⟩
  obtain ⟨η⟩ := hnat t f hG₀
  have hQ : Q ⟨t, fun p b ↦ η.inv.app _ ≫ δₗ (U f) (e.obj p) (j.obj b) ≫
      (e.obj p ⊴ₗ η.hom.app (j.obj b)), fun p b ↦ η.inv.app _ ≫ δᵣ (U f) (j.obj b) (e'.obj p) ≫
      (η.hom.app (j.obj b) ⊵ᵣ e'.obj p)⟩ f :=
    ⟨η, fun _ _ ↦ (Iso.hom_inv_id_app_assoc η _ _).symm,
      fun _ _ ↦ (Iso.hom_inv_id_app_assoc η _ _).symm⟩
  let s : R := ⟨_, f, hQ⟩
  refine ⟨_, ⟨s, rfl⟩, ?_⟩
  obtain ⟨η', hl', hr'⟩ := s.2.choose_spec
  obtain ⟨η, hl, hr⟩ := hQ
  dsimp only at hl hr
  let ζ : U f ≅ U s.2.choose := η ≪≫ η'.symm
  have hζ : TensorCat.IsBimoduleTransformation C.1.carrier D.1.carrier ζ.hom := by
    refine isBimoduleTransformation_of_generators hj he he' f.1.toHom s.2.choose.1.toHom ζ.hom
      (fun p b ↦ ?_) (fun p b ↦ ?_)
    · rw [← cancel_mono (e.obj p ⊴ₗ η'.hom.app (j.obj b))]
      simp only [ζ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
        MonoidalLeftAction.actionHomRight_comp]
      rw [← MonoidalLeftAction.actionHomRight_comp _ (η'.inv.app (j.obj b)), Iso.inv_hom_id_app,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id, hl, hl',
        Iso.inv_hom_id_app_assoc]
    · rw [← cancel_mono (η'.hom.app (j.obj b) ⊵ᵣ e'.obj p)]
      simp only [ζ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
        MonoidalRightAction.comp_actionHomLeft]
      rw [← MonoidalRightAction.comp_actionHomLeft (η'.inv.app (j.obj b)), Iso.inv_hom_id_app,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id, hr, hr',
        Iso.inv_hom_id_app_assoc]
  have hζ' : TensorCat.IsBimoduleTransformation C.1.carrier D.1.carrier ζ.inv := by
    constructor
    · intro x m
      rw [← cancel_mono (x ⊴ₗ ζ.hom.app m), ← cancel_epi (ζ.hom.app (x ⊙ₗ m))]
      simp [hζ.1 x m, ← MonoidalLeftAction.actionHomRight_comp]
    · intro m x
      rw [← cancel_mono (ζ.hom.app m ⊵ᵣ x), ← cancel_epi (ζ.hom.app (m ⊙ᵣ x))]
      simp [hζ.2 m x, ← MonoidalRightAction.comp_actionHomLeft]
  exact ⟨⟨⟨ζ.hom, hζ⟩, ⟨ζ.inv, hζ'⟩, Subtype.ext ζ.hom_inv_id, Subtype.ext ζ.inv_hom_id⟩⟩

end BraidedDualizability.BrTensModel.Small
