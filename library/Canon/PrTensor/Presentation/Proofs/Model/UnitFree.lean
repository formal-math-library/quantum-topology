import Canon.PrTensor.Presentation.Proofs.Model.CopowerBifunctor

/-!
# Vector spaces are free on their unit, and copowers are Deligne–Kelly products

A cocontinuous linear functor out of the code of vector spaces is the copower of its value at the
unit, so the unit generates freely; and a copower exhibits a category as the Deligne–Kelly product
of vector spaces with it.

## Main results

* `BraidedDualizability.TensModel.UnitVect.isFreeOn_unit`: the unit is free;
* `BraidedDualizability.TensModel.UnitVect.Copower.isDeligneKellyProduct`: copowers are
  Deligne–Kelly products with vector spaces.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect

open Canon

universe u

variable {k : Type u} [Field k] {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Morphisms out of the value of a cocontinuous linear functor are the linear families on the
elements of its argument. -/
theorem bijective_mapLinearMap {G : (code k).Obj ⥤ L} (hG : IsCocontinuousLinear k G)
    (V : (code k).Obj) (Z : L) :
    Function.Bijective fun g : G.obj V ⟶ Z ↦
      haveI := hG.additive
      haveI := hG.linear
      Linear.rightComp k (G.obj (𝟙_ _)) g ∘ₗ G.mapLinearMap k := by
  have := hG.additive
  have := hG.linear
  have h := tensorCopower.bijective_map hG V (𝟙_ _) Z
  have key : ∀ v : Elem V, leftElem V (𝟙_ _) v ≫ (ρ_ V).hom = v := fun v ↦ by
    simp [leftElem, ← unitors_equal]
  refine ⟨fun g g' e ↦ (cancel_epi (G.map (ρ_ V).hom)).1 (h.1 (LinearMap.ext fun v ↦ ?_)),
    fun l ↦ ?_⟩
  · change G.map (leftElem V (𝟙_ _) v) ≫ G.map (ρ_ V).hom ≫ g =
      G.map (leftElem V (𝟙_ _) v) ≫ G.map (ρ_ V).hom ≫ g'
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, key]
    exact LinearMap.congr_fun e v
  · obtain ⟨g, hg⟩ : ∃ g : G.obj (V ⊗ 𝟙_ _) ⟶ Z,
        ∀ v, G.map (leftElem V (𝟙_ _) v) ≫ g = l v :=
      let ⟨g, hg⟩ := h.2 l
      ⟨g, LinearMap.congr_fun hg⟩
    refine ⟨G.map (ρ_ V).inv ≫ g, LinearMap.ext fun v ↦ ?_⟩
    refine Eq.trans ?_ (hg v)
    change G.map v ≫ G.map (ρ_ V).inv ≫ g = G.map (leftElem V (𝟙_ _) v) ≫ g
    conv_lhs => rw [← key v]
    simp

/-- A transformation of cocontinuous linear functors is given by its value at the unit. -/
theorem bijective_app_unit {G G' : (code k).Obj ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') :
    Function.Bijective fun η : G ⟶ G' ↦ η.app (𝟙_ (code k).Obj) := by
  have := hG.additive
  have := hG.linear
  have := hG'.additive
  have := hG'.linear
  refine ⟨fun η θ h ↦ NatTrans.ext (funext fun V ↦ (bijective_mapLinearMap hG V _).1
    (LinearMap.ext fun v ↦ ?_)), fun f ↦ ?_⟩
  · change G.map v ≫ η.app V = G.map v ≫ θ.app V
    rw [η.naturality, θ.naturality, show η.app (𝟙_ _) = θ.app _ from h]
  choose a ha using fun V ↦
    (bijective_mapLinearMap hG V (G'.obj V)).2 (Linear.leftComp k _ f ∘ₗ G'.mapLinearMap k)
  have ha' : ∀ V (v : Elem V), G.map v ≫ a V = f ≫ G'.map v := fun V v ↦
    LinearMap.congr_fun (ha V) v
  refine ⟨{ app := a,
            naturality := fun V W g ↦
              (bijective_mapLinearMap hG V _).1 (LinearMap.ext fun v ↦ ?_) }, ?_⟩
  · change G.map v ≫ G.map g ≫ a W = G.map v ≫ a V ≫ G'.map g
    rw [← Functor.map_comp_assoc, ha' W, reassoc_of% (ha' V v), Functor.map_comp]
  · simpa using ha' (𝟙_ _) (𝟙 _)

/-- The unit of the code of vector spaces generates freely. -/
theorem isFreeOn_unit : IsFreeOn k (𝟙_ (code k).Obj) where
  smul_bijective := bijective_smul_id
  app_bijective _ _ _ _ _ _ _ hG hG' := bijective_app_unit hG hG'
  exists_obj_iso L _ _ _ _ x :=
    let c := (Copower.exists_copower (k := k) (C := L)).some
    ⟨c.act.flip.obj x, c.cocontinuous_right x, ⟨c.unitIso x⟩⟩

variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

/-- Copowers are natural transformations from the copower by the unit. -/
theorem Copower.ι_eq (c : Copower k C) (V : (code k).Obj) (X : C) (v : Elem V) :
    c.ι V X v = (c.unitIso X).inv ≫ (c.act.map v).app X := by
  refine ((c.ι_left v X (𝟙 _)).trans ?_).symm
  rw [Category.id_comp]

/-- A copower exhibits a category as the Deligne–Kelly product of vector spaces with it. -/
theorem Copower.isDeligneKellyProduct [IsLocallyPresentable.{u} C] (c : Copower k C) :
    IsDeligneKellyProduct k c.act where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := ⟨c.cocontinuous_left, c.cocontinuous_right⟩
  isEquivalence L _ _ _ _ := by
    let hc : IsCocontinuousBilinear k c.act := ⟨c.cocontinuous_left, c.cocontinuous_right⟩
    let Φ := hc.postcomp k L
    have : Φ.Faithful := ⟨fun {G G'} α β h ↦ by
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦ ?_))
      have e : α.hom.app _ = β.hom.app _ :=
        congrArg (fun τ ↦ (τ.hom.app (𝟙_ (code k).Obj)).app X) h
      rw [← cancel_epi (G.obj.map (c.unitIso X).hom), α.hom.naturality, β.hom.naturality, e]⟩
    have : Φ.Full := ⟨fun {G G'} θ ↦ by
      have hθ : ∀ {V W : (code k).Obj} (f : V ⟶ W) (X : C),
          G.obj.map ((c.act.map f).app X) ≫ (θ.hom.app W).app X =
            (θ.hom.app V).app X ≫ G'.obj.map ((c.act.map f).app X) := fun f X ↦
        congrArg (NatTrans.app · X) (θ.hom.naturality f)
      let α : G.obj ⟶ G'.obj :=
        { app := fun X ↦ G.obj.map (c.unitIso X).inv ≫ (θ.hom.app (𝟙_ _)).app X ≫
            G'.obj.map (c.unitIso X).hom
          naturality := fun X Y g ↦ by
            have h := (θ.hom.app (𝟙_ _)).naturality g
            have e := c.unitIso_naturality g
            simp only [TensModel.bimap, CategoryTheory.Functor.map_id, NatTrans.id_app,
              Category.id_comp] at e
            have e' : g ≫ (c.unitIso Y).inv = (c.unitIso X).inv ≫ (c.act.obj _).map g := by
              rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
            rw [← Functor.map_comp_assoc, e', Functor.map_comp_assoc]
            simp only [Category.assoc]
            refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
              (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).trans
                (Category.assoc _ _ _).symm)))
            exact (G'.obj.map_comp _ _).symm.trans ((congrArg _ e).trans (G'.obj.map_comp _ _)) }
      refine ⟨ObjectProperty.homMk α, ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V ↦
        NatTrans.ext (funext fun X ↦ ?_)))⟩
      change α.app (c.obj V X) = (θ.hom.app V).app X
      have := G.property.additive
      have := G.property.linear
      refine (c.bijective_map G.property V X _).1 (LinearMap.ext fun v ↦ ?_)
      change G.obj.map (c.ι V X v) ≫ _ = G.obj.map (c.ι V X v) ≫ _
      rw [α.naturality, ι_eq, G.obj.map_comp]
      refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ?_))).trans
          (congrArg (_ ≫ ·) (hθ v X).symm)).trans (Category.assoc _ _ _).symm)
      exact (G'.obj.map_comp _ _).symm.trans (congrArg _ (Iso.hom_inv_id_assoc _ _))⟩
    have : Φ.EssSurj := ⟨fun F ↦ by
      let G : C ⥤ L := F.obj.obj (𝟙_ (code k).Obj)
      have hG : IsCocontinuousLinear k G := F.property.cocontinuousLinear_left _
      choose a ha using fun V X ↦ (c.bijective_map hG V X ((F.obj.obj V).obj X)).2
        (haveI := (F.property.cocontinuousLinear_right X).additive
         haveI := (F.property.cocontinuousLinear_right X).linear
         (F.obj.flip.obj X).mapLinearMap k)
      choose b hb using fun V X ↦
        (bijective_mapLinearMap (F.property.cocontinuousLinear_right X) V (G.obj (c.obj V X))).2
          (haveI := hG.additive
           haveI := hG.linear
           G.mapLinearMap k ∘ₗ c.ι V X)
      have ha' : ∀ V X (v : Elem V), G.map (c.ι V X v) ≫ a V X = (F.obj.map v).app X :=
        fun V X v ↦ LinearMap.congr_fun (ha V X) v
      have hb' : ∀ V X (v : Elem V), (F.obj.map v).app X ≫ b V X = G.map (c.ι V X v) :=
        fun V X v ↦ LinearMap.congr_fun (hb V X) v
      refine ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun V ↦ NatIso.ofComponents
        (fun X ↦ ({ hom := a V X, inv := b V X, hom_inv_id := ?_, inv_hom_id := ?_ } :
          G.obj (c.obj V X) ≅ (F.obj.obj V).obj X)) ?_) ?_)⟩⟩
      · refine (c.bijective_map hG V X _).1 (LinearMap.ext fun v ↦ ?_)
        change G.map (c.ι V X v) ≫ a V X ≫ b V X = G.map (c.ι V X v) ≫ 𝟙 _
        rw [reassoc_of% (ha' V X v), hb', Category.comp_id]
      · refine (bijective_mapLinearMap (F.property.cocontinuousLinear_right X) V _).1
          (LinearMap.ext fun v ↦ ?_)
        change (F.obj.map v).app X ≫ b V X ≫ a V X = (F.obj.map v).app X ≫ 𝟙 _
        rw [reassoc_of% (hb' V X v), ha', Category.comp_id]
      · intro X Y g
        refine (c.bijective_map hG V X _).1 (LinearMap.ext fun v ↦ ?_)
        change G.map (c.ι V X v) ≫ G.map ((c.act.obj V).map g) ≫ a V Y =
          G.map (c.ι V X v) ≫ a V X ≫ (F.obj.obj V).map g
        rw [← Functor.map_comp_assoc, c.ι_right, Functor.map_comp_assoc, ha',
          reassoc_of% (ha' V X v)]
        exact (F.obj.map v).naturality g
      · intro V W f
        refine NatTrans.ext (funext fun X ↦ (c.bijective_map hG V X _).1 (LinearMap.ext fun v ↦ ?_))
        change G.map (c.ι V X v) ≫ G.map ((c.act.map f).app X) ≫ a W X =
          G.map (c.ι V X v) ≫ a V X ≫ (F.obj.map f).app X
        rw [← Functor.map_comp_assoc, c.ι_left, ha', reassoc_of% (ha' V X v), Functor.map_comp]
        rfl⟩
    have : Φ.IsEquivalence := { }
    exact (Φ.asEquivalence.core).isEquivalence_functor

end BraidedDualizability.TensModel.UnitVect

end
