import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.PairsFibre

/-!
# Pairs over a point

Pairs of a theory without critical points and a family of caps, cut at any set of components,
restrict to the base with a cell attached by a weak equivalence as soon as, over the constant map
at every object, the pairs of a pointed theory and a family of caps give the pointed maps out of
the cell by their value.  The maps constant on the boundary of the cell are the pointed maps out
of it up to a weak equivalence.

## Main definitions

* `TangleGeneral.DimensionOne.pairsι`: the pairs over a point among all pairs.
* `TangleGeneral.DimensionOne.toPointedMapSpace`: maps constant on the base as pointed maps.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_pairs_of_strictFibres`
* `TangleGeneral.DimensionOne.isWeakEquivalence_toPointedMapSpace`, `kanComplex_constFibre`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral

namespace DimensionOne

open TangleGeneral.Pointed

variable {N : ℕ} {A₀ R O L : NUpleSimplicialSpace.{0} N} {C : NUpleSimplicialSpace.{0} N}
  (x : C.Obj)

/-- The chosen components over the source of a map are the base change of the chosen ones. -/
theorem isPullback_components_preimage {Q' Q : SSet.{0}} (k : Q' ⟶ Q) (U : Set (SSet.π₀ Q)) :
    IsPullback
      (componentsLift U ((componentsSubcomplex Q' (SSet.mapπ₀ k ⁻¹' U)).ι ≫ k) fun z ↦
        (SSet.mapπ₀_mk k _) ▸ Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
      (componentsSubcomplex Q' (SSet.mapπ₀ k ⁻¹' U)).ι (componentsSubcomplex Q U).ι k := by
  refine ⟨⟨Canon.componentsLift_ι _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
    componentsLift _ s.snd fun z ↦ ?_) (fun s ↦ ?_) (fun s ↦ Canon.componentsLift_ι _ _ _)
    (fun s m _ h₂ ↦ ?_)⟩⟩
  · rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← s.condition]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex U _
  · refine (cancel_mono (componentsSubcomplex Q U).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Canon.componentsLift_ι U _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ k) (Canon.componentsLift_ι _ _ _)).trans s.condition.symm)
  · exact (cancel_mono (componentsSubcomplex Q' _).ι).1
      (h₂.trans (Canon.componentsLift_ι _ _ _).symm)

/-- The maps constant at `x` on the base, among the pointed maps. -/
def toPointedMapSpace (g : A₀ ⟶ R) : constFibre g x ⟶ pointedMapSpace g C x :=
  hoPullback.lift (a := constFibreι g x ≫ (HigherCat.Bridge.coherentNatIso R C).inv)
    (b := pullback.snd _ _) (f := coherentNat.precomp g C)
    (g := SSet.const (coherentNat.ofNatTrans (A₀.constAt x))) (by
      rw [HigherCat.Bridge.precomp_eq, Category.assoc, Iso.inv_hom_id_assoc,
        pullback.condition_assoc]
      congr 1)

/-- The maps constant at `x` on the base are the pointed maps, up to a weak equivalence. -/
theorem isWeakEquivalence_toPointedMapSpace (hC : ∀ d, SSet.KanComplex (C.obj d)) (g : A₀ ⟶ R)
    [Mono g] : HigherCat.IsWeakEquivalence (toPointedMapSpace x g) := by
  have := HigherCat.Bridge.fibration_precomp g hC
  have hc : constPoint A₀ C x ≫ (HigherCat.Bridge.coherentNatIso A₀ C).inv =
      SSet.const (coherentNat.ofNatTrans (A₀.constAt x)) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app
      (HigherCat.Bridge.coherentNatIso A₀ C).hom_inv_id _) _)
  have sq : IsPullback (constFibreι g x ≫ (HigherCat.Bridge.coherentNatIso R C).inv)
      (pullback.snd _ _) (coherentNat.precomp g C)
      (SSet.const (coherentNat.ofNatTrans (A₀.constAt x))) :=
    (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _)
      (HigherCat.Bridge.coherentNatIso R C).symm (Iso.refl _)
      (HigherCat.Bridge.coherentNatIso A₀ C).symm (by simp) (by simp)
      (by simp [HigherCat.Bridge.precomp_eq]) (by simp [hc])
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst sq

/-- The maps constant at `x` on a monomorphism form a Kan complex. -/
theorem kanComplex_constFibre (hC : ∀ d, SSet.KanComplex (C.obj d)) (g : A₀ ⟶ R) [Mono g] :
    SSet.KanComplex (constFibre g x) :=
  have := Canon.mapSpace.fibration_precomp g
    (Canon.InjectiveReplacement.isInjectivelyFibrant hC)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : Fibration (pullback.snd (mapSpace.precomp g (Canon.InjectiveReplacement.obj C))
      (constPoint A₀ C x)) := fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  isFibrant_of_fibration (pullback.snd (mapSpace.precomp g (Canon.InjectiveReplacement.obj C))
    (constPoint A₀ C x))

/-- The comparison with pointed maps is natural for restriction. -/
@[reassoc]
theorem constFibreMap_toPointedMapSpace {A₁ R' : NUpleSimplicialSpace.{0} N} {g : A₀ ⟶ R}
    {g' : A₁ ⟶ R'} (a : A₁ ⟶ A₀) (f : R' ⟶ R) (w : g' ≫ f = a ≫ g) :
    constFibreMap a f w x ≫ toPointedMapSpace x g' =
      toPointedMapSpace x g ≫ pointedMapSpace.map a f w C x := by
  unfold toPointedMapSpace pointedMapSpace.map
  rw [hoPullback.comp_lift, hoPullback.lift_map]
  refine hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [constFibreMap_ι_assoc, Category.assoc, HigherCat.Bridge.precomp_eq, Iso.inv_hom_id_assoc]

variable (j : A₀ ⟶ R) (v : O ⟶ R) (i : O ⟶ L)

/-- The pairs of a theory constant on the base and a family of caps, among all pairs. -/
abbrev pairsι :
    pullback (pullback.fst (mapSpace.precomp j (Canon.InjectiveReplacement.obj C))
        (constPoint A₀ C x) ≫ mapSpace.precomp v (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) ⟶
    pullback (mapSpace.precomp v (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

/-- The pairs over a point are the fibre of all pairs. -/
theorem isPullback_pairsι :
    IsPullback (pairsι x j v i) (pullback.fst _ _ ≫ pullback.snd _ _)
      (pullback.fst _ _ ≫ mapSpace.precomp j (Canon.InjectiveReplacement.obj C))
      (constPoint A₀ C x) := by
  refine IsPullback.paste_vert ?_ (IsPullback.of_hasPullback _ _)
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := mapSpace.precomp i _)
    (h₂₂ := mapSpace.precomp v _) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback _ _).flip
  rw [pullback.lift_snd]
  exact (IsPullback.of_hasPullback _ _).flip

/-- **Pairs over a point, in strict fibres.** Over a levelwise contractible base, restriction of
pairs in any set `U` of components to the base with a cell attached is a weak equivalence as soon
as, at every object, the value at the cell is one on the pairs over the constant map. -/
theorem isWeakEquivalence_pairs_of_strictFibres {B₀ B : NUpleSimplicialSpace.{0} N}
    {a : B₀ ⟶ A₀} {b : B₀ ⟶ B} [Mono (pushout.inl a b)]
    (hC : ∀ d, SSet.KanComplex (C.obj d))
    (hA₀ : ∀ d, HigherCat.IsWeakEquivalence (toUnit (A₀.obj d))) [Mono i]
    (p : pushout a b ⟶ R) [Mono (pushout.inl a b ≫ p)]
    (U : Set (SSet.π₀ (pullback (mapSpace.precomp v (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))))
    (h : ∀ y : C.Obj, Canon.IsWeakEquivalence
      ((componentsSubcomplex _ (SSet.mapπ₀ (pairsι y (pushout.inl a b ≫ p) v i) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫ constFibreMap (g := pushout.inl a b ≫ p) (g' := b) a
          (pushout.inr a b ≫ p)
          (by rw [← Category.assoc, ← pushout.condition, Category.assoc]) y)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ U).ι ≫ pullback.fst _ _ ≫
      mapSpace.precomp p (Canon.InjectiveReplacement.obj C)) := by
  have hf := Canon.InjectiveReplacement.isInjectivelyFibrant hC
  have := Canon.mapSpace.fibration_precomp i hf
  have := Canon.fibration_componentsSubcomplex_ι _ U
  have := Canon.mapSpace.fibration_precomp (pushout.inl a b ≫ p) hf
  have := Canon.mapSpace.fibration_precomp (pushout.inl a b) hf
  have : Fibration (pullback.fst (mapSpace.precomp v (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  have w : ((componentsSubcomplex _ U).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp p (Canon.InjectiveReplacement.obj C)) ≫
          mapSpace.precomp (pushout.inl a b) _ =
      (componentsSubcomplex _ U).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp (pushout.inl a b ≫ p) _ := by
    rw [Category.assoc, Category.assoc, ← Canon.mapSpace.precomp_comp]
  refine isWeakEquivalence_mapSpace_of_fibres hC hA₀ _ w fun y ↦
    (isWeakEquivalence_fibreMap_iff w _).2 ?_
  -- the fibre of the pairs, and the fibre of the attachment as the fibre of the cell
  have sq := (isPullback_components_preimage _ U).paste_vert
    (isPullback_pairsι y (pushout.inl a b ≫ p) v i)
  have sq' := (IsPullback.of_hasPullback (mapSpace.precomp (pushout.inl a b)
      (Canon.InjectiveReplacement.obj C)) (constPoint A₀ C y)).flip.paste_vert
    (Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout a b)
      (Canon.InjectiveReplacement.obj C))
  rw [constPoint_precomp] at sq'
  rw [← HigherCat.Bridge.isWeakEquivalence_iff]
  have h₁ : Canon.IsWeakEquivalence sq.isoPullback.hom := .of_isIso _
  have h₂ : Canon.IsWeakEquivalence sq'.flip.isoPullback.hom := .of_isIso _
  refine (Canon.IsWeakEquivalence.comp_iff_right h₁).1
    ((Canon.IsWeakEquivalence.comp_iff_left h₂).1 ?_)
  convert h y using 1
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp [pullback.map, pullback.lift_fst_assoc, ← Canon.mapSpace.precomp_comp]
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) (Canon.componentsLift_ι _ _ _)).trans ?_
  simp [pullback.lift_fst_assoc]

end DimensionOne

end TangleGeneral
