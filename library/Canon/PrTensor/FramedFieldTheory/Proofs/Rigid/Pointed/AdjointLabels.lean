/-
Adjoints of pointed labels.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CounitFree
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointPaste
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointCarriers
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.TransportLabel

/-!
# Adjoints of pointed labels

Let `C : i ⟶ j` be a labelled 1-morphism of a sub-4-category closed under carriers, `p` and `q`
the points of its ends, and suppose that 1-morphisms out of the vector spaces are adjoint to
their opposites by free units and counits. An adjoint of `C` then has a label on the opposite of
the tensor category of `p ≫ C`, with the unit and counit of the adjunction whiskered by the points
in the sub-4-category: read as loops, the transpose of a generating class between `p ≫ C` and `q`
is the free unit of `p ≫ C` followed by it, so it has a generator itself.

* `BraidedDualizability.RigidField.FreeAdjoints`: free adjunctions with opposites.
* `BraidedDualizability.RigidField.exists_rightAdjointLabel`: right adjoints.
* `BraidedDualizability.RigidField.exists_leftAdjointLabel`: left adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne AdjointOne BraidedDualizability.AdjointPaste

attribute [local instance] brBraided CentralAlg.leftAction CentralAlg.rightAction
  CenteredBimod.leftAction CenteredBimod.rightAction CentralAlg.Composite.monoidal
  PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison P.complete B)

/-- The label of the opposite of a labelled 1-morphism. -/
abbrev mopLabel {i j : (oneLabels P).Bicat C₀} (f : i ⟶ j) : j ⟶ i :=
  (⟨mopAlg ((oneLabels P).label C₀ f).1, trivial⟩ : (⊤ : SubBrTens k).One j.val i.val)

/-- The label of the other opposite of a labelled 1-morphism. -/
abbrev mopInvLabel {i j : (oneLabels P).Bicat C₀} (f : i ⟶ j) : j ⟶ i :=
  (⟨mopInvAlg ((oneLabels P).label C₀ f).1, trivial⟩ : (⊤ : SubBrTens k).One j.val i.val)

/-- Every 1-morphism out of the vector spaces is left adjoint to its opposite with a unit, and
right adjoint to the other opposite with a counit, free along the second factor. -/
structure FreeAdjoints : Prop where
  out {j : (oneLabels P).Bicat C₀} (d : vectObj P C₀ ⟶ j) :
    ∃ adj : d ⊣ mopLabel P C₀ d, FreeIntoSnd adj.unit
  into {j : (oneLabels P).Bicat C₀} (d : vectObj P C₀ ⟶ j) :
    ∃ adj : mopInvLabel P C₀ d ⊣ d, FreeOutOfSnd adj.counit

variable {P C₀} {i j : (oneLabels P).Bicat C₀}

/-- A 1-morphism is right free on its opposite. -/
theorem isEquivalence_left_mopLabel {f : i ⟶ j}
    (hf : (((oneLabels P).label C₀ f).1.right ⋙
      Center.forget ((oneLabels P).label C₀ f).1.carrier).IsEquivalence) :
    (((oneLabels P).label C₀ (mopLabel P C₀ f)).1.left ⋙
      Center.forget ((oneLabels P).label C₀ (mopLabel P C₀ f)).1.carrier).IsEquivalence := by
  let F := ((oneLabels P).label C₀ f).1
  have : (MonoidalOpposite.mopEquiv F.carrier).functor.IsEquivalence := inferInstance
  exact @Functor.isEquivalence_of_iso _ _ _ _
    ((F.right ⋙ Center.forget F.carrier) ⋙ (MonoidalOpposite.mopEquiv F.carrier).functor) _
    ((algBackIso (alg F).mop).leftForget.symm :)
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hf this)

/-- A 1-morphism is right free on its other opposite. -/
theorem isEquivalence_left_mopInvLabel {f : i ⟶ j}
    (hf : (((oneLabels P).label C₀ f).1.right ⋙
      Center.forget ((oneLabels P).label C₀ f).1.carrier).IsEquivalence) :
    (((oneLabels P).label C₀ (mopInvLabel P C₀ f)).1.left ⋙
      Center.forget ((oneLabels P).label C₀ (mopInvLabel P C₀ f)).1.carrier).IsEquivalence := by
  let F := ((oneLabels P).label C₀ f).1
  have : (MonoidalOpposite.mopEquiv F.carrier).functor.IsEquivalence := inferInstance
  exact @Functor.isEquivalence_of_iso _ _ _ _
    ((F.right ⋙ Center.forget F.carrier) ⋙ (MonoidalOpposite.mopEquiv F.carrier).functor) _
    ((algBackIso (alg F).mopInv).leftForget.symm :)
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hf this)

variable {l o : (oneLabels P).Bicat C₀}

/-- A loop between equal labels has both generators. -/
theorem generators_eqToHom {f g : vectObj P C₀ ⟶ vectObj P C₀} (e : f = g) :
    HasRightGenerator P (eqToHom e) ∧ HasLeftGenerator P (eqToHom e) := by
  subst e
  exact ⟨hasRightGenerator_id P f, hasLeftGenerator_id P f⟩

/-- A 1-morphism `G` with `G ≫ t` identified with `D`, for `t` left free and a right free `q`, has
a label on the tensor category of `D` for which the identification, read as loops, has both
generators. -/
theorem exists_label_along {q : o ⟶ i} (hq : (((oneLabels P).label C₀ q).1.right ⋙
      Center.forget ((oneLabels P).label C₀ q).1.carrier).IsEquivalence)
    {t : j ⟶ l} (ht : (((oneLabels P).label C₀ t).1.left ⋙
      Center.forget ((oneLabels P).label C₀ t).1.carrier).IsEquivalence)
    {D : i ⟶ l} {G : i ⟶ j} (ι : D ≅ G ≫ t) :
    ∃ (G' : i ⟶ j) (θ : G ≅ G'),
      ((oneLabels P).label C₀ G').1.toTensCat = ((oneLabels P).label C₀ D).1.toTensCat ∧
        HasRightGenerator P
          (forgetMap (q ◁ (ι.hom ≫ θ.hom ▷ t) ≫ (α_ q G' t).inv) ≫ (fstIso ht (q ≫ G')).inv) ∧
        HasLeftGenerator P
          (forgetMap (q ◁ (ι.hom ≫ θ.hom ▷ t) ≫ (α_ q G' t).inv) ≫ (fstIso ht (q ≫ G')).inv) := by
  let J : q ≫ D ≅ (q ≫ G) ≫ t := whiskerLeftIso q ι ≪≫ (α_ q G t).symm
  let E : forgetObj D ≅ forgetObj G :=
    sndIso hq D ≪≫ (forgetFunctor o l).mapIso J ≪≫ (fstIso ht (q ≫ G)).symm ≪≫
      (sndIso hq G).symm
  obtain ⟨G', θ, e, h, hθ⟩ := exists_label_of_forgetIso E
  refine ⟨G', θ.symm, h, ?_⟩
  have hinv : forgetMap θ.inv = E.inv ≫ eqToHom e.symm := by
    have h₁ : forgetMap θ.hom ≫ forgetMap θ.inv = 𝟙 _ := by
      rw [← forgetMap_comp, θ.hom_inv_id, forgetMap_id]
    rw [hθ, Category.assoc] at h₁
    have h₂ := congrArg (E.inv ≫ eqToHom e.symm ≫ ·) h₁
    simpa using h₂
  have key : forgetMap (q ◁ (ι.hom ≫ θ.symm.hom ▷ t) ≫ (α_ q G' t).inv) ≫
      (fstIso ht (q ≫ G')).inv =
      (sndIso hq D).inv ≫ eqToHom e.symm ≫ (sndIso hq G').hom := by
    have h₁ : q ◁ (ι.hom ≫ θ.symm.hom ▷ t) ≫ (α_ q G' t).inv = J.hom ≫ (q ◁ θ.inv) ▷ t := by
      simp [J]
    have h₀ : forgetMap ((q ◁ θ.inv) ▷ t) ≫ (fstIso ht (q ≫ G')).inv =
        (fstIso ht (q ≫ G)).inv ≫ forgetMap (q ◁ θ.inv) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, fstIso_naturality]
    rw [h₁, forgetMap_comp, Category.assoc, h₀]
    have h₂ : forgetMap (q ◁ θ.inv) =
        (sndIso hq G).inv ≫ forgetMap θ.inv ≫ (sndIso hq G').hom := by
      rw [Iso.eq_inv_comp, sndIso_naturality]
    rw [h₂, hinv]
    simp [E, forgetFunctor, ← reassoc_of% forgetMap_comp, forgetMap_id]
  rw [key]
  obtain ⟨hr, hl⟩ := generators_eqToHom e.symm
  have := (sndIso hq D).isIso_hom
  exact ⟨((hasRightGenerator_sndIso hq D).inv.comp (hr.comp (hasRightGenerator_sndIso hq G'))) |>
      fun x => by simpa using x,
    ((hasLeftGenerator_sndIso hq D).inv.comp (hl.comp (hasLeftGenerator_sndIso hq G'))) |>
      fun x => by simpa using x⟩

variable {R : SubBrTens k}

section Transpose

variable {p : vectObj P C₀ ⟶ i} {q : vectObj P C₀ ⟶ j}
  (hp : (((oneLabels P).label C₀ p).1.right ⋙
    Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence)
  (hq : (((oneLabels P).label C₀ q).1.right ⋙
    Center.forget ((oneLabels P).label C₀ q).1.carrier).IsEquivalence)
  {p' : i ⟶ vectObj P C₀} (ht : (((oneLabels P).label C₀ p').1.left ⋙
    Center.forget ((oneLabels P).label C₀ p').1.carrier).IsEquivalence)
  {D' : j ⟶ vectObj P C₀} {C : i ⟶ j} {G : j ⟶ i}

include hp in
/-- A unit free along the second factor into a composite with a free point is free as a loop. -/
theorem hasRightGenerator_forget_unit {t : i ⟶ vectObj P C₀}
    {γ : 𝟙 (vectObj P C₀) ⟶ p ≫ t} (hγ : FreeIntoSnd γ) :
    HasRightGenerator P (forgetMap γ) := by
  have : (sndInclusion (labelComposite p t)).IsEquivalence :=
    isEquivalence_sndInclusion hp (labelComposite p t)
  have : ((labelComposite p t).balanced.functor.obj
      (MonoidalCategoryStruct.tensorUnit _)).IsEquivalence :=
    Functor.isEquivalence_of_iso (sndInclusionIso (labelComposite p t))
  exact hasRightGenerator_forgetMap_iff.2 (freeIntoSnd_iff.1 hγ)

include hp hq in
/-- The transpose along an adjunction of a class with a left generator has a right generator,
when the composite adjunction has free units. -/
theorem hasRightGenerator_transpose (adjP : p ⊣ p') (hγ : FreeIntoSnd adjP.unit) (adj : C ⊣ G)
    {η : 𝟙 (vectObj P C₀) ⟶ (p ≫ C) ≫ D'} (hη : FreeIntoSnd η) (ι : D' ≅ G ≫ p')
    (hι : η ≫ (p ≫ C) ◁ ι.hom = (adjP.comp adj).unit)
    (hJ : HasRightGenerator P
      (forgetMap (q ◁ ι.hom ≫ (α_ q G p').inv) ≫ (fstIso ht (q ≫ G)).inv))
    {rev : p ≫ C ⟶ q} (hrev : HasLeftGenerator P rev) :
    HasRightGenerator P ((ρ_ p).inv ≫ p ◁ adj.unit ≫ (α_ p C G).inv ≫ rev ▷ G) := by
  have hh : HasRightGenerator P (forgetMap (η ≫ rev ▷ D')) := by
    obtain ⟨M, m, hM, hm⟩ := hη
    obtain ⟨N, hN, n, hn⟩ := hrev
    obtain ⟨Z, z, e, hz⟩ := exists_generator_comp_whiskerRight M m hm N n fun _ c =>
      hcomposite_left_generator_of_generators c n _ hn
        (@Functor.isEquivalence_of_iso _ _ _ _ _ _ (MonoidalCategory.rightUnitorNatIso _).symm
          CategoryTheory.Equivalence.refl.isEquivalence_functor)
    rw [hM, hN] at e
    rw [e]
    exact hasRightGenerator_forget_unit hq ⟨Z, z, rfl, hz⟩
  refine hasRightGenerator_forgetMap_iff.1 ?_
  have hγ' := (hasRightGenerator_forget_unit hp hγ).comp
    ((hasRightGenerator_fstIso ht p).inv)
  rw [IsIso.Iso.inv_hom] at hγ'
  refine hγ'.of_comp ?_
  have key := congrArg forgetMap (unit_paste adj adjP ι hι rev)
  generalize hs : (ρ_ p).inv ≫ p ◁ adj.unit ≫ (α_ p C G).inv ≫ rev ▷ G = s at key ⊢
  rw [forgetMap_comp, forgetMap_comp] at key
  have hn : forgetMap (s ▷ p') =
      (fstIso ht p).inv ≫ forgetMap s ≫ (fstIso ht (q ≫ G)).hom := by
    rw [Iso.eq_inv_comp, fstIso_naturality]
  have e : (forgetMap adjP.unit ≫ (fstIso ht p).inv) ≫ forgetMap s =
      forgetMap (η ≫ rev ▷ D') ≫
        forgetMap (q ◁ ι.hom ≫ (α_ q G p').inv) ≫ (fstIso ht (q ≫ G)).inv := by
    rw [← Category.assoc (forgetMap (η ≫ _)), Iso.eq_comp_inv]
    simp only [Category.assoc]
    rw [← hn]
    exact key
  rw [e]
  exact hh.comp hJ

include hp in
/-- A counit free along the second factor out of a composite with a free point is free as a
loop. -/
theorem hasLeftGenerator_forget_counit {t : i ⟶ vectObj P C₀}
    {δ : p ≫ t ⟶ 𝟙 (vectObj P C₀)} (hδ : FreeOutOfSnd δ) :
    HasLeftGenerator P (forgetMap δ) := by
  have : (sndInclusion (labelComposite p t)).IsEquivalence :=
    isEquivalence_sndInclusion hp (labelComposite p t)
  have : ((labelComposite p t).balanced.functor.obj
      (MonoidalCategoryStruct.tensorUnit _)).IsEquivalence :=
    Functor.isEquivalence_of_iso (sndInclusionIso (labelComposite p t))
  exact hasLeftGenerator_forgetMap_iff.2 (hasLeftGenerator_of_freeOutOfSnd hδ)

include hp hq in
/-- The transpose along an adjunction of a class with a right generator has a left generator,
when the composite adjunction has free counits. -/
theorem hasLeftGenerator_transpose (adjP : p' ⊣ p) (hδ : FreeOutOfSnd adjP.counit) (adj : G ⊣ C)
    {δ : (p ≫ C) ≫ D' ⟶ 𝟙 (vectObj P C₀)} (hδ' : FreeOutOfSnd δ) (ι : D' ≅ G ≫ p')
    (hι : (p ≫ C) ◁ ι.hom ≫ (adj.comp adjP).counit = δ)
    (hJ : HasLeftGenerator P
      (forgetMap (q ◁ ι.hom ≫ (α_ q G p').inv) ≫ (fstIso ht (q ≫ G)).inv))
    {gen : q ⟶ p ≫ C} (hgen : HasRightGenerator P gen) :
    HasLeftGenerator P (gen ▷ G ≫ (α_ p C G).hom ≫ p ◁ adj.counit ≫ (ρ_ p).hom) := by
  have hh : HasLeftGenerator P (forgetMap (gen ▷ D' ≫ δ)) := by
    obtain ⟨M, m, hM, hm⟩ := hδ'
    obtain ⟨N, hN, n, hn⟩ := hgen
    obtain ⟨Z, z, e, hz⟩ := exists_generator_whiskerRight_comp M m hm N n fun _ c =>
      hcomposite_right_generator_of_generators c n _ hn (regular_right_generator D')
    rw [hM, hN] at e
    rw [e]
    exact hasLeftGenerator_forget_counit hq ⟨Z, z, rfl, hz⟩
  refine hasLeftGenerator_forgetMap_iff.1 ?_
  have key := congrArg forgetMap (counit_paste adj adjP ι hι gen)
  generalize hr : gen ▷ G ≫ (α_ p C G).hom ≫ p ◁ adj.counit ≫ (ρ_ p).hom = r at key ⊢
  have hk : q ◁ ι.hom ≫ (α_ q G p').inv ≫ r ▷ p' ≫ adjP.counit =
      (q ◁ ι.hom ≫ (α_ q G p').inv) ≫ r ▷ p' ≫ adjP.counit := (Category.assoc _ _ _).symm
  rw [hk, forgetMap_comp (q ◁ ι.hom ≫ _), forgetMap_comp (r ▷ p')] at key
  let L : forgetObj (q ≫ D') ≅ forgetObj (q ≫ G) :=
    (forgetFunctor _ _).mapIso (whiskerLeftIso q ι ≪≫ (α_ q G p').symm) ≪≫
      (fstIso ht (q ≫ G)).symm
  have hL : HasLeftGenerator P L.hom := hJ
  refine ((hasLeftGenerator_fstIso ht p).comp (hasLeftGenerator_forget_counit hp hδ)).of_comp ?_
  have hL' := hL.inv
  rw [IsIso.Iso.inv_hom] at hL'
  have hn : forgetMap (r ▷ p') =
      (fstIso ht (q ≫ G)).inv ≫ forgetMap r ≫ (fstIso ht p).hom := by
    rw [Iso.eq_inv_comp, fstIso_naturality]
  have e : forgetMap r ≫ (fstIso ht p).hom ≫ forgetMap adjP.counit =
      L.inv ≫ forgetMap (gen ▷ D' ≫ δ) := by
    rw [Iso.eq_inv_comp, key, hn]
    simp only [L, forgetFunctor, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Category.assoc]
  rw [e]
  exact hL'.comp hh

end Transpose

/-- **Right adjoints of pointed labels.** A right adjoint of a 1-morphism of a sub-4-category
closed under carriers has a label in it, with the whiskered unit and counit. -/
theorem exists_rightAdjointLabel (hA : FreeAdjoints P C₀) (hR : CarrierClosed P C₀ R)
    (hi : R.obj i.val.1) {C : i ⟶ j} (hC : IsOneIn P C₀ R C) {G : j ⟶ i} (adj : C ⊣ G) :
    ∃ (G' : j ⟶ i) (θ : G ≅ G'), IsOneIn P C₀ R G' ∧
      (∃ s : pointLabel P C₀ i ⟶ pointLabel P C₀ j ≫ G', HasRightGenerator P s) ∧
      IsTwoIn P C₀ R ((ρ_ (pointLabel P C₀ i)).inv ≫
        pointLabel P C₀ i ◁ (adj.unit ≫ C ◁ θ.hom) ≫ (α_ (pointLabel P C₀ i) C G').inv) ∧
      IsTwoIn P C₀ R ((α_ (pointLabel P C₀ j) G' C).hom ≫
        pointLabel P C₀ j ◁ (θ.inv ▷ C ≫ adj.counit) ≫ (ρ_ (pointLabel P C₀ j)).hom) := by
  have hp := hR.point i hi
  have hq := hR.point j (R.obj_target hC)
  generalize hp₀ : pointLabel P C₀ i = p at hp ⊢
  generalize hq₀ : pointLabel P C₀ j = q at hq ⊢
  have hpf : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence :=
    hp₀ ▸ isEquivalence_right_point i.val.1
  have hqf : (((oneLabels P).label C₀ q).1.right ⋙
      Center.forget ((oneLabels P).label C₀ q).1.carrier).IsEquivalence :=
    hq₀ ▸ isEquivalence_right_point j.val.1
  obtain ⟨rev, hrev⟩ : ∃ χ : p ≫ C ⟶ q, HasLeftGenerator P χ :=
    hq₀ ▸ exists_hasLeftGenerator_pointLabel (p ≫ C)
  have hD : IsOneIn P C₀ R (p ≫ C) := hp.comp hC
  obtain ⟨adjP, hγ⟩ := hA.out p
  obtain ⟨adjD, hη⟩ := hA.out (p ≫ C)
  have ht := isEquivalence_left_mopLabel hpf
  obtain ⟨ι₀, hι₀⟩ := exists_iso_unit adjD (adjP.comp adj)
  obtain ⟨G', θ, hG', hJ, -⟩ := exists_label_along hqf ht ι₀
  have hG : IsOneIn P C₀ R G' := hR.opposite hi hD hG'
  have hι : adjD.unit ≫ (p ≫ C) ◁ (ι₀ ≪≫ whiskerRightIso θ (mopLabel P C₀ p)).hom =
      (adjP.comp (adj.ofIsoRight θ)).unit := by
    rw [comp_unit_ofIsoRight, ← hι₀]
    simp
  have hs := hasRightGenerator_transpose hpf hqf ht adjP hγ (adj.ofIsoRight θ) hη _ hι hJ hrev
  refine ⟨G', θ, hG, ⟨_, hs⟩, ?_, ?_⟩
  · refine hR.isTwoIn_of_hasRightGenerator hp (hD.comp hG) (hq.comp hG)
      (hasLeftGenerator_whiskerRight hrev G') ?_
    simpa only [Category.assoc, Bicategory.Adjunction.ofIsoRight] using hs
  · refine hR.isTwoIn_of_hasLeftGenerator hD ((hq.comp hG).comp hC) hq
      (hasRightGenerator_whiskerRight hs C) ?_
    have e := unit_zigzag (p := p) (q := q) (adj.ofIsoRight θ) rev
    exact (congrArg (HasLeftGenerator P) e).mpr hrev

/-- **Left adjoints of pointed labels.** A left adjoint of a 1-morphism of a sub-4-category closed
under carriers has a label in it, with the whiskered unit and counit. -/
theorem exists_leftAdjointLabel (hA : FreeAdjoints P C₀) (hR : CarrierClosed P C₀ R)
    (hi : R.obj i.val.1) {C : i ⟶ j} (hC : IsOneIn P C₀ R C) {G : j ⟶ i} (adj : G ⊣ C) :
    ∃ (G' : j ⟶ i) (θ : G ≅ G'), IsOneIn P C₀ R G' ∧
      (∃ s : pointLabel P C₀ i ⟶ pointLabel P C₀ j ≫ G', HasRightGenerator P s) ∧
      IsTwoIn P C₀ R ((ρ_ (pointLabel P C₀ j)).inv ≫
        pointLabel P C₀ j ◁ (adj.unit ≫ θ.hom ▷ C) ≫ (α_ (pointLabel P C₀ j) G' C).inv) ∧
      IsTwoIn P C₀ R ((α_ (pointLabel P C₀ i) C G').hom ≫
        pointLabel P C₀ i ◁ (C ◁ θ.inv ≫ adj.counit) ≫ (ρ_ (pointLabel P C₀ i)).hom) := by
  have hp := hR.point i hi
  have hq := hR.point j (R.obj_target hC)
  generalize hp₀ : pointLabel P C₀ i = p at hp ⊢
  generalize hq₀ : pointLabel P C₀ j = q at hq ⊢
  have hpf : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence :=
    hp₀ ▸ isEquivalence_right_point i.val.1
  have hqf : (((oneLabels P).label C₀ q).1.right ⋙
      Center.forget ((oneLabels P).label C₀ q).1.carrier).IsEquivalence :=
    hq₀ ▸ isEquivalence_right_point j.val.1
  obtain ⟨gen, hgen⟩ : ∃ χ : q ⟶ p ≫ C, HasRightGenerator P χ :=
    hq₀ ▸ exists_hasRightGenerator_pointLabel P (p ≫ C)
  have hD : IsOneIn P C₀ R (p ≫ C) := hp.comp hC
  obtain ⟨adjP, hδ⟩ := hA.into p
  obtain ⟨adjD, hδ'⟩ := hA.into (p ≫ C)
  have ht := isEquivalence_left_mopInvLabel hpf
  obtain ⟨ι₀, hι₀⟩ := exists_iso_counit adjD (adj.comp adjP)
  obtain ⟨G', θ, hG', -, hJ⟩ := exists_label_along hqf ht ι₀
  have hG : IsOneIn P C₀ R G' := hR.opposite hi hD hG'
  obtain ⟨s, hs⟩ : ∃ χ : p ⟶ q ≫ G', HasRightGenerator P χ :=
    hp₀ ▸ exists_hasRightGenerator_pointLabel P (q ≫ G')
  have hι : (p ≫ C) ◁ (ι₀ ≪≫ whiskerRightIso θ (mopInvLabel P C₀ p)).hom ≫
      ((adj.ofIsoLeft θ).comp adjP).counit = adjD.counit := by
    rw [comp_counit_ofIsoLeft, ← hι₀]
    simp
  have hr := hasLeftGenerator_transpose hpf hqf ht adjP hδ (adj.ofIsoLeft θ) hδ' _ hι hJ hgen
  refine ⟨G', θ, hG, ⟨s, hs⟩, ?_, ?_⟩
  · refine hR.isTwoIn_of_hasRightGenerator hq ((hq.comp hG).comp hC) hD
      (hasLeftGenerator_whiskerRight hr C) ?_
    have e := counit_zigzag (p := p) (q := q) (adj.ofIsoLeft θ) gen
    exact (congrArg (HasRightGenerator P) e).mpr hgen
  · exact hR.isTwoIn_of_hasLeftGenerator (hq.comp hG) (hD.comp hG) hp
      (hasRightGenerator_whiskerRight hgen G') hr

end BraidedDualizability.RigidField

end
