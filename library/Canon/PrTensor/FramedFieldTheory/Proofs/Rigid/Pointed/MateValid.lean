/-
Mates of pointed adjunctions are valid pointings.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.RegularRight
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointOne

/-!
# Mates of pointed adjunctions

Let `ι ⊣ K` be an adjunction between objects with points `p` and `r`, with `p ≫ ι` identified
with `r`, and let `t ≫ K` be identified with `p`. The mate `r ⟶ t` of the two identifications is
a valid pointing of `t`: read as labels, its composite with the left adjoint of `t` and the counit
is the free counit of `p`, so its transpose has a right generator.

* `BraidedDualizability.RigidField.exists_label_mate`: the label of the mate.
* `BraidedDualizability.RigidField.isValid_mate`: the mate is valid.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability

namespace AdjointPaste

variable {B : Type u'} [Bicategory.{w, w'} B] {o a b : B}

/-- The counit of a composite adjunction is the counit of the second one after the mate of the
identifications. -/
theorem mate_counit {p : o ⟶ a} {r : o ⟶ b} {ι : a ⟶ b} {K : b ⟶ a} {E : o ⟶ b} {E' : b ⟶ o}
    (adj : ι ⊣ K) (adjE : E' ⊣ E) (u : p ≫ ι ≅ r) (e : p ≅ E ≫ K) :
    ((α_ p ι E').inv ≫ u.hom ▷ E') ≫
        (u.inv ≫ e.hom ▷ ι ≫ (α_ E K ι).hom ≫ E ◁ adj.counit ≫ (ρ_ E).hom) ▷ E' ≫ adjE.counit =
      ((adj.comp adjE).ofIsoRight e.symm).counit := by
  simp only [Adjunction.ofIsoRight, Bicategory.Adjunction.comp_counit,
    Bicategory.Adjunction.compCounit]
  calc _ = 𝟙 _ ⊗≫ (u.hom ≫ u.inv) ▷ E' ⊗≫ e.hom ▷ ι ▷ E' ⊗≫ E ◁ adj.counit ▷ E' ⊗≫
        adjE.counit := by bicategory
    _ = _ := by rw [Iso.hom_inv_id, Iso.symm_inv]; bicategory

/-- A 2-morphism is the transpose of its composite with a counit. -/
theorem transpose_counit {r : o ⟶ b} {C : b ⟶ o} {E : o ⟶ b} (adj : C ⊣ E) (τ : r ⟶ E) :
    (ρ_ r).inv ≫ r ◁ adj.unit ≫ (α_ r C E).inv ≫ (τ ▷ C ≫ adj.counit) ▷ E ≫ (λ_ E).hom = τ := by
  calc _ = 𝟙 _ ⊗≫ (r ◁ adj.unit ≫ τ ▷ (C ≫ E)) ⊗≫ adj.counit ▷ E ⊗≫ 𝟙 _ := by bicategory
    _ = τ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [rightZigzag]; bicategory
    _ = τ := by rw [adj.right_triangle]; bicategory

end AdjointPaste

namespace RigidField

open Reading LevelOne AdjointOne BraidedDualizability.AdjointPaste

attribute [local instance] brBraided CentralAlg.leftAction CentralAlg.rightAction
  CenteredBimod.leftAction CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

/-- The two opposites of an algebra have one tensor category. -/
theorem toTensCat_mopInvAlg {X Y : BrTensCat k} (C : CentralAlg X Y) :
    (mopInvAlg C).toTensCat = (mopAlg C).toTensCat :=
  rfl

/-- **The label of a mate.** Let `ι ⊣ K` between labelled objects of `RigidBrTens`, with
`p ≫ ι` identified with the point `r` of the target and the point `p` of the source with `E ≫ K`.
The mate `r ⟶ E` is a class with a right generator followed by an identification. -/
theorem exists_label_mate (hA : FreeAdjoints P C₀) (hR : R.IsRigidBrTens)
    {i w : (oneLabels P).Bicat C₀} (hi : R.obj i.val.1) (hw : R.obj w.val.1) {ι : i ⟶ w}
    (u : pointLabel P C₀ i ≫ ι ≅ pointLabel P C₀ w) {K : w ⟶ i} (adj : ι ⊣ K)
    {E : vectObj P C₀ ⟶ w} (e : pointLabel P C₀ i ≅ E ≫ K) :
    ∃ (D : vectObj P C₀ ⟶ w) (gen : pointLabel P C₀ w ⟶ D) (θ : D ≅ E),
      IsOneIn P C₀ R D ∧ HasRightGenerator P gen ∧
        gen ≫ θ.hom =
          u.inv ≫ e.hom ▷ ι ≫ (α_ E K ι).hom ≫ E ◁ adj.counit ≫ (ρ_ E).hom := by
  generalize hτ : u.inv ≫ e.hom ▷ ι ≫ (α_ E K ι).hom ≫ E ◁ adj.counit ≫ (ρ_ E).hom = τ
  have hcl : CarrierClosed P C₀ R := .of_rigid hR
  have hp : IsOneIn P C₀ R (pointLabel P C₀ i) := hcl.point i hi
  have hr : IsOneIn P C₀ R (pointLabel P C₀ w) := hcl.point w hw
  generalize hp₀ : pointLabel P C₀ i = p at *
  generalize hr₀ : pointLabel P C₀ w = r at *
  have hpf : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence :=
    hp₀ ▸ isEquivalence_right_point i.val.1
  have hrf : (((oneLabels P).label C₀ r).1.right ⋙
      Center.forget ((oneLabels P).label C₀ r).1.carrier).IsEquivalence :=
    hr₀ ▸ isEquivalence_right_point w.val.1
  have hone : (((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1.right ⋙
      Center.forget ((oneLabels P).label C₀ (𝟙 (vectObj P C₀))).1.carrier).IsEquivalence :=
    isEquivalence_right_regular (BrTensCat.vect k)
  -- The free counit of `p` is the mate followed by the counit of `E`.
  obtain ⟨adjP, hδ⟩ := hA.into p
  obtain ⟨adjE, -⟩ := hA.into E
  have hδ' : HasLeftGenerator P adjP.counit :=
    hasLeftGenerator_forgetMap_iff.1 (hasLeftGenerator_forget_counit hpf hδ)
  obtain ⟨ι₀, hι₀⟩ := exists_iso_counit adjP ((adj.comp adjE).ofIsoRight e.symm)
  rw [← mate_counit adj adjE u e, hτ] at hι₀
  let ε₀ : p ≫ mopInvLabel P C₀ p ≅ r ≫ mopInvLabel P C₀ E :=
    whiskerLeftIso p ι₀ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso u _
  have hε₀ : adjP.counit = ε₀.hom ≫ τ ▷ mopInvLabel P C₀ E ≫ adjE.counit := by
    rw [← hι₀]; simp [ε₀]
  -- Relabel the left adjoint of `E` so that this identification has both generators.
  obtain ⟨C, θC, he, hCt, hθC⟩ := exists_label_of_forgetIso
    ((forgetFunctor _ _).mapIso ε₀ ≪≫ (sndIso hrf (mopInvLabel P C₀ E)).symm)
  have hD₀ : IsOneIn P C₀ R (p ≫ mopInvLabel P C₀ p) :=
    hp.comp (hcl.opposite R.obj_vect hp (toTensCat_mopInvAlg _))
  have hC : IsOneIn P C₀ R C := isOneIn_of_toTensCat_eq P hR hw R.obj_vect hCt hD₀
  let ε₁ : p ≫ mopInvLabel P C₀ p ≅ r ≫ C := ε₀ ≪≫ whiskerLeftIso r θC.symm
  have hinv : forgetMap θC.inv =
      ((forgetFunctor _ _).mapIso ε₀ ≪≫ (sndIso hrf (mopInvLabel P C₀ E)).symm).inv ≫
        eqToHom he.symm := by
    have h₁ : forgetMap θC.hom ≫ forgetMap θC.inv = 𝟙 _ := by
      rw [← forgetMap_comp, θC.hom_inv_id, forgetMap_id]
    rw [hθC, Category.assoc, eqToHom_comp_iff, ← Iso.eq_inv_comp, Category.comp_id] at h₁
    exact h₁
  have hε₁ : forgetMap ε₁.hom = eqToHom he.symm ≫ (sndIso hrf C).hom := by
    have h₂ : forgetMap (r ◁ θC.inv) =
        (sndIso hrf (mopInvLabel P C₀ E)).inv ≫ forgetMap θC.inv ≫ (sndIso hrf C).hom := by
      rw [Iso.eq_inv_comp, sndIso_naturality]
    simp only [ε₁, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [forgetMap_comp, h₂, hinv]
    simp [forgetFunctor, ← reassoc_of% forgetMap_comp, forgetMap_id]
  have hgen : HasLeftGenerator P ε₁.hom := hasLeftGenerator_forgetMap_iff.1
    (hε₁ ▸ (generators_eqToHom he.symm).2.comp (hasLeftGenerator_sndIso hrf C))
  -- Transpose along the adjunction of `E`, whose right adjoint is relabelled.
  let adjC : C ⊣ E := adjE.ofIsoLeft θC.symm
  have hrev : τ ▷ C ≫ adjC.counit = ε₁.inv ≫ adjP.counit := by
    rw [Iso.eq_inv_comp, hε₀]
    simp only [adjC, ε₁, Adjunction.ofIsoLeft, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_inv,
      Iso.symm_hom, Category.assoc]
    rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]
  have hrevg : HasLeftGenerator P (ε₁.inv ≫ adjP.counit) := by
    have h := hgen.inv
    rw [IsIso.Iso.inv_hom] at h
    exact h.comp hδ'
  obtain ⟨adjR, hγ⟩ := hA.out r
  obtain ⟨adjD, hη⟩ := hA.out (r ≫ C)
  have ht := isEquivalence_left_mopLabel hrf
  obtain ⟨κ, hκ⟩ := exists_iso_unit adjD (adjR.comp adjC)
  obtain ⟨E', θ, hE', hJ, -⟩ := exists_label_along hone ht κ
  have hι : adjD.unit ≫ (r ≫ C) ◁ (κ ≪≫ whiskerRightIso θ (mopLabel P C₀ r)).hom =
      (adjR.comp (adjC.ofIsoRight θ)).unit := by
    rw [comp_unit_ofIsoRight, ← hκ]
    simp
  have hs := hasRightGenerator_transpose hrf hone ht adjR hγ (adjC.ofIsoRight θ) hη _ hι hJ
    hrevg
  refine ⟨𝟙 _ ≫ E', _, λ_ E' ≪≫ θ.symm, ?_, hs, ?_⟩
  · exact (show IsOneIn P C₀ R (𝟙 (vectObj P C₀)) from R.one_regular R.obj_vect).comp
      (hcl.opposite hw (hr.comp hC) hE')
  · rw [← hrev]
    conv_rhs => rw [← transpose_counit adjC τ]
    simp [Adjunction.ofIsoRight]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      ← Category.assoc (𝟙 _ ◁ θ.hom), id_whiskerLeft]
    simp

variable {x y : B} {p : labelObj P C₀ (vectObj P C₀) ⟶ x} {q t : labelObj P C₀ (vectObj P C₀) ⟶ y}
  {ι : x ⟶ y} {K : y ⟶ x}

/-- An identification of the images of two labelled 1-morphisms, followed by the equivalence of a
frame, is the image of one of the labels. -/
theorem exists_labelIso {i j : (oneLabels P).Bicat C₀} {z : B}
    (b : Bicategory.Equivalence (labelObj P C₀ j) z) {f g : i ⟶ j}
    (e : labelHom P C₀ f ≫ b.hom ≅ labelHom P C₀ g ≫ b.hom) :
    ∃ e' : f ≅ g, labelCell P C₀ e'.hom ▷ b.hom = e.hom := by
  let e₁ := (b.postcompEquivalence (labelObj P C₀ i)).functor.preimageIso e
  refine ⟨(((oneLabels P).transportData C₀).map i j).preimageIso e₁, ?_⟩
  simp only [labelCell, Functor.preimageIso_hom, Functor.map_preimage]
  exact (b.postcompEquivalence (labelObj P C₀ i)).functor.map_preimage e.hom

/-- **Mates of pointed adjunctions are valid.** Let `ι ⊣ K` with `p ≫ ι` identified with the
point `q`, and let `p` be identified with `t ≫ K`. The mate `q ⟶ t` is valid over
`RigidBrTens`. -/
theorem isValid_mate (hC₀ : ∀ x y, (C₀.hom x y).EssSurj) (hA : FreeAdjoints P C₀)
    (hR : R.IsRigidBrTens) (hp : IsPoint P C₀ R p) (hq : IsPoint P C₀ R q) (u : p ≫ ι ≅ q)
    (adj : ι ⊣ K) (e : p ≅ t ≫ K) :
    IsValid P C₀ R
      (u.inv ≫ e.hom ▷ ι ≫ (α_ t K ι).hom ≫ t ◁ adj.counit ≫ (ρ_ t).hom) := by
  obtain ⟨b⟩ := hp
  obtain ⟨b'⟩ := hq
  let T := (oneLabels P).transportData C₀
  obtain ⟨E, ⟨e₀⟩⟩ := (oneLabels P).exists_iso_map C₀ hC₀ (exists_iso_oneLabel P)
    (i := (vectObj P C₀).val) (j := b'.obj.val) (t ≫ b'.equiv.inv)
  let et : labelHom P C₀ E ≫ b'.equiv.hom ≅ t :=
    whiskerRightIso e₀ b'.equiv.hom ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t b'.equiv.counit ≪≫ ρ_ t
  obtain ⟨I, ⟨ψI⟩⟩ := exists_frameLabel hC₀ b' b ι
  obtain ⟨K', ⟨ψK⟩⟩ := exists_frameLabel hC₀ b b' K
  obtain ⟨adjB, -, hv⟩ := FramedAdjoint.exists_adjunction b.equiv b'.equiv ψI ψK adj
  obtain ⟨u', hu⟩ := exists_labelIso b'.equiv (composeIso b.iso ψI ≪≫ u ≪≫ b'.iso.symm)
  obtain ⟨e', he⟩ := exists_labelIso b.equiv (b.iso ≪≫ e ≪≫ (composeIso et ψK).symm)
  obtain ⟨D, gen, θ, hD, hgen, hθ⟩ := exists_label_mate hA hR b.mem b'.mem u'
    (T.liftAdjunction (a := b.obj) (b := b'.obj) (f := I) (g := K') adjB) e'
  refine ⟨b', ⟨{ one := D, mem := hD, gen := gen, hasRightGenerator := hgen,
                 iso := whiskerRightIso ((T.map _ _).mapIso θ) b'.equiv.hom ≪≫ et, eq := ?_ }⟩⟩
  have h : labelCell P C₀ gen ▷ b'.equiv.hom ≫ labelCell P C₀ θ.hom ▷ b'.equiv.hom =
      labelCell P C₀ (gen ≫ θ.hom) ▷ b'.equiv.hom := by
    simp [labelCell]
  have h₁ : labelCell P C₀ u'.inv ▷ b'.equiv.hom ≫ (composeIso b.iso ψI).hom =
      b'.iso.hom ≫ u.inv := by
    rw [← cancel_epi (labelCell P C₀ u'.hom ▷ b'.equiv.hom), ← comp_whiskerRight_assoc, labelCell,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      id_whiskerRight, Category.id_comp,
      ← labelCell, hu]
    simp
  have h₂ := composeIso_naturality_left b.iso (composeIso et ψK) ψI e'.hom e.hom
    (by rw [he]; simp)
  have h₃ := FramedAdjoint.counit_whisker (Q' := labelHom P C₀ E) et ψI ψK hv
  have h₄ : labelCell P C₀ ((α_ E K' I).hom ≫
      E ◁ (T.liftAdjunction (a := b.obj) (b := b'.obj) (f := I) (g := K') adjB).counit ≫
        (ρ_ E).hom) ▷ b'.equiv.hom ≫ et.hom =
      (composeIso (composeIso et ψK) ψI).hom ≫
        ((α_ t K ι).hom ≫ t ◁ adj.counit ≫ (ρ_ t).hom) := by
    have h₅ := congrArg (((T.mapComp (E ≫ K') I).hom ≫
      (T.mapComp E K').hom ▷ labelHom P C₀ I) ▷ b'.equiv.hom ≫ · ≫ (ρ_ t).hom) h₃
    refine Eq.trans ?_ (Eq.trans h₅.symm ?_) <;>
      simp [composeIso, T, labelCell, TransportData.liftAdjunction,
        TransportData.map_whiskerLeft, TransportData.map_rightUnitor_hom,
        TransportData.map_associator_hom]
    simp only [← associator_naturality_left_assoc, whisker_exchange_assoc,
      ← associator_inv_naturality_left_assoc]
    simp
  simp only [Iso.trans_hom, whiskerRightIso_hom, Functor.mapIso_hom]
  rw [reassoc_of% h, hθ]
  simp only [labelCell, CategoryTheory.Functor.map_comp, comp_whiskerRight,
    Category.assoc] at h₁ h₂ h₄ ⊢
  rw [h₄, ← reassoc_of% h₂, reassoc_of% h₁, Iso.inv_hom_id_assoc]

end RigidField

end BraidedDualizability

end
