import Canon.BraidedDualizability.BrTensDuality.Proofs.Evaluation
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Regular
import Canon.Lemmas.BraidedDualizability.BopDual.Generators
import Canon.Lemmas.BraidedDualizability.ReverseBraided
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ProductIso
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Crossing

/-!
# The regular central functor along a braided functor

A braided functor `F : X ⥤ A` carries the regular central functor of `X` on `X × X.bop` to that
of `A`. Extended to products, this gives a monoidal comparison that crosses along `F`.

## Main results

* `BraidedDualizability.BrTensModel.Duals.crossesAlong_of_dense`: crossing is seen on generators.
* `BraidedDualizability.BrTensModel.Duals.exists_regular_comparison`: the comparison.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

universe u v₁ u₁

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal regularPairsMonoidal
  BrDual.regularPairMonoidal

variable {k : Type u} [Field k]

section Dense

variable {W : Type (u + 1)} [Category.{u} W] [Preadditive W] [Linear k W]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {F : D ⥤ E} [F.Monoidal] {K : W ⥤ Center E} {L : W ⥤ Center D}

omit [Preadditive D] [Preadditive E] [Linear k D] [Linear k E] in
/-- The image of a crossing is natural in the object that crosses. -/
theorem map_crossing_naturality (F : D ⥤ E) [F.Monoidal] {w w' y : D} {g : w ⟶ w'}
    {d : w ⊗ y ⟶ y ⊗ w} {d' : w' ⊗ y ⟶ y ⊗ w'} (h : g ▷ y ≫ d' = d ≫ y ◁ g) :
    F.map g ▷ F.obj y ≫ μ F w' y ≫ F.map d' ≫ δ F y w' =
      (μ F w y ≫ F.map d ≫ δ F y w) ≫ F.obj y ◁ F.map g := by
  rw [Category.assoc, Category.assoc, δ_natural_right, μ_natural_left_assoc, ← F.map_comp_assoc,
    h, F.map_comp_assoc]

/-- A comparison between cocontinuous central functors crosses along `F` as soon as it does on
generators. -/
theorem crossesAlong_of_dense (hE : IsPrTensor k E) (hF : IsCocontinuousLinear k F)
    (hK : IsCocontinuousLinear k (K ⋙ Center.forget E))
    (hL : IsCocontinuousLinear k (L ⋙ Center.forget D))
    (σ : K ⋙ Center.forget E ≅ (L ⋙ Center.forget D) ⋙ F)
    {X : Type u₁} [Category.{v₁} X] {U : X ⥤ W} (hU : TensDual.IsCocontDense k U)
    (h : ∀ x, CrossesAlong F (K.obj (U.obj x)) (L.obj (U.obj x)) (σ.hom.app (U.obj x))) (w : W) :
    CrossesAlong F (K.obj w) (L.obj w) (σ.hom.app w) := by
  intro y
  have := hE.locallyPresentable
  have hEt := hE.isCocontinuousBilinear_curriedTensor
  let P := (K ⋙ Center.forget E) ⋙ tensorRight (F.obj y)
  let Q := ((L ⋙ Center.forget D) ⋙ F) ⋙ tensorLeft (F.obj y)
  have hP : IsCocontinuousLinear k P := hK.comp k ((hEt.2 (F.obj y)).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm)))
  have hQ : IsCocontinuousLinear k Q := (hL.comp k hF).comp k (hEt.1 (F.obj y))
  let a : P ⟶ Q :=
    { app := fun w => ((K.obj w).2.β (F.obj y)).hom ≫ F.obj y ◁ σ.hom.app w
      naturality := fun w w' f => by
        have h₁ := (K.map f).comm (F.obj y)
        have h₂ : (K.map f).f ≫ σ.hom.app w' = σ.hom.app w ≫ F.map (L.map f).f :=
          σ.hom.naturality f
        change (K.map f).f ▷ F.obj y ≫ ((K.obj w').2.β (F.obj y)).hom ≫
            F.obj y ◁ σ.hom.app w' =
          (((K.obj w).2.β (F.obj y)).hom ≫ F.obj y ◁ σ.hom.app w) ≫
            F.obj y ◁ F.map (L.map f).f
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
        simp only [Category.assoc]
        exact congrArg (_ ≫ ·) ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
          ((congrArg (_ ◁ ·) h₂).trans (MonoidalCategory.whiskerLeft_comp _ _ _))) }
  let b : P ⟶ Q :=
    { app := fun w => σ.hom.app w ▷ F.obj y ≫ μ F (L.obj w).1 y ≫
        F.map ((L.obj w).2.β y).hom ≫ δ F y (L.obj w).1
      naturality := fun w w' f => by
        have h₁ := (L.map f).comm y
        have h₂ : (K.map f).f ≫ σ.hom.app w' = σ.hom.app w ≫ F.map (L.map f).f :=
          σ.hom.naturality f
        change (K.map f).f ▷ F.obj y ≫ σ.hom.app w' ▷ F.obj y ≫ μ F (L.obj w').1 y ≫
            F.map ((L.obj w').2.β y).hom ≫ δ F y (L.obj w').1 =
          (σ.hom.app w ▷ F.obj y ≫ μ F (L.obj w).1 y ≫ F.map ((L.obj w).2.β y).hom ≫
            δ F y (L.obj w).1) ≫ F.obj y ◁ F.map (L.map f).f
        refine (comp_whiskerRight_assoc _ _ _ _).symm.trans
          ((congrArg (fun t => t ▷ F.obj y ≫ _) h₂).trans ?_)
        refine (comp_whiskerRight_assoc _ _ _ _).trans ?_
        simp only [Category.assoc]
        refine congrArg (_ ≫ ·) ?_
        exact map_crossing_naturality F h₁ }
  exact congrArg (fun t : P ⟶ Q => t.app w)
    (hU.natTrans_ext hP hQ (γ := a) (γ' := b) fun x => h x y)

end Dense

variable {X A : BrTensCat k} (F : X.carrier ⥤ A.carrier) [F.Braided]

/-- A braided functor as one between the braiding reverses. -/
abbrev bopFunctor : X.bop.carrier ⥤ A.bop.carrier := F

/-- A braided functor is braided between the braiding reverses. -/
@[instance_reducible]
noncomputable def bopFunctorBraided : (bopFunctor F).Braided :=
  braidedOfReverse F

attribute [local instance] bopFunctorBraided

/-- A braided functor carries tensor products of pairs to tensor products. -/
noncomputable def tensorPairIso :
    (bopFunctor F).prod (bopFunctor F) ⋙ tensor A.bop.carrier ≅
      tensor X.bop.carrier ⋙ bopFunctor F :=
  NatIso.ofComponents (fun p => Functor.Monoidal.μIso (bopFunctor F) p.1 p.2)
    fun f => μ_natural (bopFunctor F) f.1 f.2

/-- The components of the comparison of tensor products of pairs. -/
theorem tensorPairIso_hom_app (p : X.bop.carrier × X.bop.carrier) :
    (tensorPairIso F).hom.app p = μ (bopFunctor F) p.1 p.2 := rfl

/-- The comparison of tensor products of pairs is monoidal. -/
instance : NatTrans.IsMonoidal (tensorPairIso F).hom where
  unit := by
    simp [tensorPairIso_hom_app, Functor.LaxMonoidal.comp_ε]
    simp [tensorHom_def, ← unitors_equal, ← unitors_inv_equal]
  tensor p q := by
    have h := TensorCat.μ_map_tensorμ_δ (bopFunctor F) p.1 p.2 q.1 q.2
    simp [tensorPairIso_hom_app, Functor.LaxMonoidal.comp_μ]
    rw [← cancel_mono (δ (bopFunctor F) _ _)]
    simp only [Category.assoc, h]
    simp

/-- Identities around a tensorator vanish. -/
theorem id_μ_map_id (x y : X.carrier) {z : A.carrier} (g : F.obj (x ⊗ y) ⟶ z) :
    𝟙 _ ≫ μ F x y ≫ F.map (𝟙 _) ≫ g = ((𝟙 (F.obj x) ⊗ₘ 𝟙 (F.obj y)) ≫ μ F x y) ≫ g := by
  simp

section Comparison

variable {W W' : Type (u + 1)} [Category.{u} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
  [Category.{u} W'] [Preadditive W'] [Linear k W'] [MonoidalCategory W']

/-- The regular central functors, extended to two categories that a functor compares, correspond
along the braided functor. -/
theorem exists_regular_comparison (hW : IsPrTensor k W) (hF : IsCocontinuousLinear k F)
    {U : X.carrier × X.bop.carrier ⥤ W} [U.Monoidal] (hU : TensDual.IsCocontDense k U)
    {U' : A.carrier × A.bop.carrier ⥤ W'} [U'.Monoidal]
    (G : W ⥤ W') [G.Monoidal] (hG : IsCocontinuousLinear k G)
    (ψ : U ⋙ G ≅ F.prod (bopFunctor F) ⋙ U') [NatTrans.IsMonoidal ψ.hom]
    (K : W ⥤ Center X.carrier) [K.Monoidal]
    (hK : IsCocontinuousLinear k (K ⋙ Center.forget X.carrier))
    (e : U ⋙ K ≅ BrDual.regularPair X) [NatTrans.IsMonoidal e.hom]
    (K' : W' ⥤ Center A.carrier) [K'.Monoidal]
    (hK' : IsCocontinuousLinear k (K' ⋙ Center.forget A.carrier))
    (e' : U' ⋙ K' ≅ BrDual.regularPair A) [NatTrans.IsMonoidal e'.hom] :
    ∃ σ : (G ⋙ K') ⋙ Center.forget A.carrier ≅
        (K ⋙ Center.forget X.carrier) ⋙ F,
      NatTrans.IsMonoidal σ.hom ∧
        ∀ w, CrossesAlong F (K'.obj (G.obj w)) (K.obj w) (σ.hom.app w) := by
  let e₁ : U ⋙ (G ⋙ K') ⋙ Center.forget A.carrier ≅
      F.prod (bopFunctor F) ⋙ BrDual.regularPair A ⋙ Center.forget A.carrier :=
    Functor.isoWhiskerLeft U (Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ψ _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight e' (Center.forget A.carrier))
  let e₂ : F.prod (bopFunctor F) ⋙ BrDual.regularPair A ⋙ Center.forget A.carrier ≅
      (BrDual.regularPair X ⋙ Center.forget X.carrier) ⋙ F :=
    Functor.isoWhiskerLeft ((bopFunctor F).prod (bopFunctor F)) (Chain.regularForgetIso A) ≪≫
      tensorPairIso F ≪≫
        Functor.isoWhiskerRight (Chain.regularForgetIso X).symm (bopFunctor F)
  let e₃ : (BrDual.regularPair X ⋙ Center.forget X.carrier) ⋙ F ≅
      U ⋙ (K ⋙ Center.forget X.carrier) ⋙ F :=
    Functor.isoWhiskerRight (Functor.isoWhiskerRight e.symm (Center.forget X.carrier) ≪≫
      Functor.associator _ _ _) F ≪≫
      Functor.associator _ _ _
  have : NatTrans.IsMonoidal e₁.hom := by dsimp [e₁]; infer_instance
  have h₂ : NatTrans.IsMonoidal
      (Functor.whiskerLeft ((bopFunctor F).prod (bopFunctor F)) (Chain.regularForgetIso A).hom ≫
        (tensorPairIso F).hom ≫
          Functor.whiskerRight (Chain.regularForgetIso X).inv (bopFunctor F)) := inferInstance
  have : NatTrans.IsMonoidal e₂.hom := h₂
  have : NatTrans.IsMonoidal e₃.hom := by dsimp [e₃]; infer_instance
  have : NatTrans.IsMonoidal (e₁ ≪≫ e₂ ≪≫ e₃).hom := by dsimp; infer_instance
  obtain ⟨σ, hm, hσ⟩ := BrDual.exists_monoidal_natIso hW A.isPrTensor hU
    ((hG.comp k hK').of_iso (Functor.associator _ _ _).symm) (hK.comp k hF) (e₁ ≪≫ e₂ ≪≫ e₃)
  refine ⟨σ, hm, crossesAlong_of_dense A.isPrTensor hF ((hG.comp k hK').of_iso
    (Functor.associator _ _ _).symm) hK σ hU fun p => ?_⟩
  have hs : σ.hom.app (U.obj p) = (K'.map (ψ.hom.app p) ≫ e'.hom.app _).f ≫
      ((𝟙 (F.obj p.1) ⊗ₘ 𝟙 (F.obj p.2)) ≫ μ F p.1 p.2) ≫ F.map (e.inv.app p).f := by
    rw [hσ]
    simp [e₁, e₂, e₃]
    change (K'.map (ψ.hom.app p)).f ≫ (e'.hom.app _).f ≫ 𝟙 _ ≫ μ F p.1 p.2 ≫ F.map (𝟙 _) ≫
        F.map (e.inv.app p).f = _
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (id_μ_map_id F _ _ _))
  rw [hs]
  have h₁ := crossesAlong_ofBraided F p.1
  have h₂ := crossesAlong_ofBraided (bopFunctor F) p.2
  exact CrossesAlong.comp F (CrossesAlong.tensor F h₁ h₂) _ _

end Comparison

end BraidedDualizability.BrTensModel.Duals
