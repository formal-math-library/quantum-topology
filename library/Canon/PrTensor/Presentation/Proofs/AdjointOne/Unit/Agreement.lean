/-
The agreement on the unit of the two actions in the unit bimodule.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.UnitAgreement
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.Source
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairBimodule

/-!
# The agreement on the unit of the unit bimodule

Let `C` be paired with `G` and let a composite of the two act on `C` extending multiplication
from both sides. On the unit of `C` an object of `G` acts as its image in `C`, naturally,
compatibly with tensor products, and by the middle isomorphism on the images of `B`.

* `BraidedDualizability.AdjointOne.generatorAgree`: the agreement.
* `BraidedDualizability.AdjointOne.generatorAgree_tensor`: it respects tensor products.
* `BraidedDualizability.AdjointOne.generatorAgree_middle`: its value on the images of `B`.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon Canon.CentralAlgebra.MopPairing

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {G : CentralAlgebra B A} (h : CentralAlgebra.MopPairing C G)
  {P : CentralAlgebra A A} {γ₀ : CentralAlgebraComposition C G P}
  (E : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [E.Monoidal]
  (α : γ₀.proj ⋙ E ≅ h.pairAction)

/-- Pairs act on `C` through the composite. -/
abbrev unitPairsAction : MonoidalRightAction (C.carrier × G.carrier) C.carrier :=
  letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor E)
  restrictRightAction γ₀.proj C.carrier

/-- Acting through the composite is multiplying from both sides. -/
def actTranslate (m : C.carrier) (w : C.carrier × G.carrier) :
    letI := unitPairsAction E (γ₀ := γ₀)
    m ⊙ᵣ w ≅ (h.image w.2 ⊗ m) ⊗ w.1 :=
  ((h.unitTranslate E α).app w).app m

/-- On the unit, an object of `G` acts as its image. -/
def generatorAgree (g : G.carrier) :
    letI := unitPairsAction E (γ₀ := γ₀)
    𝟙_ C.carrier ⊙ᵣ ((h.image g, 𝟙_ G.carrier) : C.carrier × G.carrier) ≅
      𝟙_ C.carrier ⊙ᵣ ((𝟙_ C.carrier, g) : C.carrier × G.carrier) :=
  actTranslate h E α (𝟙_ C.carrier) (h.image g, 𝟙_ G.carrier) ≪≫ (h.unitAgree g).symm ≪≫
    (actTranslate h E α (𝟙_ C.carrier) (𝟙_ C.carrier, g)).symm

/-- The translation is natural in the pair acting. -/
theorem actTranslate_natural (m : C.carrier) {w w' : C.carrier × G.carrier} (f : w ⟶ w') :
    letI := unitPairsAction E (γ₀ := γ₀)
    m ⊴ᵣ f ≫ (actTranslate h E α m w').hom =
      (actTranslate h E α m w).hom ≫ ((h.functor.map f.2).unmop ▷ m ⊗ₘ f.1) :=
  NatTrans.congr_app ((h.unitTranslate E α).hom.naturality f) m

/-- The translation is natural in the object acted on. -/
theorem actTranslate_natural_fst {m m' : C.carrier} (f : m ⟶ m') (w : C.carrier × G.carrier) :
    letI := unitPairsAction E (γ₀ := γ₀)
    f ⊵ᵣ w ≫ (actTranslate h E α m' w).hom =
      (actTranslate h E α m w).hom ≫ (h.image w.2 ◁ f) ▷ w.1 :=
  (((h.unitTranslate E α).hom.app w).naturality f)

variable [NatTrans.IsMonoidal α.hom]

/-- The translation carries the associativity of the actions to that of multiplication. -/
theorem actTranslate_assoc (m : C.carrier) (a b : C.carrier × G.carrier) :
    letI := unitPairsAction E (γ₀ := γ₀)
    (actTranslate h E α m (a ⊗ b)).hom ≫ (h.pairAssoc m a b).hom =
      (αᵣ m a b).hom ≫ (actTranslate h E α m a).hom ⊵ᵣ b ≫
        (actTranslate h E α _ b).hom := by
  let σ := h.unitTranslate E α
  have : NatTrans.IsMonoidal σ.hom := by
    dsimp only [σ, unitTranslate]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  rw [← h.pairRightAction_assoc m a b]
  exact (monoidalIso_δ_app σ a b m).trans rfl

/-- Associativity, translated. -/
theorem actTranslate_act (m : C.carrier) (a b : C.carrier × G.carrier) :
    letI := unitPairsAction E (γ₀ := γ₀)
    (αᵣ m a b).inv ≫ (actTranslate h E α m (a ⊗ b)).hom =
      ((actTranslate h E α m a).hom ⊵ᵣ b ≫ (actTranslate h E α _ b).hom) ≫
        (h.pairAssoc m a b).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, actTranslate_assoc, Iso.inv_hom_id_assoc]

omit [NatTrans.IsMonoidal α.hom] in
/-- The agreement is natural. -/
theorem generatorAgree_natural {g g' : G.carrier} (f : g ⟶ g') :
    letI := unitPairsAction E (γ₀ := γ₀)
    𝟙_ C.carrier ⊴ᵣ (((h.functor.map f).unmop ×ₘ 𝟙 (𝟙_ G.carrier)) :
        (((h.image g), 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶ (h.image g', 𝟙_ G.carrier)) ≫
        (generatorAgree h E α g').hom =
      (generatorAgree h E α g).hom ≫ 𝟙_ C.carrier ⊴ᵣ ((𝟙 (𝟙_ C.carrier) ×ₘ f) :
        ((𝟙_ C.carrier, g) : C.carrier × G.carrier) ⟶ (𝟙_ C.carrier, g')) := by
  let _ := unitPairsAction E (γ₀ := γ₀)
  have n₀ : ((h.functor.map f).unmop ▷ 𝟙_ C.carrier ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
        (h.unitAgree g').hom =
      (h.unitAgree g).hom ≫ ((h.functor.map (𝟙 (𝟙_ G.carrier))).unmop ▷ 𝟙_ C.carrier ⊗ₘ
        (h.functor.map f).unmop) := by
    have nat : ((h.functor.map (𝟙 (𝟙_ G.carrier))).unmop ▷ 𝟙_ C.carrier ⊗ₘ
        (h.functor.map f).unmop) ≫ (h.fstTranslate (𝟙_ C.carrier) (h.image g')).hom =
          (h.fstTranslate (𝟙_ C.carrier) (h.image g)).hom ≫
            𝟙_ C.carrier ◁ (h.functor.map f).unmop := by
      rw [fstTranslate_hom, fstTranslate_hom, ← whisker_exchange]
      simp [tensorHom_def]
    rw [← cancel_mono (h.fstTranslate (𝟙_ C.carrier) (h.image g')).hom, Category.assoc,
      Category.assoc, nat]
    simp [CentralAlgebra.MopPairing.unitAgree, tensorHom_def]
  simp only [generatorAgree, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_mono (actTranslate h E α (𝟙_ C.carrier) (𝟙_ C.carrier, g')).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [reassoc_of% (actTranslate_natural h E α (𝟙_ C.carrier)
      (((h.functor.map f).unmop ×ₘ 𝟙 (𝟙_ G.carrier)) :
        ((h.image g, 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶ (h.image g', 𝟙_ G.carrier))),
    actTranslate_natural h E α (𝟙_ C.carrier) ((𝟙 (𝟙_ C.carrier) ×ₘ f) :
      ((𝟙_ C.carrier, g) : C.carrier × G.carrier) ⟶ (𝟙_ C.carrier, g')), Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Iso.eq_comp_inv] at *
  exact n₀.symm

/-- The agreement respects tensor products. -/
theorem generatorAgree_tensor (g g' : G.carrier) :
    letI := unitPairsAction E (γ₀ := γ₀)
    (generatorAgree h E α (g ⊗ g')).hom ≫ 𝟙_ C.carrier ⊴ᵣ
        (((λ_ (𝟙_ C.carrier)).inv ×ₘ 𝟙 (g ⊗ g')) :
          ((𝟙_ C.carrier, g ⊗ g') : C.carrier × G.carrier) ⟶
            (𝟙_ C.carrier, g) ⊗ (𝟙_ C.carrier, g')) ≫ (αᵣ (𝟙_ C.carrier) _ _).hom =
      𝟙_ C.carrier ⊴ᵣ (((δ h.functor g g').unmop ×ₘ (λ_ (𝟙_ G.carrier)).inv) :
          ((h.image (g ⊗ g'), 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶
            (h.image g', 𝟙_ G.carrier) ⊗ (h.image g, 𝟙_ G.carrier)) ≫
          (αᵣ (𝟙_ C.carrier) _ _).hom ≫
        (generatorAgree h E α g').hom ⊵ᵣ
            ((h.image g, 𝟙_ G.carrier) : C.carrier × G.carrier) ≫
          (actExchange (𝟙_ C.carrier) (pairSwap (h.image g) g')).hom ≫
            (generatorAgree h E α g).hom ⊵ᵣ ((𝟙_ C.carrier, g') : C.carrier × G.carrier) := by
  let _ := unitPairsAction E (γ₀ := γ₀)
  let c₁ := 𝟙_ C.carrier
  let P' (x : G.carrier) : C.carrier × G.carrier := (h.image x, 𝟙_ G.carrier)
  let L (x : G.carrier) : C.carrier × G.carrier := (𝟙_ C.carrier, x)
  let T := actTranslate h E α
  -- a comparison on the left factor, translated
  have w₁ : ∀ {a a' : C.carrier × G.carrier} (r : c₁ ⊙ᵣ a ⟶ c₁ ⊙ᵣ a')
      (r₀ : (h.image a.2 ⊗ c₁) ⊗ a.1 ⟶ (h.image a'.2 ⊗ c₁) ⊗ a'.1) (b : C.carrier × G.carrier),
      r ≫ (T c₁ a').hom = (T c₁ a).hom ≫ r₀ →
      r ⊵ᵣ b ≫ (T c₁ a').hom ⊵ᵣ b ≫ (T _ b).hom =
        ((T c₁ a).hom ⊵ᵣ b ≫ (T _ b).hom) ≫ (h.image b.2 ◁ r₀) ▷ b.1 := by
    intro a a' r r₀ b hr
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hr,
      MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (actTranslate_natural_fst h E α r₀ b)
  have hA : ∀ x, (generatorAgree h E α x).inv ≫ (T c₁ (P' x)).hom =
      (T c₁ (L x)).hom ≫ (h.unitAgree x).hom := fun x ↦ by
    simp [generatorAgree, T]
    rfl
  -- the statement for the inverse comparison
  have key : 𝟙_ C.carrier ⊴ᵣ (((λ_ (𝟙_ C.carrier)).inv ×ₘ 𝟙 (g ⊗ g')) :
          L (g ⊗ g') ⟶ L g ⊗ L g') ≫ (αᵣ c₁ _ _).hom ≫
        (generatorAgree h E α g).inv ⊵ᵣ L g' ≫ (αᵣ c₁ _ _).inv ≫
          c₁ ⊴ᵣ (pairSwap (h.image g) g').inv ≫ (αᵣ c₁ _ _).hom ≫
            (generatorAgree h E α g').inv ⊵ᵣ P' g ≫ (αᵣ c₁ _ _).inv ≫
              c₁ ⊴ᵣ (((h.imageMul g g').hom ×ₘ (λ_ (𝟙_ G.carrier)).hom) :
                P' g' ⊗ P' g ⟶ P' (g ⊗ g')) =
      (generatorAgree h E α (g ⊗ g')).inv := by
    rw [← cancel_mono (T c₁ (P' (g ⊗ g'))).hom, hA]
    simp only [Category.assoc]
    erw [actTranslate_natural, reassoc_of% (actTranslate_act h E α c₁ (P' g') (P' g)),
      reassoc_of% (w₁ _ _ (P' g) (hA g')),
      ← reassoc_of% (actTranslate_assoc h E α c₁ (L g') (P' g)),
      reassoc_of% (actTranslate_natural h E α c₁ (pairSwap (h.image g) g').inv),
      reassoc_of% (actTranslate_act h E α c₁ (P' g) (L g')),
      reassoc_of% (w₁ _ _ (L g') (hA g)), ← reassoc_of% (actTranslate_assoc h E α c₁ (L g) (L g')),
      reassoc_of% (actTranslate_natural h E α c₁ (((λ_ (𝟙_ C.carrier)).inv ×ₘ 𝟙 (g ⊗ g')) :
        L (g ⊗ g') ⟶ L g ⊗ L g'))]
    refine congrArg (_ ≫ ·) ?_
    rw [h.unitAgree_tensor g g']
    dsimp only [c₁, L, P', pairSwap]
    have e₀ : (h.functor.map (𝟙 (g ⊗ g'))).unmop ▷ 𝟙_ C.carrier = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, unmop_id]
      exact id_whiskerRight _ _
    rw [e₀, id_tensorHom]
    simp only [Iso.prod_inv, Iso.trans_inv, Iso.symm_inv, Functor.map_comp, unmop_comp]
  let B : P' (g ⊗ g') ⟶ P' g' ⊗ P' g := (δ h.functor g g').unmop ×ₘ (λ_ (𝟙_ G.carrier)).inv
  have hB : c₁ ⊴ᵣ (((h.imageMul g g').hom ×ₘ (λ_ (𝟙_ G.carrier)).hom) :
        P' g' ⊗ P' g ⟶ P' (g ⊗ g')) ≫ c₁ ⊴ᵣ B = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp]
    refine (congrArg (fun t : _ ⟶ _ ↦ c₁ ⊴ᵣ t) ?_).trans (MonoidalRightAction.actionHomRight_id _ _)
    exact Prod.hom_ext (congrArg Quiver.Hom.unmop (Functor.Monoidal.μ_δ h.functor g g'))
      (Iso.hom_inv_id _)
  rw [← cancel_epi (generatorAgree h E α (g ⊗ g')).inv, Iso.inv_hom_id_assoc, ← key]
  simp only [Category.assoc, actExchange]
  erw [reassoc_of% hB]
  dsimp only [c₁, L, P']
  simp

/-- On the unit, the agreement at the unit is trivial. -/
theorem generatorAgree_unit :
    letI := unitPairsAction E (γ₀ := γ₀)
    (generatorAgree h E α (𝟙_ G.carrier)).hom ≫ (ρᵣ (𝟙_ C.carrier)).hom =
      𝟙_ C.carrier ⊴ᵣ (((η h.functor).unmop ×ₘ 𝟙 (𝟙_ G.carrier)) :
        ((h.image (𝟙_ G.carrier), 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶
          𝟙_ (C.carrier × G.carrier)) ≫ (ρᵣ (𝟙_ C.carrier)).hom := by
  let _ := unitPairsAction E (γ₀ := γ₀)
  let e : h.image (𝟙_ G.carrier) ⟶ 𝟙_ C.carrier := (η h.functor).unmop
  let η₀ : (h.image (𝟙_ G.carrier) ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier ⟶ 𝟙_ C.carrier :=
    (e ▷ 𝟙_ C.carrier ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ _).hom ≫ (λ_ (𝟙_ C.carrier)).hom
  have hρ : (ρᵣ (𝟙_ C.carrier)).hom =
      (actTranslate h E α (𝟙_ C.carrier) (𝟙_ (C.carrier × G.carrier))).hom ≫ η₀ := by
    have hu := h.unitTranslate_unit E α
    have hη : (η (h.pairAction ⋙ ObjectProperty.ι _)).app (𝟙_ C.carrier) = η₀ := by
      refine Eq.trans ?_ (Category.comp_id _)
      rfl
    rw [← hη]
    refine (Iso.inv_comp_eq _).1 ?_
    refine (cancel_epi ((Functor.Monoidal.εIso (h.pairAction ⋙ ObjectProperty.ι _)).app
      (𝟙_ C.carrier)).hom).1 ?_
    exact hu.trans (NatTrans.congr_app
      (Functor.Monoidal.ε_η (h.pairAction ⋙ ObjectProperty.ι _)) (𝟙_ C.carrier)).symm
  have hC : η₀ = (h.unitAgree (𝟙_ G.carrier)).hom ≫
      ((h.functor.map (𝟙 (𝟙_ G.carrier))).unmop ▷ 𝟙_ C.carrier ⊗ₘ e) ≫ η₀ := by
    rw [show (h.functor.map (𝟙 (𝟙_ G.carrier))).unmop ▷ 𝟙_ C.carrier = 𝟙 _ by
      rw [CategoryTheory.Functor.map_id, unmop_id]; exact id_whiskerRight _ _]
    have hf : (h.fstTranslate (𝟙_ C.carrier) (h.image (𝟙_ G.carrier))).inv ≫
        e ▷ 𝟙_ C.carrier ▷ h.image (𝟙_ G.carrier) =
          (λ_ (𝟙_ C.carrier)).inv ▷ h.image (𝟙_ G.carrier) := by
      rw [Iso.inv_comp_eq, fstTranslate_hom]
      simp only [e, comp_whiskerRight, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    simp only [η₀, id_tensorHom, tensorHom_id, CentralAlgebra.MopPairing.unitAgree,
      Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [whisker_exchange_assoc]
    erw [reassoc_of% hf]
    monoidal
  rw [hρ]
  simp only [generatorAgree, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [Iso.inv_hom_id_assoc, reassoc_of% (actTranslate_natural h E α (𝟙_ C.carrier)
    (((η h.functor).unmop ×ₘ 𝟙 (𝟙_ G.carrier)) :
      ((h.image (𝟙_ G.carrier), 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶
        𝟙_ (C.carrier × G.carrier)))]
  exact congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 hC)

omit [NatTrans.IsMonoidal α.hom] in
/-- On the images of `B` the agreement is the middle isomorphism of the composite. -/
theorem generatorAgree_middle
    (hmid : ∀ b, E.map (γ₀.middle.hom.app b) ≫
        α.hom.app (𝟙_ C.carrier, (G.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ G.carrier) ≫ h.middle.hom.app b)
    (b : B.carrier) :
    letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor E)
    (generatorAgree h E α (G.leftFunctor.obj b)).hom =
      MonoidalRightAction.actionHomRight (C := P.carrier) (𝟙_ C.carrier)
        (γ₀.proj.map ((inclLeft C.carrier G.carrier).map (h.leftIso.hom.app b).unmop) ≫
          γ₀.middle.hom.app b) := by
  let _ := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor E)
  let c₁ := 𝟙_ C.carrier
  let g : (h.image (G.leftFunctor.obj b), 𝟙_ G.carrier) ⟶
      ((C.central.right.obj b).1, 𝟙_ G.carrier) :=
    (inclLeft C.carrier G.carrier).map (h.leftIso.hom.app b).unmop
  have hσ : ∀ v, (actTranslate h E α c₁ v).hom = (α.hom.app v).hom.app c₁ := fun v ↦ by
    simp [actTranslate, unitTranslate]
    rfl
  have e : ((rightEndofunctor E).map (γ₀.middle.hom.app b)).app c₁ ≫
      (actTranslate h E α c₁ (𝟙_ C.carrier, G.leftFunctor.obj b)).hom =
      (actTranslate h E α c₁ ((C.central.right.obj b).1, 𝟙_ G.carrier)).hom ≫
        (h.middle.hom.app b).hom.app c₁ := by
    erw [hσ, hσ]
    exact NatTrans.congr_app (congrArg InducedCategory.Hom.hom (hmid b)) c₁
  have m : (h.pairAction.map g).hom.app c₁ ≫ (h.middle.hom.app b).hom.app c₁ =
      (h.unitAgree (G.leftFunctor.obj b)).inv := by
    refine (cancel_mono (h.unitAgree (G.leftFunctor.obj b)).hom).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h.middle_unitAgree b))).trans
      (Eq.trans ?_ (Iso.inv_hom_id _).symm)
    refine ((NatTrans.congr_app (congrArg InducedCategory.Hom.hom
      (h.pairAction.map_comp g _)) c₁).symm.trans ?_)
    refine (congrArg (fun t : _ ⟶ _ ↦ (h.pairAction.map t).hom.app c₁) (?_ : _ = 𝟙 _)).trans ?_
    · refine Prod.hom_ext ?_ (Category.comp_id _)
      exact congrArg Quiver.Hom.unmop (h.leftIso.hom_inv_id_app b)
    · exact NatTrans.congr_app (congrArg InducedCategory.Hom.hom (h.pairAction.map_id _)) c₁
  refine Eq.trans ?_ (NatTrans.congr_app ((rightEndofunctor E).map_comp _ _) c₁).symm
  simp only [generatorAgree, Iso.trans_hom, Iso.symm_hom]
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (actTranslate_natural h E α c₁ g)).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) m

end BraidedDualizability.AdjointOne

end
