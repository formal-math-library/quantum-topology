import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model4.Product.SwapPair

/-!
# Exchanged products of braided tensor categories

A product of braided tensor categories with its two factors exchanged is again a product. If two
presentations of a braided tensor category as a product differ by a monoidal isomorphism, the
regular central algebras of the factors have the regular one as their product between the two
presentations; in particular this is so for an exchanged product and a product that differs from the
first by the exchange of the factors.

## Main definitions

* `BraidedDualizability.BrTensModel.brProductFlip`: a braided product with the factors exchanged.
* `BraidedDualizability.BrTensModel.regularProductOfIso`: the product of regular central algebras
  between isomorphic presentations.

## Main results

* `BraidedDualizability.BrTensModel.exists_product_regular_of_isFlip`
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open PrTensor
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

variable {k : Type u} [Field k]

/-- The presentation underneath a braided product. -/
@[reducible]
def toTensProduct {A B Q : BrTensCat k} (T : BrTensCat.Product A B Q) :
    TensCat.Product A.toTensCat B.toTensCat Q.toTensCat where
  functor := T.functor
  monoidal := T.monoidal
  isDeligneKellyProduct := T.isDeligneKellyProduct

section Flip

attribute [local instance] swapPairMonoidal

/-- A Deligne–Kelly product of braided tensor categories with the two factors exchanged. -/
def brProductFlip {X Y Q : BrTensCat k} (T : BrTensCat.Product X Y Q) :
    BrTensCat.Product Y X Q where
  functor := CategoryTheory.Prod.swap Y.carrier X.carrier ⋙ T.functor
  monoidal := swapPairMonoidal T.functor
  isProdBraided _ _ _ _ := T.isProdBraided _ _ _ _
  isDeligneKellyProduct := isDeligneKellyProduct_flip T.isDeligneKellyProduct

variable {X X' XX Y Y' YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
  {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}

end Flip

section Regular

variable {A B Q : BrTensCat k}

/-- The comparison of central functors of a product of regular central algebras, read on the
value `P' (x, x') ⊗ P' (y, y')`: the isomorphism to `P (x, x') ⊗ P' (y, y')` in the centre. -/
def regularTwistIso {P P' : BrTensCat.Product A B Q} (θ : P.functor ≅ P'.functor)
    (p : A.carrier × A.bop.carrier) (p' : B.carrier × B.bop.carrier) :=
  (CentralAlg.regular Q).functor.mapIso
    ((θ.app (p.1, p'.1)).symm.prod
      (Iso.refl (P'.functor.obj ((p.2 : A.carrier), (p'.2 : B.carrier)) : Q.bop.carrier)))

/-- The comparison of central functors underneath a product of regular central algebras. -/
def regularCentralIso {P P' : BrTensCat.Product A B Q} (θ : P.functor ≅ P'.functor)
    (p : A.carrier × A.bop.carrier) (p' : B.carrier × B.bop.carrier) :
    P'.functor.obj ((A.monoidal.tensorObj p.1 p.2 : A.carrier),
        (B.monoidal.tensorObj p'.1 p'.2 : B.carrier)) ≅
      P.functor.obj (p.1, p'.1) ⊗ P'.functor.obj ((p.2 : A.carrier), (p'.2 : B.carrier)) :=
  (Functor.Monoidal.μIso P'.functor (p.1, p'.1) ((p.2 : A.carrier), (p'.2 : B.carrier))).symm ≪≫
    (Center.forget Q.carrier).mapIso (regularTwistIso θ p p')

/-- The regular central algebras of two factors have that of the product as their product between
two monoidally isomorphic presentations of it. -/
def regularProductOfIso (P P' : BrTensCat.Product A B Q) (θ : P.functor ≅ P'.functor)
    [θ.hom.IsMonoidal] :
    CentralAlg.Product (CentralAlg.regular A) (CentralAlg.regular B) P P'
      (CentralAlg.regular Q) where
  toProduct := toTensProduct P'
  centralIso p p' := (regularCentralIso θ p p' :)
  centralIso_naturality {p q p' q'} f f' := by
    have h := PrTensorLemmas.map_regularFunctor_map_comp_δ P'.functor
      (p := (p.1, (p.2 : A.carrier)))
      (q := (q.1, (q.2 : A.carrier))) (p' := (p'.1, (p'.2 : B.carrier)))
      (q' := (q'.1, (q'.2 : B.carrier))) (Prod.mkHom f.1 f.2) (Prod.mkHom f'.1 f'.2)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Center.comp_f _ _).symm.trans
      ((congrArg (fun t => Center.Hom.f t) ?_).trans (Center.comp_f _ _))
    change (CentralAlg.regular Q).functor.map _ ≫ (CentralAlg.regular Q).functor.map _ =
      (CentralAlg.regular Q).functor.map _ ≫ (CentralAlg.regular Q).functor.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact Prod.ext (θ.inv.naturality _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  centralIso_tensor p q p' q' := by
    have h := PrTensorLemmas.μ_comp_map_regularFunctor_μ_comp_δ P'.isProdBraided
      (p.1, (p.2 : A.carrier)) (q.1, (q.2 : A.carrier)) (p'.1, (p'.2 : B.carrier))
      (q'.1, (q'.2 : B.carrier))
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _))
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans ?_
    change (μ (CentralAlg.regular Q).functor _ _ ≫ (CentralAlg.regular Q).functor.map
        (Prod.mkHom (μ P'.functor (p.1, p'.1) (q.1, q'.1))
          (μ P'.functor ((p.2 : A.carrier), (p'.2 : B.carrier))
            ((q.2 : A.carrier), (q'.2 : B.carrier)))) ≫
        (regularTwistIso θ (p ⊗ q) (p' ⊗ q')).hom).f =
      (((regularTwistIso θ p p').hom ⊗ₘ (regularTwistIso θ q q').hom) ≫
        μ (CentralAlg.regular Q).functor _ _ ≫ (CentralAlg.regular Q).functor.map
          (Prod.mkHom (μ P.functor (p.1, p'.1) (q.1, q'.1))
            (μ P'.functor ((p.2 : A.carrier), (p'.2 : B.carrier))
              ((q.2 : A.carrier), (q'.2 : B.carrier))))).f
    congr 1
    dsimp only [regularTwistIso, Functor.mapIso_hom]
    rw [μ_natural_assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 2
    refine Prod.ext ?_ ?_
    · change μ P'.functor _ _ ≫ θ.inv.app _ = (θ.inv.app _ ⊗ₘ θ.inv.app _) ≫ μ P.functor _ _
      exact NatTrans.IsMonoidal.tensor (τ := θ.inv) _ _
    · change μ P'.functor _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ P'.functor _ _
      simp
  centralIso_unit := by
    have h := PrTensorLemmas.ε_comp_map_regularFunctor_ε_comp_δ (C := A.carrier) (D := B.carrier)
      P'.functor
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Center.comp_f _ _).symm.trans ((congrArg (fun t => Center.Hom.f t) ?_))
    change (CentralAlg.regular Q).functor.map _ ≫ (CentralAlg.regular Q).functor.map _ =
      (CentralAlg.regular Q).functor.map _
    rw [← Functor.map_comp]
    congr 1
    refine Prod.ext ?_ ?_
    · exact NatTrans.IsMonoidal.unit (τ := θ.inv)
    · exact Category.comp_id _
  centralIso_halfBraiding p p' c c' := by
    have h := PrTensorLemmas.δ_whiskerRight_comp_regularFunctor_β P'.isProdBraided
      (p.1, (p.2 : A.carrier)) (p'.1, (p'.2 : B.carrier)) c c'
    have hc := (regularTwistIso θ p p').hom.comm (P'.functor.obj (c, c'))
    change (δ P'.functor _ _ ≫ (regularTwistIso θ p p').hom.f) ▷ _ ≫ _ = μ P'.functor _ _ ≫
      P'.functor.map _ ≫ δ P'.functor _ _ ≫ _ ◁ (δ P'.functor _ _ ≫ (regularTwistIso θ p p').hom.f)
    refine (congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ _ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)).symm
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

/-- The regular central algebras join an exchanged product to a product that differs from the
first by the exchange of the factors. -/
theorem exists_product_regular_of_isFlip {T : BrTensCat.Product A B Q}
    {T' : BrTensCat.Product B A Q} (h : BrTensPresentation.IsFlip T.functor T'.functor) :
    Nonempty (CentralAlg.Product (CentralAlg.regular B) (CentralAlg.regular A) (brProductFlip T)
      T' (CentralAlg.regular Q)) := by
  obtain ⟨φ, hn, hμ, hε⟩ := h
  let θ : (brProductFlip T).functor ≅ T'.functor :=
    NatIso.ofComponents (fun x ↦ φ (x.2, x.1)) fun {x y} f ↦ hn (Prod.mkHom f.2 f.1)
  have : θ.hom.IsMonoidal :=
    { unit := hε
      tensor := fun x y ↦ hμ (x.2, x.1) (y.2, y.1) }
  exact ⟨regularProductOfIso (brProductFlip T) T' θ⟩

end Regular

end BraidedDualizability.BrTensModel

end
