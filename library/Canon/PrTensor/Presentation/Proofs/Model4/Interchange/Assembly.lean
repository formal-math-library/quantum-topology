import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Composite
import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Existence
import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Transfer

/-!
# Interchange of relative products

In a plane take four boxes meeting at a corner, over `i ≤ j ≤ l` and `p ≤ q ≤ r`. If composition
along `P` into the outer box is a relative product, as are the short compositions in both
directions, then so is composition along `Q` into the outer box.

## Main results

* `BraidedDualizability.BrTensModel.Plane.isBalancedDeligneKellyProduct_col`: the interchange law.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

/-- If two morphisms are carried to mutually inverse ones, their composite is the identity. -/
theorem comp_eq_id {C : Type*} [Category C] {a a' b b' : C} {i : a ⟶ b} {i' : a' ⟶ b'}
    {f : b ⟶ b'} {f' : b' ⟶ b} {x : a ⟶ a'} {x' : a' ⟶ a} (w : i ≫ f = x ≫ i')
    (w' : i' ≫ f' = x' ≫ i) (hx : x ≫ x' = 𝟙 a) : i ≫ f ≫ f' = i ≫ 𝟙 b := by
  rw [reassoc_of% w, w', reassoc_of% hx, Category.comp_id]

variable (A : Plane k P Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

/-- The interchange law: composition along `Q` into the outer box of four boxes is a relative
product when composition along `P` into it and the short compositions are. -/
theorem isBalancedDeligneKellyProduct_col
    (hlong : ((A.row p r (g.trans g')).balanced h h').IsBalancedDeligneKellyProduct)
    (hrow : ((A.row p q g).balanced h h').IsBalancedDeligneKellyProduct)
    (hrow' : ((A.row q r g').balanced h h').IsBalancedDeligneKellyProduct)
    (hrowMid : ((A.row q q le_rfl).balanced h h').IsBalancedDeligneKellyProduct)
    (hcol : ((A.col i j h).balanced g g').IsBalancedDeligneKellyProduct)
    (hcol' : ((A.col j l h').balanced g g').IsBalancedDeligneKellyProduct)
    (hcolMid : ((A.col j j le_rfl).balanced g g').IsBalancedDeligneKellyProduct) :
    ((A.col i l (h.trans h')).balanced g g').IsBalancedDeligneKellyProduct := by
  refine ⟨hlong.isLocallyPresentable, A.isCocontinuousBilinear_col h h' g g', fun L _ _ _ _ => ?_⟩
  let R := BalancedFunctor.cocontinuousPostcomp (A.isCocontinuousBilinear_col h h' g g') L
  let C := BalancedFunctor.cocontinuousPostcomp (A.isCocontinuousBilinear_row h h' g g') L
  have hC : C.IsEquivalence := hlong.isEquivalence L
  let M := fun T => A.matchComposite h h' g g' (L := L) T
  have hT : ∀ {T T' : CocontinuousLinearFunctor k (A.Cell i l (h.trans h') p r (g.trans g')) L}
      (τ : T ⟶ T') a b c d, ((M T).app a b c d).hom ≫
        ((C.map τ).hom.toNatTrans.app (A.vmul g g' h a c)).app (A.vmul g g' h' b d) =
      ((R.map τ).hom.toNatTrans.app ((A.row p q g).mul h h' a b)).app
          ((A.row q r g').mul h h' c d) ≫ ((M T').app a b c d).hom :=
    fun τ a b c d => τ.hom.naturality _
  have : R.Faithful := ⟨fun {T T'} τ τ' e => C.map_injective (ObjectProperty.hom_ext _
    (BalancedFunctor.hom_ext (quadTrans_ext hcol hcol'
      (C.obj T).property.cocontinuousLinear_left (C.obj T).property.cocontinuousLinear_right
      (C.obj T').property.cocontinuousLinear_left (C.obj T').property.cocontinuousLinear_right
      fun a c b d => (cancel_epi ((M T).app a b c d).hom).1 ((hT τ a b c d).trans
        (((congrArg (fun t : R.obj T ⟶ R.obj T' =>
          (t.hom.toNatTrans.app ((A.row p q g).mul h h' a b)).app ((A.row q r g').mul h h' c d) ≫
            ((M T').app a b c d).hom) e)).trans (hT τ' a b c d).symm)))))⟩
  have : R.Full := ⟨fun {T T'} η => by
    obtain ⟨θ, hθ⟩ := Match.exists_transfer hcol hcol' hcolMid (M T) (M T')
      (C.obj T).property (C.obj T').property η.hom
    obtain ⟨τ, hτ⟩ := C.map_surjective (ObjectProperty.homMk θ)
    refine ⟨τ, ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext (quadTrans_ext hrow hrow'
      (R.obj T).property.cocontinuousLinear_left (R.obj T).property.cocontinuousLinear_right
      (R.obj T').property.cocontinuousLinear_left (R.obj T').property.cocontinuousLinear_right
      fun a b c d => (cancel_mono ((M T').app a b c d).hom).1 ((hT τ a b c d).symm.trans ?_)))⟩
    rw [hτ]
    exact hθ a b c d⟩
  have : R.EssSurj := ⟨fun K => by
    obtain ⟨H, hH, ⟨N⟩⟩ := A.exists_match hcol hcol' hcolMid K.obj K.property
    let T := C.objPreimage ⟨H, hH⟩
    let e : C.obj T ≅ ⟨H, hH⟩ := C.objObjPreimageIso ⟨H, hH⟩
    obtain ⟨η, hη⟩ := Match.exists_transfer (A := A.transpose) hrow hrow' hrowMid (M T).flip N.flip
      (R.obj T).property K.property e.hom.hom
    obtain ⟨η', hη'⟩ := Match.exists_transfer (A := A.transpose) hrow hrow' hrowMid N.flip
      (M T).flip K.property (R.obj T).property e.inv.hom
    refine ⟨T, ⟨ObjectProperty.isoMk _ ⟨η, η', ?_, ?_⟩⟩⟩
    · refine BalancedFunctor.hom_ext (quadTrans_ext hrow hrow'
        (R.obj T).property.cocontinuousLinear_left (R.obj T).property.cocontinuousLinear_right
        (R.obj T).property.cocontinuousLinear_left (R.obj T).property.cocontinuousLinear_right
        fun a b c d => (cancel_epi ((M T).app a b c d).inv).1 ?_)
      exact comp_eq_id (hη a c b d) (hη' a c b d)
        (congrArg (fun t : C.obj T ⟶ C.obj T =>
          (t.hom.toNatTrans.app (A.vmul g g' h a c)).app (A.vmul g g' h' b d)) e.hom_inv_id)
    · refine BalancedFunctor.hom_ext (quadTrans_ext hrow hrow'
        K.property.cocontinuousLinear_left K.property.cocontinuousLinear_right
        K.property.cocontinuousLinear_left K.property.cocontinuousLinear_right
        fun a b c d => (cancel_epi (N.app a b c d).inv).1 ?_)
      exact comp_eq_id (hη' a c b d) (hη a c b d)
        (congrArg (fun t : (⟨H, hH⟩ : CocontinuousBalancedFunctor k _ _ _ L) ⟶ ⟨H, hH⟩ =>
          (t.hom.toNatTrans.app (A.vmul g g' h a c)).app (A.vmul g g' h' b d)) e.inv_hom_id)⟩
  exact { }

end Plane

end BraidedDualizability.BrTensModel

end
