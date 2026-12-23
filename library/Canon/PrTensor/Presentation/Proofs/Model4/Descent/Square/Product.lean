import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage
import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Separating

/-!
# Balanced functors out of composites in a product of collages

In a product of collages `Φ : A × B → C` the interchange identifies, compatibly with the balancings,
a composite in `C` read on pairs with the products of composites in `A` and `B`. A lift of a
balanced functor `K` out of a composable pair in `C` is a bifunctor on the composites in `A` and
`B` with the same values on quadruples; lifts exist when those composites are relative products.

## Main definitions

* `BraidedDualizability.BrTensModel.pairsInterchange`: the interchange on quadruples.
* `BraidedDualizability.BrTensModel.SquareLift`: lifts of balanced functors to the composites.
* `BraidedDualizability.BrTensModel.SquareLift.postcomp`: the lift of a composite after
  composition.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A B C : Collage k Q}
  (Φ : CollageProduct A B C) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  CollageProduct.pairsMonoidal Canon.prodLeftAction Canon.prodRightAction

/-- A composite in a product of collages on pairs is the product of the composites. -/
def pairsInterchange :
    restrictBoth (C.balanced g g').toFunctor (Φ.pairs p q g) (Φ.pairs q r g') ≅
      quadFunctor (A.balanced g g') (B.balanced g g') (Φ.functor p r (g.trans g')) :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => Φ.interchange g g' x.1 x.2 y.1 y.2)
      fun f => Φ.interchange_naturality_right g g' x f)
    fun f => NatTrans.ext (funext fun y => Φ.interchange_naturality_left g g' f y)

/-- The interchange respects the balancings over the pairs at the middle point. -/
theorem pairsInterchange_commutes :
    (TensModel.balancing (Φ.baseActions g g') (C.balanced g g')).Commutes
      (quadBalancing (A.balanced g g') (B.balanced g g') (Φ.functor p r (g.trans g')))
      fun x y => ((pairsInterchange Φ g g').hom.app x).app y := fun x c y => by
  change ((C.mulRight g g' (Φ.interchange g le_rfl x.1 x.2 c.1 c.2).inv _) ≫
      (C.assoc g le_rfl g' _ _ _).hom ≫
        C.mulLeft g g' _ (Φ.interchange le_rfl g' c.1 c.2 y.1 y.2).hom) ≫
      (Φ.interchange g g' x.1 x.2 _ _).hom =
    (Φ.interchange g g' _ _ y.1 y.2).hom ≫
      bimap (Φ.functor p r (g.trans g')) (A.assoc g le_rfl g' x.1 c.1 y.1).hom
        (B.assoc g le_rfl g' x.2 c.2 y.2).hom
  simp only [Category.assoc]
  rw [← Φ.interchange_assoc g le_rfl g' x.1 x.2 c.1 c.2 y.1 y.2]
  have hinv : C.mulRight g g' (Φ.interchange g le_rfl x.1 x.2 c.1 c.2).inv
      (((Φ.functor q r g').obj y.1).obj y.2) ≫
    C.mulRight g g' (Φ.interchange g le_rfl x.1 x.2 c.1 c.2).hom
      (((Φ.functor q r g').obj y.1).obj y.2) = 𝟙 _ := by
    simp [Collage.mulRight, ← NatTrans.comp_app, ← Functor.map_comp]
  exact (reassoc_of% hinv) _

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A lift of a balanced functor on a composable pair of cells of `C`: a bifunctor on the
composites in `A` and `B` with the same values and balancing on quadruples. -/
structure SquareLift (K : BalancedFunctor k (C.Cell q q le_rfl) (C.Cell p q g) (C.Cell q r g') L)
    where
  /-- The bifunctor on composites. -/
  functor : A.Cell p r (g.trans g') ⥤ B.Cell p r (g.trans g') ⥤ L
  /-- It is cocontinuous linear in each variable. -/
  cocontinuous : IsCocontinuousBilinear k functor
  /-- Its values on quadruples are those of the balanced functor on products. -/
  e : quadFunctor (A.balanced g g') (B.balanced g g') functor ≅
    restrictBoth K.toFunctor (Φ.pairs p q g) (Φ.pairs q r g')
  /-- The comparison respects the balancings. -/
  commutes : (quadBalancing (A.balanced g g') (B.balanced g g') functor).Commutes
    (TensModel.balancing (Φ.baseActions g g') K) fun x y => (e.hom.app x).app y

/-- If the composites in `A` and `B` are relative products, every balanced functor that is
cocontinuous linear in each variable has a lift. -/
theorem exists_squareLift [IsLocallyPresentable.{u} L]
    (hA : (A.balanced g g').IsBalancedDeligneKellyProduct)
    (hB : (B.balanced g g').IsBalancedDeligneKellyProduct)
    (K : BalancedFunctor k (C.Cell q q le_rfl) (C.Cell p q g) (C.Cell q r g') L)
    (hK : IsCocontinuousBilinear k K.toFunctor) : Nonempty (SquareLift Φ g g' K) := by
  have hlp := Φ.isCocontinuousBilinear_pairs p q g
  have hlp' := Φ.isCocontinuousBilinear_pairs q r g'
  obtain ⟨H, hH₁, hH₂, e, he⟩ := exists_quadBifunctor hA hB
    (TensModel.balancing (Φ.baseActions g g') K)
    (fun m' y => ((hlp.cocontinuousLinear_right m').comp
        (hK.cocontinuousLinear_right ((Φ.pairs q r g').obj y))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun x n' => ((hlp'.cocontinuousLinear_right n').comp
        (hK.cocontinuousLinear_left ((Φ.pairs p q g).obj x))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun m y => ((hlp.cocontinuousLinear_left m).comp
        (hK.cocontinuousLinear_right ((Φ.pairs q r g').obj y))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun x n => ((hlp'.cocontinuousLinear_left n).comp
        (hK.cocontinuousLinear_left ((Φ.pairs p q g).obj x))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
  exact ⟨⟨H, ⟨hH₁, hH₂⟩, e, he⟩⟩

namespace SquareLift

variable {Φ g g'}

/-- The composite in `C` followed by a cocontinuous linear functor. -/
abbrev postcompBalanced (T : CocontinuousLinearFunctor k (C.Cell p r (g.trans g')) L) :=
  ((Canon.BalancedFunctor.cocontinuousPostcomp (B := C.balanced g g')
    ⟨fun X => C.cocontinuous_left g g' X, fun Y => C.cocontinuous_right g g' Y⟩ L).obj T).obj

/-- A composite followed by a cocontinuous linear functor lifts to the product followed by it. -/
def postcomp (T : CocontinuousLinearFunctor k (C.Cell p r (g.trans g')) L) :
    SquareLift Φ g g' (postcompBalanced T) where
  functor := Φ.functor p r (g.trans g') ⋙
    (Functor.whiskeringRight (B.Cell p r (g.trans g')) _ L).obj T.obj
  cocontinuous :=
    have h : IsCocontinuousBilinear k (Φ.functor p r (g.trans g')) :=
      ⟨Φ.cocontinuous_left p r _, Φ.cocontinuous_right p r _⟩
    h.comp k T.property
  e := NatIso.ofComponents
    (fun x => NatIso.ofComponents
      (fun y => T.obj.mapIso (Φ.interchange g g' x.1 x.2 y.1 y.2).symm)
      fun {y y'} f => by
        change (T.obj.map _ ≫ T.obj.map _) ≫ T.obj.map _ = T.obj.map _ ≫ T.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg T.obj.map (((pairsInterchange Φ g g').inv.app x).naturality f))
    fun {x x'} f => NatTrans.ext (funext fun y => by
      change (T.obj.map _ ≫ T.obj.map _) ≫ T.obj.map _ = T.obj.map _ ≫ T.obj.map _
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg T.obj.map (congr_app ((pairsInterchange Φ g g').inv.naturality f) y))
  commutes := fun x c y => by
    have h := commutes_inv (pairsInterchange_commutes Φ g g') x c y
    change (T.obj.map _ ≫ T.obj.map _) ≫ T.obj.map _ =
      T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _ ≫ T.obj.map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg T.obj.map h

end SquareLift

end BraidedDualizability.BrTensModel

end
