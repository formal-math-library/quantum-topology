/-
The inverse of a pairing and the central functors carried back along it.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.InverseCrossing
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.PairBackCentred
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Restriction

/-!
# The inverse of a pairing

Let `C` be paired with `G` by an equivalence. Its inverse `Cᴹᵒᵖ ⥤ G` is monoidal, linear and
cocontinuous out of `C`, and carries the two central functors of `C` to those of `G`, reversing the
half-braidings and the products. A double opposite does nothing to a central functor.

* `BraidedDualizability.AdjointOne.pairingInv`: the inverse.
* `BraidedDualizability.AdjointOne.pairingBackRight`, `pairingBackLeft`: the central functors.
* `BraidedDualizability.AdjointOne.doubleOppositeIso`: a central functor in the double opposite.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] monoidalOppositeRightAction monoidalOppositeLeftAction

section Trivial

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {E : Type u} [Category.{v} E]
  (F : E ⥤ DrinfeldCenter D)

/-- An object is its own double opposite. -/
def doubleOppositeIso :
    (F ⋙ DrinfeldCenter.forget D) ⋙ (mopMopEquivalence D).inverse ⋙ unmopFunctor Dᴹᵒᵖ ≅
      (F ⋙ DrinfeldCenter.mopFunctor) ⋙ DrinfeldCenter.forget Dᴹᵒᵖ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- Half-braidings are inverted in the opposite. -/
theorem doubleOppositeIso_crossing (a : E) (g : D) :
    (μ (mopMopEquivalence D).inverse (F.obj a).1 g).unmop ≫
      ((mopMopEquivalence D).inverse.map ((F.obj a).2.β g).hom).unmop ≫
        (δ (mopMopEquivalence D).inverse g (F.obj a).1).unmop ≫
          (doubleOppositeIso F).hom.app a ▷ ((mopMopEquivalence D).inverse.obj g).unmop ≫
            (((F ⋙ DrinfeldCenter.mopFunctor).obj a).2.β
              ((mopMopEquivalence D).inverse.obj g).unmop).hom =
      ((mopMopEquivalence D).inverse.obj g).unmop ◁ (doubleOppositeIso F).hom.app a :=
  Quiver.Hom.unmop_inj (by
    change 𝟙 _ ≫ ((F.obj a).2.β g).hom ≫ 𝟙 _ ≫ g ◁ 𝟙 (F.obj a).1 ≫ ((F.obj a).2.β g).inv =
      𝟙 (F.obj a).1 ▷ g
    simp)

/-- Products are reversed by the braiding in the opposite. -/
theorem doubleOppositeIso_tensor [MonoidalCategory E] [F.Monoidal] (a b : E) :
    ((mopMopEquivalence D).inverse.map (δ F a b).f).unmop ≫
      (δ (mopMopEquivalence D).inverse (F.obj a).1 (F.obj b).1).unmop ≫
        ((doubleOppositeIso F).hom.app b ⊗ₘ (doubleOppositeIso F).hom.app a) ≫
          (((F ⋙ DrinfeldCenter.mopFunctor).obj b).2.β
            ((F ⋙ DrinfeldCenter.mopFunctor).obj a).1).hom =
      (doubleOppositeIso F).hom.app (a ⊗ b) ≫ (δ (F ⋙ DrinfeldCenter.mopFunctor) a b).f :=
  Quiver.Hom.unmop_inj (by
    rw [comp_δ]
    change (δ F a b).f ≫ 𝟙 _ ≫ (𝟙 (F.obj a).1 ⊗ₘ 𝟙 (F.obj b).1) ≫
      ((F.obj b).2.β (F.obj a).1).inv = 𝟙 _ ≫ (δ F a b).f ≫
        (δ (DrinfeldCenter.mopFunctor (C := D)) (F.obj a) (F.obj b)).f.unmop
    rw [(mopFunctor_δ (F.obj a) (F.obj b)).1]
    simp
    rfl)

end Trivial

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} {K : CentralAlgebra B B}
  (h : CentralAlgebra.MopPairing C G) [h.functor.IsEquivalence]
  (γ : CentralAlgebraComposition G D K)

/-- The inverse of a pairing by an equivalence. -/
abbrev pairingInv : C.carrierᴹᵒᵖ ⥤ G.carrier :=
  h.functor.asEquivalence.inverse

/-- The inverse of a pairing is monoidal. -/
@[instance_reducible]
def pairingInvMonoidal : (pairingInv h).Monoidal :=
  letI : h.functor.asEquivalence.functor.Monoidal := h.monoidal
  h.functor.asEquivalence.inverseMonoidal

attribute [local instance] pairingInvMonoidal

/-- The unit of the inverse of a pairing. -/
abbrev pairingUnit : 𝟭 G.carrier ≅ h.functor ⋙ pairingInv h :=
  h.functor.asEquivalence.unitIso

instance : NatTrans.IsMonoidal (pairingUnit h).hom :=
  letI : h.functor.asEquivalence.functor.Monoidal := h.monoidal
  haveI : h.functor.asEquivalence.IsMonoidal :=
    TensorCat.isMonoidal_inverseMonoidal h.functor.asEquivalence
  inferInstanceAs (NatTrans.IsMonoidal h.functor.asEquivalence.toAdjunction.unit)

/-- The inverse of a pairing, out of `C`, is linear and cocontinuous. -/
theorem isCocontinuousLinear_pairingInv :
    IsCocontinuousLinear k (mopFunctor C.carrier ⋙ pairingInv h) := by
  let e : G.carrier ≌ C.carrier := h.functor.asEquivalence.trans (unmopEquiv C.carrier)
  have : e.functor.Additive := h.cocontinuous.additive
  have : e.functor.Linear k := h.cocontinuous.linear
  exact (⟨inferInstance, inferInstance, inferInstance⟩ : IsCocontinuousLinear k e.inverse)

/-- The central functor on `A` carried to `G` by the inverse of a pairing. -/
def pairingBackRight : G.central.right ⋙ DrinfeldCenter.forget G.carrier ≅
    (C.central.left ⋙ DrinfeldCenter.forget C.carrier) ⋙ mopFunctor C.carrier ⋙ pairingInv h :=
  NatIso.ofComponents
    (fun a ↦ (pairingUnit h).app _ ≪≫ (pairingInv h).mapIso (h.rightIso.app a))
    fun {a b} f ↦ by
      have e₁ := (pairingUnit h).hom.naturality (G.central.right.map f).f
      have e₂ := congrArg (pairingInv h).map (h.rightIso.hom.naturality f)
      rw [(pairingInv h).map_comp, (pairingInv h).map_comp] at e₂
      exact ((reassoc_of% e₁) _).trans ((congrArg (_ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)

/-- The central functor on `B` carried to `G` by the inverse of a pairing. -/
def pairingBackLeft : G.central.left ⋙ DrinfeldCenter.forget G.carrier ≅
    (C.central.right ⋙ DrinfeldCenter.forget C.carrier) ⋙ mopFunctor C.carrier ⋙ pairingInv h :=
  NatIso.ofComponents
    (fun b ↦ (pairingUnit h).app _ ≪≫ (pairingInv h).mapIso (h.leftIso.app b))
    fun {a b} f ↦ by
      have e₁ := (pairingUnit h).hom.naturality (G.central.left.map f).f
      have e₂ := congrArg (pairingInv h).map (h.leftIso.hom.naturality f)
      rw [(pairingInv h).map_comp, (pairingInv h).map_comp] at e₂
      exact ((reassoc_of% e₁) _).trans ((congrArg (_ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)

theorem pairingBackRight_crossing (a : A.carrier) (c : C.carrier) :
    ((G.central.right.obj a).2.β ((pairingInv h).obj (mop c))).hom ≫
        (pairingInv h).obj (mop c) ◁ (pairingBackRight h).hom.app a =
      (pairingBackRight h).hom.app a ▷ (pairingInv h).obj (mop c) ≫
        conj (pairingInv h) ((DrinfeldCenter.mopObj (C.central.left.obj a)).2.β (mop c)).hom :=
  crossing_inverse (pairingUnit h) _ (DrinfeldCenter.mopFunctorInv.obj (C.central.left.obj a))
    (h.rightIso.hom.app a) (h.rightIso_crossing a) (mop c)

theorem pairingBackLeft_crossing (b : B.carrier) (c : C.carrier) :
    ((G.central.left.obj b).2.β ((pairingInv h).obj (mop c))).hom ≫
        (pairingInv h).obj (mop c) ◁ (pairingBackLeft h).hom.app b =
      (pairingBackLeft h).hom.app b ▷ (pairingInv h).obj (mop c) ≫
        conj (pairingInv h) ((DrinfeldCenter.mopObj (C.central.right.obj b)).2.β (mop c)).hom :=
  crossing_inverse (pairingUnit h) _ (DrinfeldCenter.mopFunctor.obj (C.central.right.obj b))
    (h.leftIso.hom.app b) (h.leftIso_crossing b) (mop c)

/-- The central functor on `A` carried back respects units. -/
theorem pairingBackRight_unit :
    (ε G.central.right).f ≫ (pairingBackRight h).hom.app (𝟙_ A.carrier) =
      ε (pairingInv h) ≫ (pairingInv h).map (ε C.central.left).f.mop := by
  have := h.rightIso_isMonoidal
  have e := inverse_unit (pairingUnit h) h.rightIso.hom
  simp only [comp_ε] at e
  exact ((congrArg (· ≫ _) (Category.id_comp _)).symm.trans e).trans
    (congrArg (fun t ↦ ε (pairingInv h) ≫ (pairingInv h).map t)
      ((Category.id_comp _).trans (Category.id_comp _)))

/-- The central functor on `A` carried back reverses products. -/
theorem pairingBackRight_tensor (a b : A.carrier) :
    (μ G.central.right b a).f ≫ (G.central.right.map (β_ b a).hom).f ≫
        (pairingBackRight h).hom.app (a ⊗ b) =
      ((pairingBackRight h).hom.app b ⊗ₘ (pairingBackRight h).hom.app a) ≫
        μ (pairingInv h) (mop (C.central.left.obj b).1) (mop (C.central.left.obj a).1) ≫
          (pairingInv h).map (μ C.central.left a b).f.mop := by
  have := h.rightIso_isMonoidal
  have e := inverse_tensor (pairingUnit h) h.rightIso.hom b a
  have n := (pairingBackRight h).hom.naturality (β_ b a).hom
  simp only [comp_μ] at e
  refine (congrArg (_ ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((congrArg (· ≫ _) (Category.id_comp _)).symm.trans e)).trans ?_))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (((pairingInv h).map_comp _ _).symm.trans ?_))))
  refine congrArg (pairingInv h).map (Quiver.Hom.unmop_inj ?_)
  change (𝟙 _ ≫ (μ (DrinfeldCenter.mopFunctorInv (C := C.carrier))
      (C.central.left.obj b) (C.central.left.obj a)).f.unmop ≫
        (μ C.central.left b a).f) ≫ (C.central.left.map (β_ b a).hom).f =
    (μ C.central.left a b).f
  rw [show (μ (DrinfeldCenter.mopFunctorInv (C := C.carrier))
      (C.central.left.obj b) (C.central.left.obj a)).f.unmop = _ from
    DrinfeldCenter.mopμInvIso_hom _ _]
  have hb := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := C.central.left) b a)
  simp only [Category.id_comp]
  exact (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 hb)

/-- The central functor on `B` carried back respects units. -/
theorem pairingBackLeft_unit :
    (ε G.central.left).f ≫ (pairingBackLeft h).hom.app (𝟙_ B.carrier) =
      ε (pairingInv h) ≫ (pairingInv h).map (ε C.central.right).f.mop := by
  have := h.leftIso_isMonoidal
  have e := inverse_unit (pairingUnit h) h.leftIso.hom
  simp only [comp_ε] at e
  exact ((congrArg (· ≫ _) (Category.id_comp _)).symm.trans e).trans
    (congrArg (fun t ↦ ε (pairingInv h) ≫ (pairingInv h).map t)
      ((Category.id_comp _).trans (Category.id_comp _)))

/-- The central functor on `B` carried back reverses products. -/
theorem pairingBackLeft_tensor (a b : B.carrier) :
    (μ G.central.left b a).f ≫ (G.central.left.map (β_ b a).hom).f ≫
        (pairingBackLeft h).hom.app (a ⊗ b) =
      ((pairingBackLeft h).hom.app b ⊗ₘ (pairingBackLeft h).hom.app a) ≫
        μ (pairingInv h) (mop (C.central.right.obj b).1) (mop (C.central.right.obj a).1) ≫
          (pairingInv h).map (μ C.central.right a b).f.mop := by
  have := h.leftIso_isMonoidal
  have e := inverse_tensor (pairingUnit h) h.leftIso.hom b a
  have n := (pairingBackLeft h).hom.naturality (β_ b a).hom
  simp only [comp_μ] at e
  refine (congrArg (_ ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((congrArg (· ≫ _) (Category.id_comp _)).symm.trans e)).trans ?_))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (((pairingInv h).map_comp _ _).symm.trans ?_))))
  refine congrArg (pairingInv h).map (Quiver.Hom.unmop_inj ?_)
  change (𝟙 _ ≫ ((C.central.right.obj a).2.β (C.central.right.obj b).1).hom ≫
    (μ C.central.right b a).f) ≫ (C.central.right.map (β_ b a).hom).f =
      (μ C.central.right a b).f
  have hb := congrArg (· ≫ (C.central.right.map (β_ b a).hom).f)
    (congrArg Center.Hom.f (C.central.right_braided a b))
  have hi : (C.central.right.map (β_ b a).inv).f ≫ (C.central.right.map (β_ b a).hom).f = 𝟙 _ :=
    (congrArg Center.Hom.f ((C.central.right.map_comp _ _).symm.trans
      ((congrArg C.central.right.map (β_ b a).inv_hom_id).trans (C.central.right.map_id _))) :)
  simp only [Category.id_comp]
  refine hb.symm.trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans (Category.comp_id _))

end BraidedDualizability.AdjointOne

end
