import Canon.PrTensor.Presentation.Proofs.Model.ExternalCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CodedCrossing

/-!
# Pairs of crossings on codes

In a product of bimodule categories a crossing of the product may be the pair of crossings of the
factors, through comparisons of the crossed objects with products. This passes to the codes.

## Main results

* `BraidedDualizability.BrTensModel.codedCrossing_pair`: coded crossings of pairs are pairs of
  coded crossings.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] prodLeftAction prodRightAction

/-- A morphism to a product, moved to the code, decodes to that morphism. -/
theorem decode_map_encode_pair {k : Type u} [Field k] {C C' P : Canon.TensorCat.{u, u, u + 1} k}
    (e : TensorCatProduct C C' P) {p p' : P.carrier} {x : C.carrier} {x' : C'.carrier}
    (u : p ⟶ p') (v : p' ⟶ e.box.obj (x, x')) :
    (TensModel.TensorCat.decode P).map ((TensModel.TensorCat.encode P).map u ≫
        (TensModel.TensorCat.encode P).map (v ≫ e.box.map
          (((TensModel.TensorCat.encodeDecodeIso C).app x).inv ×ₘ
            ((TensModel.TensorCat.encodeDecodeIso C').app x').inv))) ≫
      (TensModel.TensorCatProduct.codedBoxIso e).hom.app
          ((TensModel.TensorCat.encode C).obj x, (TensModel.TensorCat.encode C').obj x') ≫
        e.box.map (((TensModel.TensorCat.encodeDecodeIso C).app x).hom ×ₘ
          ((TensModel.TensorCat.encodeDecodeIso C').app x').hom) =
      ((TensModel.TensorCat.encodeDecodeIso P).app p).hom ≫ u ≫ v := by
  have hn := (TensModel.TensorCat.encodeDecodeIso P).hom.naturality
    (u ≫ v ≫ e.box.map (((TensModel.TensorCat.encodeDecodeIso C).app x).inv ×ₘ
      ((TensModel.TensorCat.encodeDecodeIso C').app x').inv))
  have hθ : (TensModel.TensorCatProduct.codedBoxIso e).hom.app
      ((TensModel.TensorCat.encode C).obj x, (TensModel.TensorCat.encode C').obj x') =
      (TensModel.TensorCat.encodeDecodeIso P).hom.app _ := by
    simp [TensModel.TensorCatProduct.codedBoxIso]
  rw [← Functor.map_comp, hθ]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
  have hb : e.box.map (((TensModel.TensorCat.encodeDecodeIso C).app x).inv ×ₘ
        ((TensModel.TensorCat.encodeDecodeIso C').app x').inv) ≫
      e.box.map (((TensModel.TensorCat.encodeDecodeIso C).app x).hom ×ₘ
        ((TensModel.TensorCat.encodeDecodeIso C').app x').hom) = 𝟙 _ := by
    rw [← Functor.map_comp, prod_comp, Iso.inv_hom_id, Iso.inv_hom_id]
    exact e.box.map_id _
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (u ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (v ≫ ·) hb).trans (Category.comp_id v))))))

variable {k : Type u} [Field k] {C C' P D D' Q : Canon.TensorCat.{u, u, u + 1} k}
  {eC : TensorCatProduct C C' P} {eD : TensorCatProduct D D' Q}
  {M : Canon.TensorCatBimodule C D} {M' : Canon.TensorCatBimodule C' D'}
  {R : Canon.TensorCatBimodule P Q} (e : BimoduleProduct eC eD M M' R)

/-- If the crossing of a product is the pair of crossings, so is the coded one. -/
theorem codedCrossing_pair {x : C.carrier} {x' : C'.carrier} {p : P.carrier} {y : D.carrier}
    {y' : D'.carrier} {q : Q.carrier} {eM : ∀ m : M.carrier, x ⊙ₗ m ≅ m ⊙ᵣ y}
    {eM' : ∀ m : M'.carrier, x' ⊙ₗ m ≅ m ⊙ᵣ y'} {eR : ∀ r : R.carrier, p ⊙ₗ r ≅ r ⊙ᵣ q}
    (hR : ∀ {r r' : R.carrier} (g : r ⟶ r'), p ⊴ₗ g ≫ (eR r').hom = (eR r).hom ≫ g ⊵ᵣ q)
    {i : p ⟶ eC.box.obj (x, x')} {j : q ⟶ eD.box.obj (y, y')}
    (h : ∀ z : M.carrier × M'.carrier,
      i ⊵ₗ e.box.obj z ≫ (e.leftIso (x, x') z).hom ≫
          e.box.map ((eM z.1).hom ×ₘ (eM' z.2).hom) =
        (eR (e.box.obj z)).hom ≫ e.box.obj z ⊴ᵣ j ≫ (e.rightIso z (y, y')).hom)
    {x₀ : (TensModel.TensorCat.code C).Obj} {x₀' : (TensModel.TensorCat.code C').Obj}
    {p₀ : (TensModel.TensorCat.code P).Obj} {y₀ : (TensModel.TensorCat.code D).Obj}
    {y₀' : (TensModel.TensorCat.code D').Obj} {q₀ : (TensModel.TensorCat.code Q).Obj}
    (a : (TensModel.TensorCat.decode C).obj x₀ ≅ x)
    (a' : (TensModel.TensorCat.decode C').obj x₀' ≅ x')
    (a'' : (TensModel.TensorCat.decode P).obj p₀ ≅ p)
    (b : (TensModel.TensorCat.decode D).obj y₀ ≅ y)
    (b' : (TensModel.TensorCat.decode D').obj y₀' ≅ y')
    (b'' : (TensModel.TensorCat.decode Q).obj q₀ ≅ q)
    {i₀ : p₀ ⟶ (TensModel.TensorCatProduct.codedBox eC).obj (x₀, x₀')}
    {j₀ : q₀ ⟶ (TensModel.TensorCatProduct.codedBox eD).obj (y₀, y₀')}
    (hi : (TensModel.TensorCat.decode P).map i₀ ≫
        (TensModel.TensorCatProduct.codedBoxIso eC).hom.app (x₀, x₀') ≫
          eC.box.map (a.hom ×ₘ a'.hom) = a''.hom ≫ i)
    (hj : (TensModel.TensorCat.decode Q).map j₀ ≫
        (TensModel.TensorCatProduct.codedBoxIso eD).hom.app (y₀, y₀') ≫
          eD.box.map (b.hom ×ₘ b'.hom) = b''.hom ≫ j)
    (n : (TensModel.TensorCatBimodule.code M).Obj)
    (n' : (TensModel.TensorCatBimodule.code M').Obj) :
    i₀ ⊵ₗ e.codedBox.obj (n, n') ≫ (e.codedActionMap.left (x₀, x₀') (n, n')).hom ≫
        e.codedBox.map ((codedCrossing M a b eM n).hom ×ₘ (codedCrossing M' a' b' eM' n').hom) =
      (codedCrossing R a'' b'' eR (e.codedBox.obj (n, n'))).hom ≫
        e.codedBox.obj (n, n') ⊴ᵣ j₀ ≫ (e.codedActionMap.right (n, n') (y₀, y₀')).hom := by
  let E := TensModel.TensorCatBimodule.encode R
  let m : M.carrier := (TensModel.TensorCatBimodule.decode M).toFunctor.obj n
  let m' : M'.carrier := (TensModel.TensorCatBimodule.decode M').toFunctor.obj n'
  let w : R.carrier := e.box.obj (m, m')
  let θ : (TensModel.TensorCat.decode P).obj
        ((TensModel.TensorCatProduct.codedBox eC).obj (x₀, x₀')) ⟶
      eC.box.obj ((TensModel.TensorCat.decode C).obj x₀, (TensModel.TensorCat.decode C').obj x₀') :=
    (TensModel.TensorCatProduct.codedBoxIso eC).hom.app (x₀, x₀')
  let ψ : (TensModel.TensorCat.decode Q).obj
        ((TensModel.TensorCatProduct.codedBox eD).obj (y₀, y₀')) ⟶
      eD.box.obj ((TensModel.TensorCat.decode D).obj y₀, (TensModel.TensorCat.decode D').obj y₀') :=
    (TensModel.TensorCatProduct.codedBoxIso eD).hom.app (y₀, y₀')
  let dM := (TensModel.TensorCatBimodule.decode M).toFunctor
  let dM' := (TensModel.TensorCatBimodule.decode M').toFunctor
  let μl : ((TensModel.TensorCat.decode C).obj x₀ ⊙ₗ m,
        (TensModel.TensorCat.decode C').obj x₀' ⊙ₗ m') ⟶
      (dM.obj (x₀ ⊙ₗ n), dM'.obj (x₀' ⊙ₗ n')) := Prod.mkHom (μₗ dM x₀ n) (μₗ dM' x₀' n')
  let μr : (m ⊙ᵣ (TensModel.TensorCat.decode D).obj y₀,
        m' ⊙ᵣ (TensModel.TensorCat.decode D').obj y₀') ⟶
      (dM.obj (n ⊙ᵣ y₀), dM'.obj (n' ⊙ᵣ y₀')) := Prod.mkHom (μᵣ dM n y₀) (μᵣ dM' n' y₀')
  let Lw : (TensModel.TensorCat.decode P).obj
        ((TensModel.TensorCatProduct.codedBox eC).obj (x₀, x₀')) ⊙ₗ w ⟶
      e.box.obj (dM.obj (x₀ ⊙ₗ n), dM'.obj (x₀' ⊙ₗ n')) :=
    θ ⊵ₗ w ≫ (e.leftIso ((TensModel.TensorCat.decode C).obj x₀,
      (TensModel.TensorCat.decode C').obj x₀') (m, m')).hom ≫ e.box.map μl
  let Rw : w ⊙ᵣ (TensModel.TensorCat.decode Q).obj
        ((TensModel.TensorCatProduct.codedBox eD).obj (y₀, y₀')) ⟶
      e.box.obj (dM.obj (n ⊙ᵣ y₀), dM'.obj (n' ⊙ᵣ y₀')) :=
    w ⊴ᵣ ψ ≫ (e.rightIso (m, m') ((TensModel.TensorCat.decode D).obj y₀,
      (TensModel.TensorCat.decode D').obj y₀')).hom ≫ e.box.map μr
  change i₀ ⊵ₗ E.toFunctor.obj w ≫
      (μₗ E.toFunctor ((TensModel.TensorCatProduct.codedBox eC).obj (x₀, x₀')) w ≫
        E.toFunctor.map Lw) ≫
      E.toFunctor.map (e.box.map (dM.map (codedCrossing M a b eM n).hom ×ₘ
        dM'.map (codedCrossing M' a' b' eM' n').hom)) =
    (codedCrossing R a'' b'' eR (E.toFunctor.obj w)).hom ≫ E.toFunctor.obj w ⊴ᵣ j₀ ≫
      (μᵣ E.toFunctor w ((TensModel.TensorCatProduct.codedBox eD).obj (y₀, y₀')) ≫
        E.toFunctor.map Rw)
  let Li : (TensModel.TensorCat.decode P).obj p₀ ⊙ₗ w ⟶ (TensModel.TensorCat.decode P).obj
      ((TensModel.TensorCatProduct.codedBox eC).obj (x₀, x₀')) ⊙ₗ w :=
    (TensModel.TensorCat.decode P).map i₀ ⊵ₗ w
  let Rj : w ⊙ᵣ (TensModel.TensorCat.decode Q).obj q₀ ⟶ w ⊙ᵣ (TensModel.TensorCat.decode Q).obj
      ((TensModel.TensorCatProduct.codedBox eD).obj (y₀, y₀')) :=
    w ⊴ᵣ (TensModel.TensorCat.decode Q).map j₀
  have henc : μₗ E.toFunctor p₀ w ≫ E.toFunctor.map (decodedCrossing R a'' b'' eR w).hom =
      (codedCrossing R a'' b'' eR (E.toFunctor.obj w)).hom ≫ μᵣ E.toFunctor w q₀ :=
    carriesCrossing_encode a'' b'' hR w
  have hl : i₀ ⊵ₗ E.toFunctor.obj w ≫ μₗ E.toFunctor _ w =
      μₗ E.toFunctor p₀ w ≫ E.toFunctor.map Li :=
    μₗ_naturality_left E.toFunctor i₀ w
  have hr : E.toFunctor.obj w ⊴ᵣ j₀ ≫ μᵣ E.toFunctor w _ =
      μᵣ E.toFunctor w q₀ ≫ E.toFunctor.map Rj :=
    μᵣ_naturality_right E.toFunctor w j₀
  simp only [Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg (· ≫ E.toFunctor.map Rw) hr.symm).trans
    (Category.assoc _ _ _)))
  simp only [Category.assoc]
  rw [← reassoc_of% henc]
  simp only [← Functor.map_comp]
  congr 2
  have hdM : μₗ dM x₀ n ≫ dM.map (codedCrossing M a b eM n).hom =
      (a.hom ⊵ₗ m ≫ (eM m).hom ≫ m ⊴ᵣ b.inv) ≫ μᵣ dM n y₀ :=
    carriesCrossing_decode a b eM n
  have hdM' : μₗ dM' x₀' n' ≫ dM'.map (codedCrossing M' a' b' eM' n').hom =
      (a'.hom ⊵ₗ m' ≫ (eM' m').hom ≫ m' ⊴ᵣ b'.inv) ≫ μᵣ dM' n' y₀' :=
    carriesCrossing_decode a' b' eM' n'
  have hμ : e.box.map μl ≫ e.box.map (dM.map (codedCrossing M a b eM n).hom ×ₘ
        dM'.map (codedCrossing M' a' b' eM' n').hom) =
      e.box.map (a.hom ⊵ₗ m ×ₘ a'.hom ⊵ₗ m') ≫ e.box.map ((eM m).hom ×ₘ (eM' m').hom) ≫
        e.box.map (m ⊴ᵣ b.inv ×ₘ m' ⊴ᵣ b'.inv) ≫ e.box.map μr := by
    simp only [← Functor.map_comp]
    exact congrArg e.box.map (Prod.ext (hdM.trans (by simp only [Category.assoc]; rfl))
      (hdM'.trans (by simp only [Category.assoc]; rfl)))
  have hL : (e.leftIso ((TensModel.TensorCat.decode C).obj x₀,
        (TensModel.TensorCat.decode C').obj x₀') (m, m')).hom ≫
          e.box.map (a.hom ⊵ₗ m ×ₘ a'.hom ⊵ₗ m') =
      eC.box.map (a.hom ×ₘ a'.hom) ⊵ₗ w ≫ (e.leftIso (x, x') (m, m')).hom :=
    (e.actionMap.left_naturality_left (a.hom ×ₘ a'.hom) (m, m')).symm
  have hR' : (e.rightIso (m, m') (y, y')).hom ≫
        e.box.map (m ⊴ᵣ b.inv ×ₘ m' ⊴ᵣ b'.inv) =
      w ⊴ᵣ eD.box.map (b.inv ×ₘ b'.inv) ≫ (e.rightIso (m, m')
        ((TensModel.TensorCat.decode D).obj y₀, (TensModel.TensorCat.decode D').obj y₀')).hom :=
    (e.actionMap.right_naturality_right (m, m') (b.inv ×ₘ b'.inv)).symm
  have hj' : (b''.inv ≫ (TensModel.TensorCat.decode Q).map j₀ ≫ ψ :) =
      j ≫ eD.box.map (b.inv ×ₘ b'.inv) := by
    have hb : eD.box.map (b.hom ×ₘ b'.hom) ≫ eD.box.map (b.inv ×ₘ b'.inv) = 𝟙 _ := by
      rw [← Functor.map_comp, prod_comp, b.hom_inv_id, b'.hom_inv_id]
      exact eD.box.map_id _
    rw [Iso.inv_comp_eq, ← Category.assoc b''.hom, ← hj, Category.assoc, Category.assoc, hb]
    exact congrArg (_ ≫ ·) (Category.comp_id ψ).symm
  change (TensModel.TensorCat.decode P).map i₀ ⊵ₗ w ≫ (θ ⊵ₗ w ≫
      (e.leftIso ((TensModel.TensorCat.decode C).obj x₀, (TensModel.TensorCat.decode C').obj x₀')
        (m, m')).hom ≫ e.box.map μl) ≫ e.box.map _ =
    (a''.hom ⊵ₗ w ≫ (eR w).hom ≫ w ⊴ᵣ b''.inv) ≫ w ⊴ᵣ (TensModel.TensorCat.decode Q).map j₀ ≫
      w ⊴ᵣ ψ ≫ (e.rightIso (m, m') ((TensModel.TensorCat.decode D).obj y₀,
        (TensModel.TensorCat.decode D').obj y₀')).hom ≫ e.box.map μr
  simp only [Category.assoc]
  rw [hμ, reassoc_of% hL]
  simp only [← MonoidalLeftAction.comp_actionHomLeft_assoc]
  rw [hi, MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% (h (m, m')),
    reassoc_of% hR']
  simp only [← MonoidalRightAction.actionHomRight_comp_assoc]
  rw [hj', MonoidalRightAction.actionHomRight_comp, Category.assoc]

end BraidedDualizability.BrTensModel

end
