import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedSquare
import Canon.PrTensor.Presentation.Proofs.Model.BalancedCode
import Canon.PrTensor.Presentation.Proofs.Model.Relations

/-!
# Squares of coded horizontal composites

A horizontal composite of cocontinuous bimodule functors between presentable bimodule categories
is a square of balanced functors, and hence one of their codes; a horizontal transformation is a
transformation of these squares.

## Main definitions

* `BraidedDualizability.TensModel.HorizontalComposite.codedSquare`: the square of the codes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.HorizontalComposite

open Canon

universe u

variable {k : Type u} [Field k] {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M M' : Canon.TensorCatBimodule C D} {N N' : Canon.TensorCatBimodule D E}
  {R R' : Canon.TensorCatBimodule C E}
  {B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
  {B' : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
    R'.carrier}
  {F F₁ : BimHom k C.carrier D.carrier M.carrier M'.carrier}
  {G G₁ : BimHom k D.carrier E.carrier N.carrier N'.carrier}
  {H H₁ : BimHom k C.carrier E.carrier R.carrier R'.carrier}

/-- The square of a horizontal composite, over the codes of the tensor categories. -/
def decodedSquare (h : HorizontalComposite B B' F.obj G.obj H.obj) :
    Canon.BimoduleBalancedFunctor.Square (BimoduleBalancedFunctor.decoded B)
      (BimoduleBalancedFunctor.decoded B')
      ((BimoduleFunctor.restrict (TensorCat.decode C) (TensorCat.decode D)
        ((TensorCat.isCocontinuousLinear_decode C).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode D).isRightExactLinear k)).obj F.obj)
      ((BimoduleFunctor.restrict (TensorCat.decode D) (TensorCat.decode E)
        ((TensorCat.isCocontinuousLinear_decode D).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode E).isRightExactLinear k)).obj G.obj)
      ((BimoduleFunctor.restrict (TensorCat.decode C) (TensorCat.decode E)
        ((TensorCat.isCocontinuousLinear_decode C).isRightExactLinear k)
        ((TensorCat.isCocontinuousLinear_decode E).isRightExactLinear k)).obj H.obj) where
  iso := h.iso
  naturality_left := h.naturality_left
  naturality_right := h.naturality_right
  balance m d n := h.balance m ((TensorCat.decode D).obj d) n
  leftAction c m n := h.leftAction ((TensorCat.decode C).obj c) m n
  rightAction m n e := h.rightAction m n ((TensorCat.decode E).obj e)

/-- The square of codes of a horizontal composite. -/
def codedSquare (h : HorizontalComposite B B' F.obj G.obj H.obj) :
    Canon.BimoduleBalancedFunctor.Square (BimoduleBalancedFunctor.coded B)
      (BimoduleBalancedFunctor.coded B') ((TensorCatBimodule.codeMap M M').obj F).obj
      ((TensorCatBimodule.codeMap N N').obj G).obj ((TensorCatBimodule.codeMap R R').obj H).obj :=
  ((Canon.BimoduleBalancedFunctor.Square.collapse (BimoduleBalancedFunctor.decoded B)
      (TensorCatBimodule.decode M) (TensorCatBimodule.decode N) (TensorCatBimodule.encode R)
      (TensorCatBimodule.decode R) (TensorCatBimodule.encodeDecodeIso R)).comp
        h.decodedSquare).comp
    (Canon.BimoduleBalancedFunctor.Square.expand (BimoduleBalancedFunctor.decoded B')
      (TensorCatBimodule.decode M') (TensorCatBimodule.decode N') (TensorCatBimodule.encode R')
      (TensorCatBimodule.encode M') (TensorCatBimodule.encode N')
      (TensorCatBimodule.encodeDecodeIso M') (TensorCatBimodule.encodeDecodeIso N'))

/-- A horizontal transformation is a transformation of the squares of codes. -/
theorem IsHorizontalTransformation.coded
    {h : HorizontalComposite B B' F.obj G.obj H.obj}
    {h₁ : HorizontalComposite B B' F₁.obj G₁.obj H₁.obj} {η : F ⟶ F₁} {θ : G ⟶ G₁}
    {ζ : H ⟶ H₁} (ht : h.IsHorizontalTransformation h₁ η.hom θ.hom ζ.hom) :
    h.codedSquare.IsTransformation h₁.codedSquare
      ((TensorCatBimodule.codeMap M M').map η).hom.toNatTrans
      ((TensorCatBimodule.codeMap N N').map θ).hom.toNatTrans
      ((TensorCatBimodule.codeMap R R').map ζ).hom.toNatTrans :=
  Canon.BimoduleBalancedFunctor.Square.IsTransformation.whiskerRight
    (Canon.BimoduleBalancedFunctor.Square.IsTransformation.whiskerLeft _
      (t := h.decodedSquare) (t₁ := h₁.decodedSquare) (η := η.hom.toNatTrans)
      (θ := θ.hom.toNatTrans) (ζ := ζ.hom.toNatTrans) ht) _

end BraidedDualizability.TensModel.HorizontalComposite

end
