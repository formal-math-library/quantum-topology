import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced
import Canon.PrTensor.Presentation.Proofs.Model.BimoduleCode

/-!
# Balanced functors on codes

A balanced functor of presentable bimodule categories, compatible with the outer actions, gives one
of their codes, cocontinuous in each variable if it is.

## Main definitions

* `BraidedDualizability.TensModel.BimoduleBalancedFunctor.coded`: the balanced functor on codes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.BimoduleBalancedFunctor

open Canon

universe u

variable {k : Type u} [Field k] {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M : Canon.TensorCatBimodule C D} {N : Canon.TensorCatBimodule D E}
  {R : Canon.TensorCatBimodule C E}

/-- A balanced functor of bimodule categories as one over the codes of the tensor categories. -/
def decoded (B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier
      R.carrier) :
    Canon.BimoduleBalancedFunctor k (TensorCat.code C).Obj (TensorCat.code D).Obj
      (TensorCat.code E).Obj M.carrier N.carrier R.carrier :=
  B.restrict (TensorCat.decode C) (TensorCat.decode D) (TensorCat.decode E)
    ((TensorCat.isCocontinuousLinear_decode C).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_decode D).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_decode E).isRightExactLinear k)

/-- A balanced functor of bimodule categories on their codes. -/
def coded (B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier
      R.carrier) :
    Canon.BimoduleBalancedFunctor k (TensorCat.code C).Obj (TensorCat.code D).Obj
      (TensorCat.code E).Obj (TensorCatBimodule.code M).Obj (TensorCatBimodule.code N).Obj
      (TensorCatBimodule.code R).Obj :=
  ((decoded B).pullback (TensorCatBimodule.decode M) (TensorCatBimodule.decode N)).postcomp
    (TensorCatBimodule.encode R)

/-- The balanced functor on codes is cocontinuous in each variable if the original one is. -/
theorem isCocontinuousBilinear_coded
    {B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier
      R.carrier}
    (hB : IsCocontinuousBilinear k B.toFunctor) :
    IsCocontinuousBilinear k (coded B).toFunctor :=
  ⟨fun m ↦ ((TensorCatBimodule.isCocontinuousLinear_decode N).comp
      (hB.cocontinuousLinear_left ((TensorCatBimodule.decode M).toFunctor.obj m))).comp
        (TensorCatBimodule.isCocontinuousLinear_encode R),
    fun n ↦ ((TensorCatBimodule.isCocontinuousLinear_decode M).comp
      (hB.cocontinuousLinear_right ((TensorCatBimodule.decode N).toFunctor.obj n))).comp
        (TensorCatBimodule.isCocontinuousLinear_encode R)⟩

end BraidedDualizability.TensModel.BimoduleBalancedFunctor

end
