/-
The category of bimodule endofunctors as a monoidal bimodule over the two centres.
-/
import Canon.Lemmas.TensorCat.CentreFunctor.RightExact
import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.TensorCat.CentralBimodule

/-!
# The monoidal bimodule of bimodule endofunctors

For a finite bimodule category `M` from `C` to `D`, the category of bimodule endofunctors of
`M` with its canonical functor to its centre is a monoidal bimodule over the two centres.

* `TensorCat.FinBimodCat.endBimodule M`: with `F ⊗ G = F ∘ G`, over `Z(C)` and `Z(D)`.
* `TensorCat.FinBimodCat.oppositeEndBimodule M`: with `F ⊗ G = G ∘ F`, over `Z(C)^rev` and
  `Z(D)^rev`.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory

open DrinfeldCenter (linearMonoidalCat)

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- The monoidal `Z(C)`–`Z(D)`-bimodule of a finite bimodule category `M` from `C` to `D`: the
category `Fun_{C|D}(M, M)` with `F ⊗ G = F ∘ G` (`endCat M`) and the functor that sends `(z, w)`
to `m ↦ (z ⊙ₗ m) ⊙ᵣ w` with its canonical half-braidings (`endCentreFunctor M`).

See more: kong-zheng-center-functor-fully p.19
Convention: the finite monoidal categories `C` and `D` of the source are taken rigid (finite tensor categories), the special setting of its theorem on multifusion categories; the functor is given on pairs, in place of the Deligne product. -/
def endBimodule (M : FinBimodCat k C D) :
    CentralBimodule k (linearMonoidalCat k C.carrier) (linearMonoidalCat k D.carrier) where
  carrier := M.endCat
  functor := M.endCentreFunctor
  monoidal := M.endCentreFunctorMonoidal
  preservesFiniteColimits_left := M.preservesFiniteColimits_sectL_endCentreFunctor
  preservesFiniteColimits_right := M.preservesFiniteColimits_sectR_endCentreFunctor
  additive_left := M.additive_sectL_endCentreFunctor
  linear_left := M.linear_sectL_endCentreFunctor
  additive_right := M.additive_sectR_endCentreFunctor
  linear_right := M.linear_sectR_endCentreFunctor
  isProdBraided := M.isProdBraided_endCentreFunctor

/-- The monoidal bimodule of a finite bimodule category `M` from `C` to `D` in the convention
`F ⊗ G = G ∘ F`: the category `oppositeEndCat M` with `oppositeEndCentreFunctor M`, a braided
monoidal functor from `Z(C) × Z(D)^rev` to its centre. Since the first braided category of a
monoidal bimodule enters reversed, it is a monoidal bimodule over `Z(C)^rev` and `Z(D)^rev`.

See more: ostrik-module-categories-over p.4
Convention: a bimodule over `P` and `Q` with a functor out of `P ⊠ Q^rev`, in the notation of the source, is a monoidal bimodule over `P^rev` and `Q^rev` here. -/
def oppositeEndBimodule (M : FinBimodCat k C D) :
    letI := reverseBraidedCategory (linearMonoidalCat k C.carrier)
    letI := reverseBraidedCategory (linearMonoidalCat k D.carrier)
    CentralBimodule k (linearMonoidalCat k C.carrier) (linearMonoidalCat k D.carrier) :=
  letI := reverseBraidedCategory (linearMonoidalCat k C.carrier)
  letI := reverseBraidedCategory (linearMonoidalCat k D.carrier)
  { carrier := M.oppositeEndCat
    functor := M.oppositeEndCentreFunctor
    monoidal := M.oppositeEndCentreFunctorMonoidal
    preservesFiniteColimits_left := M.preservesFiniteColimits_sectL_oppositeEndCentreFunctor
    preservesFiniteColimits_right := M.preservesFiniteColimits_sectR_oppositeEndCentreFunctor
    additive_left := M.additive_sectL_oppositeEndCentreFunctor
    linear_left := M.linear_sectL_oppositeEndCentreFunctor
    additive_right := M.additive_sectR_oppositeEndCentreFunctor
    linear_right := M.linear_sectR_oppositeEndCentreFunctor
    isProdBraided := M.isProdBraided_oppositeEndCentreFunctor }

end TensorCat.FinBimodCat
