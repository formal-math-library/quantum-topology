/-
The canonical functor from the centres of two tensor categories to the centre of the reversed
category of bimodule endofunctors of a bimodule category between them.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.CommutingModules
import Canon.TensorCat.BimoduleCentreFactors
import Canon.TensorCat.ProdBraided

/-!
# The centre of the reversed category of bimodule endofunctors

Let `C` and `D` be finite tensor categories and `M` a finite bimodule category from `C` to `D`.

* `TensorCat.FinBimodCat.oppositeEndCentreFunctor M`: the monoidal functor from `Z(C) × Z(D)`
  to the centre of `FinBimodCat.oppositeEndCat M` (where `F ⊗ G = G ∘ F`) that multiplies the
  two functors of the monoidal bimodule `FurtherTheory.rightCentreModule M`. So it is linear and
  right exact in each variable, and braided for the braiding of `Z(C)` and the reversed braiding
  of `Z(D)` (`TensorCat.FinBimodCat.isProdBraided_oppositeEndCentreFunctor`).
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- Tensoring with `z ⊙ₗ -` in the centre is right exact, as `z` has a dual. -/
instance preservesFiniteColimits_tensorLeft_leftCentreModule (z : DrinfeldCenter C.carrier) :
    Limits.PreservesFiniteColimits
      (tensorLeft ((FurtherTheory.leftCentreModule M).functor.obj z)) := by
  obtain ⟨r⟩ := C.rigid
  let _ := r
  let _ := Functor.Monoidal.mapExactPairing (FurtherTheory.leftCentreModule M).functor (ᘁz) z
  let _ : HasLeftDual ((FurtherTheory.leftCentreModule M).functor.obj z) :=
    ⟨(FurtherTheory.leftCentreModule M).functor.obj (ᘁz)⟩
  exact preservesFiniteColimits_tensorLeft_of_hasLeftDual _

/-- Tensoring with `- ⊙ᵣ w` in the centre is right exact, as `w` has a dual. -/
instance preservesFiniteColimits_tensorRight_rightCentreModule (w : DrinfeldCenter D.carrier) :
    letI := reverseBraiding (DrinfeldCenter D.carrier)
    Limits.PreservesFiniteColimits
      (tensorRight ((FurtherTheory.rightCentreModule M).functor.obj w)) := by
  obtain ⟨r⟩ := D.rigid
  let _ := r
  let _ := reverseBraiding (DrinfeldCenter D.carrier)
  let _ := Functor.Monoidal.mapExactPairing (FurtherTheory.rightCentreModule M).functor w wᘁ
  let _ : HasRightDual ((FurtherTheory.rightCentreModule M).functor.obj w) :=
    ⟨(FurtherTheory.rightCentreModule M).functor.obj wᘁ⟩
  exact preservesFiniteColimits_tensorRight_of_hasRightDual _

/-- For a finite bimodule category `M` from `C` to `D`, the canonical monoidal functor from
`Z(C) × Z(D)` to the Drinfeld centre of the category of bimodule endofunctors of `M` with
`F ⊗ G = G ∘ F`. It sends `(z, w)` to the tensor product, in the centre, of `z ⊙ₗ -` and
`- ⊙ᵣ w`, so to a functor `m ↦ (z ⊙ₗ m) ⊙ᵣ w`; the bimodule structures of these two functors
are given by the half-braidings of `z` and `w` and by the middle associator, and their
half-braidings at a bimodule functor `G` are its lineators `G (z ⊙ₗ m) ⟶ z ⊙ₗ G m` and
`G (m ⊙ᵣ w) ⟶ G m ⊙ᵣ w`. As the functor on pairs of the monoidal bimodule
`FurtherTheory.rightCentreModule M` it is linear and right exact in each variable, and braided for
the braiding of `Z(C)` and the reversed braiding of `Z(D)`.

With `F ⊗ G = F ∘ G` it is `TensorCat.FinBimodCat.endCentreFunctor M`.

See more: kong-zheng-center-functor-fully p.19
Convention: only the underlying functor of the example's structure for `Fun^rev` (`F ⊗ G = G ∘ F`: sides exchanged, by the remark before it), on pairs, not the Deligne product, `Z(D)` reversed; monoidal datum, as in Mathlib: next instance; bilinearity, right exactness, braidedness: theorems; `C`, `D` rigid. -/
def oppositeEndCentreFunctor :
    DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter M.oppositeEndCat :=
  letI := reverseBraiding (DrinfeldCenter C.carrier)
  letI := reverseBraiding (DrinfeldCenter D.carrier)
  (FurtherTheory.rightCentreModule M).toCentralBimodule.functor

/-- The monoidal structure of `oppositeEndCentreFunctor`: the products of the two one-factor
tensorators after exchanging the two middle factors by the braiding of the centre.

See more: kong-zheng-center-functor-fully p.19
Convention: only the monoidal structure of the example for `Fun^rev` (`F ⊗ G = G ∘ F`: sides exchanged, by the remark before it), on pairs in place of the Deligne product, `Z(D)` reversed; functor `oppositeEndCentreFunctor`; bilinearity, right exactness and braidedness are theorems; `C`, `D` are rigid. -/
instance oppositeEndCentreFunctorMonoidal : M.oppositeEndCentreFunctor.Monoidal :=
  letI := reverseBraiding (DrinfeldCenter C.carrier)
  letI := reverseBraiding (DrinfeldCenter D.carrier)
  (FurtherTheory.rightCentreModule M).toCentralBimodule.monoidal

/-- The canonical functor is braided for the braiding of `Z(C)` and the reversed braiding of
`Z(D)`. -/
theorem isProdBraided_oppositeEndCentreFunctor :
    letI := reverseBraiding (DrinfeldCenter D.carrier)
    IsProdBraided M.oppositeEndCentreFunctor :=
  letI := reverseBraiding (DrinfeldCenter D.carrier)
  (FurtherTheory.leftCentreModule M).isProdBraided_prod
    (FurtherTheory.rightCentreModule M).toMonoidalRightModule
    fun z w => (FurtherTheory.rightCentreModule M).centralize w z

end FinBimodCat

end TensorCat

end
