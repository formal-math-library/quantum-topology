import Canon.Lemmas.TensorCat.KongZheng.EndBimoduleClosed
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Surjective
import Canon.Lemmas.TensorCat.KongZheng.Invariance.Equivalent
import Canon.TensorCat.CentreFunctor.Closed.Proofs
import Canon.TensorCat.CentreFunctor.FullyFaithful.Statements

/-!
# Full faithfulness of the centre functor: proof

Proof of `TensorCat.endBimodule_classes_bijective`.
-/

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : FinTensorCat.{w, v, v} k}

/-- For indecomposable multifusion categories `C` and `D` the bimodules of endofunctors of
nonzero semisimple bimodule categories are multifusion and closed, they determine the bimodule
category, and every closed multifusion bimodule over the two centres is one of them.

Route: That the bimodules of endofunctors are closed, which the published proof cites from Etingof
and Ostrik, is `TensorCat.FinBimodCat.isClosed_endBimodule`; that they are multifusion is
`TensorCat.FinBimodCat.isMultifusion_endCat`, and that the centres are nondegenerate is
`TensorCat.hasTrivialMugerCenter_center_of_isIndecomposable`. As in the published proof, a closed
bimodule is read as a multifusion category whose centre is that of `C ⊠ Dᵐᵒᵖ`. The departure is what
follows: the published proof forms the relative product over the centre, identifies it with a matrix
category and recovers from it a monoidal functor out of `C`, while here the category of functors
compatible with the central objects is cut down to a minimal invariant summand on which
precomposition realises the equivalence of centres
(`TensorCat.FinBimodCat.exists_isEquivalent_endBimodule`), and the module category of such a
realisation is shown unique by transferring the natural transformations out of the actions between
two realisations (`TensorCat.FinBimodCat.isEquivalent_of_oppositeEndBimodule`). -/
theorem endBimodule_classes_bijective_proved
    (hC : IsIndecomposableMultifusion k C.carrier)
    (hD : IsIndecomposableMultifusion k D.carrier) :
    (∀ M : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsMultifusion k M.endCat ∧ M.endBimodule.IsClosed) ∧
      (∀ M N : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsSemisimple N.carrier → (∃ n : N.carrier, ¬ IsZero n) →
          (M.IsEquivalent N ↔ M.endBimodule.IsEquivalent N.endBimodule)) ∧
      ∀ P : CentralBimodule.{w, v, v} k (linearMonoidalCat k C.carrier)
          (linearMonoidalCat k D.carrier), IsMultifusion k P.carrier → P.IsClosed →
        ∃ M : FinBimodCat k C D, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
          P.IsEquivalent M.endBimodule := by
  have := hC.1
  have := hD.1
  exact ⟨fun M _ hM => ⟨M.isMultifusion_endCat,
      M.isClosed_endBimodule hC.isIndecomposable hD.isIndecomposable hM⟩,
    fun M N hM hm hN _ => ⟨fun h => h.endBimodule, fun h =>
      FinBimodCat.isEquivalent_of_oppositeEndBimodule hC.isIndecomposable hD.isIndecomposable
        hM hm hN (FinBimodCat.isEquivalent_oppositeEndBimodule_of_endBimodule h)⟩,
    fun P hP hc =>
      FinBimodCat.exists_isEquivalent_endBimodule hC.isIndecomposable hD.isIndecomposable P hP hc⟩

end TensorCat
