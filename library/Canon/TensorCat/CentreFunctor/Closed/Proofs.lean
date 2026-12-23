import Canon.Lemmas.TensorCat.KongZheng.EndClosed
import Canon.Lemmas.TensorCat.KongZheng.Invariance.Equivalent
import Canon.TensorCat.CentreFunctor.Closed.Statements
import Canon.TensorCat.CentreFunctor.Nondegenerate.Proofs

/-!
# The bimodule endofunctors form a closed multifusion bimodule over the centres: proof

Proof of `TensorCat.oppositeEndBimodule_isClosed_and_isEquivalent`.
-/

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : FinTensorCat.{w, v, v} k}

/-- The bimodule endofunctors of a nonzero semisimple bimodule category between indecomposable
multifusion categories form a multifusion category whose centre is the Deligne product of the
two centres, and the bimodule so obtained depends only on the equivalence class.

Route: The cited page shows that a category and its dual have the same centre (Corollary 2.1;
`TensorCat.DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop_of_faithful`). Here this is
applied to `C ⊠ Dᵐᵒᵖ`, whose dual category on `M` is the opposite of the category of bimodule
endofunctors (`TensorCat.FinBimodCat.exists_isTensorEquivalent_oppositeEndCat`), which is therefore
multifusion (`TensorCat.FinBimodCat.isMultifusion_oppositeEndCat`), and whose centre has the
dimension of `Z(C) ⊠ Z(D)`
(`TensorCat.IsDeligneProduct.FPdimCat_center_eq_mul_of_isIndecomposable`). The product is taken with
presentations one universe up, where Deligne products are known to exist
(`TensorCat.FinTensorCat.Product`, `TensorCat.FinBimodCat.ulift`). The departure is in the last
step: the equivalence of centres given by the dual category is not compared with the canonical
functor; instead the canonical functors out of the two centres are braided with centralizing images
and the sources are non-degenerate (`TensorCat.hasTrivialMugerCenter_center_of_isIndecomposable`),
so they are fully faithful and, the dimensions multiplying, exhibit the Deligne product
(`TensorCat.isDeligneProduct_of_FPdimCat_eq_mul`). An equivalence of bimodules is carried to one of
their endofunctors over the two centres by conjugation
(`TensorCat.FinBimodCat.IsEquivalent.oppositeEndBimodule`). -/
theorem oppositeEndBimodule_isClosed_and_isEquivalent_proved
    (hC : IsIndecomposableMultifusion k C.carrier)
    (hD : IsIndecomposableMultifusion k D.carrier) :
    (∀ M : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsMultifusion k M.oppositeEndCat ∧ M.oppositeEndBimodule.IsClosed) ∧
      ∀ M N : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsSemisimple N.carrier → (∃ n : N.carrier, ¬ IsZero n) → M.IsEquivalent N →
          M.oppositeEndBimodule.IsEquivalent N.oppositeEndBimodule := by
  have := hC.1
  have := hD.1
  exact ⟨fun M _ hM => ⟨M.isMultifusion_oppositeEndCat,
      M.isClosed_oppositeEndBimodule hC.isIndecomposable hD.isIndecomposable hM⟩,
    fun _ _ _ _ _ _ h => h.oppositeEndBimodule⟩

end TensorCat
