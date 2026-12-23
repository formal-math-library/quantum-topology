import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.KongZheng.Composites.Nonzero
import Canon.Lemmas.TensorCat.KongZheng.EndBimoduleClosed
import Canon.Lemmas.TensorCat.KongZheng.General.CentreClauses
import Canon.Lemmas.TensorCat.KongZheng.General.EndRelativeProduct
import Canon.Lemmas.TensorCat.KongZheng.Identity.CentralMonoidal
import Canon.Lemmas.TensorCat.KongZheng.Invariance.Equivalent
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.Equivalent
import Canon.TensorCat.CentreFunctor.Functoriality.Statements

/-!
# The Drinfeld centre as a functor: proof

Proof of `TensorCat.drinfeldCenter_endBimodule_functorial`.
-/

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits FurtherNotions ComparisonTheorems.MonoidalBimodule

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Sending an indecomposable finite multi-tensor category to its centre and a finite bimodule
category to its category of bimodule endofunctors is functorial.

Route: The published proof cites that the centre is rigid
(`TensorCat.FinTensorCat.isTensor_centre_of_isIndecomposableTensorCat`) and that the endofunctors of
a composite are the relative product of those of the factors
(`TensorCat.FinBimodCat.Composite.nonempty_relativeProduct_endBimodule_of_isIndecomposable`). The
two propositions that it cites besides, on bimodule functors between products and on centres of
products, give the symmetric monoidal structure, which is not claimed here, and are not used. As in
the proof of the second result, the comparison sends a pair of endofunctors `(f, g)` to `f ⊠ g` on
the composite (`TensorCat.FinBimodCat.exists_composite'`). The departure is in showing that this is
an equivalence: the published proof composes equivalences between functor categories and relative
products, whereas here the universal property is checked at projective generators
(`TensorCat.isRelativeDeligneProduct_of_projective_generators`). The morphisms `f ⊠ g ⟶ f' ⊠ g'` are
computed by internal Homs over the centre of the middle category. The product of two freely
generated endofunctors is a projective generator, because the morphisms out of it are natural
families indexed by the objects of the middle category; these lift along epimorphisms
(`TensorCat.FinBimodCat.Composite.exists_endProd_lift`), and they detect zero objects when that
category is indecomposable. Uniqueness of the composite follows from the universal property, and the
identity bimodule is reached by evaluation at the unit object
(`TensorCat.FinBimodCat.isEquivalent_endBimodule_regular`). For multifusion categories the centre is
nondegenerate (`TensorCat.hasTrivialMugerCenter_center_of_isIndecomposable`), the bimodule of
endofunctors is closed (`TensorCat.FinBimodCat.isClosed_endBimodule`), and composites are semisimple
(`TensorCat.IsRelativeDeligneProduct.isSemisimple_of_isMultifusion`). -/
theorem drinfeldCenter_endBimodule_functorial_proved :
    (∀ C : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C →
      IsTensor k (linearMonoidalCat k C.carrier) ∧
        IsFiniteMonoidal k (linearMonoidalCat k C.carrier)) ∧
    (∀ (C D : FinTensorCat.{w, v, v} k) (M : FinBimodCat k C D), IsFiniteMonoidal k M.endCat ∧
      ∀ N : FinBimodCat k C D, M.IsEquivalent N → M.endBimodule.IsEquivalent N.endBimodule) ∧
    (∀ C : FinTensorCat.{w, v, v} k, (FinBimodCat.regular C).endBimodule.IsEquivalent
      (CentralBimodule.identity (linearMonoidalCat k C.carrier))) ∧
    (∀ C D E : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat D →
      ∀ (M : FinBimodCat k C D) (N : FinBimodCat k D E),
        (∃ P : FinBimodCat k C E, Nonempty (FinBimodCat.Composite M N P)) ∧
          ∀ P : FinBimodCat k C E, Nonempty (FinBimodCat.Composite M N P) →
            Nonempty
              (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule P.endBimodule) ∧
            ∀ R : CentralBimodule.{w, v, v} k (linearMonoidalCat k C.carrier)
                (linearMonoidalCat k E.carrier), IsFiniteMonoidal k R.carrier →
              Nonempty (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule R) →
                R.IsEquivalent P.endBimodule) ∧
    (CharZero k →
      (∀ C : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C → IsMultifusion k C.carrier →
        IsFusion k (linearMonoidalCat k C.carrier) ∧
          HasTrivialMugerCenter (linearMonoidalCat k C.carrier)) ∧
      (∀ C D : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C →
        IsMultifusion k C.carrier → IsIndecomposableTensorCat D → IsMultifusion k D.carrier →
        ∀ M : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
          IsMultifusion k M.endCat ∧ M.endBimodule.IsClosed) ∧
      ∀ C D E : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C →
        IsMultifusion k C.carrier → IsIndecomposableTensorCat D → IsMultifusion k D.carrier →
        IsIndecomposableTensorCat E → IsMultifusion k E.carrier →
        ∀ (M : FinBimodCat k C D) (N : FinBimodCat k D E) (P : FinBimodCat k C E),
          IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
          IsSemisimple N.carrier → (∃ n : N.carrier, ¬ IsZero n) →
          Nonempty (FinBimodCat.Composite M N P) →
            IsSemisimple P.carrier ∧ (∃ p : P.carrier, ¬ IsZero p) ∧
            ∀ R : CentralBimodule.{w, v, v} k (linearMonoidalCat k C.carrier)
                (linearMonoidalCat k E.carrier),
              Nonempty (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule R) →
                R.IsEquivalent P.endBimodule) := by
  refine ⟨fun C hC => ⟨FinTensorCat.isTensor_centre_of_isIndecomposableTensorCat hC,
    C.isFiniteMonoidal_centre⟩, fun _ _ M => ⟨M.isFiniteMonoidal_endCat, fun _ h => h.endBimodule⟩,
    FinBimodCat.isEquivalent_endBimodule_regular,
    fun C D E hD M N => ⟨FinBimodCat.exists_composite'.{w, v, v} M N, fun P ⟨c⟩ => ?_⟩, fun _ =>
      ⟨fun C hC _ => ?_, fun C D hC _ hD _ M _ hM => ?_,
        fun C D E _ _ hD _ _ _ M N P _ hM _ hN ⟨c⟩ => ?_⟩⟩
  · have := D.isFiniteMonoidal_centre
    obtain ⟨h⟩ := c.nonempty_relativeProduct_endBimodule_of_isIndecomposable
      ((isIndecomposableTensorCat_iff_isIndecomposable D).1 hD)
    exact ⟨⟨h⟩, fun R hR ⟨h'⟩ =>
      CentralBimodule.RelativeProduct.isEquivalent_of_isRightExactBilinear hR.tensor_bilinear
        P.isFiniteMonoidal_endCat.tensor_bilinear h' h⟩
  · have hC' := (isIndecomposableTensorCat_iff_isIndecomposable C).1 hC
    exact ⟨isFusion_center_of_isIndecomposable k hC',
      hasTrivialMugerCenter_center_of_isIndecomposable k hC'⟩
  · exact ⟨M.isMultifusion_endCat, M.isClosed_endBimodule
      ((isIndecomposableTensorCat_iff_isIndecomposable C).1 hC)
      ((isIndecomposableTensorCat_iff_isIndecomposable D).1 hD) hM⟩
  · have := D.isFiniteMonoidal_centre
    have hD' := (isIndecomposableTensorCat_iff_isIndecomposable D).1 hD
    have hP : IsSemisimple P.carrier :=
      IsRelativeDeligneProduct.isSemisimple_of_isMultifusion.{w, v, v} M.rightAction_bilinear
        N.leftAction_bilinear c.isRelativeDeligneProduct
    have : IsMultifusion k P.endBimodule.carrier := P.isMultifusion_endCat
    obtain ⟨h'⟩ := c.nonempty_relativeProduct_endBimodule_of_isIndecomposable hD'
    exact ⟨hP, IsRelativeDeligneProduct.exists_not_isZero.{w, v, v} hD' M.rightAction_bilinear
      N.leftAction_bilinear c.isRelativeDeligneProduct hM hN,
      fun R ⟨h⟩ => CentralBimodule.RelativeProduct.isEquivalent h h'⟩

end TensorCat
