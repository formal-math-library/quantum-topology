/-
Surface defects between the theories of two Drinfeld centres: proof.
-/
import Canon.Lemmas.TensorCat.SurfaceDefects.DualDefect
import Canon.TensorCat.DrinfeldCenterModular.Proofs
import Canon.TensorCat.SurfaceDefects.DrinfeldCentre.Statements

/-!
# Surface defects between Drinfeld centres are bimodule categories: proof

* `TensorCat.surfaceDefects_drinfeldCenter_classified_proved`.
-/

universe w v

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

/-- **Surface defects between Drinfeld-centre theories are bimodule categories.**

Route: modularity of the centres is `TensorCat.isModular_drinfeldCenter_proved`.  Equivalences of
defects compose and invert by `TensorCat.SurfaceDefect.isEquivalent_equivalence`.  An
indecomposable semisimple bimodule category has as dual defect its category of bimodule
endofunctors, fusion by `TensorCat.FinBimodCat.IsIndecomposable.isFusion_oppositeEndCat`, with
the canonical functor to its centre, a Deligne product by
`TensorCat.FinBimodCat.isDeligneProduct_oppositeEndCentreFunctor`.  Duals are equivalent exactly
when the bimodule categories are, since these are determined by their monoidal bimodules of
endofunctors (`TensorCat.FinBimodCat.isEquivalent_of_oppositeEndBimodule`), and every defect is
a dual since a trivialisation is realised by a semisimple bimodule category
(`TensorCat.FinTensorCat.Product.exists_compatible_equivalence`), indecomposable because the
unit of its fusion category of endofunctors is simple.  Departure: the remark from which the
result is taken reads it off the corollary before it, that separable tensor categories and
semisimple bimodule categories are the fully dualizable ones, and gives no further proof.  That
corollary is not used here: both directions come from full faithfulness of the centre functor on
bimodule categories, the theorem of Kong and Zheng, whose two halves are the last two lemmas
named. -/
theorem surfaceDefects_drinfeldCenter_classified_proved (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (A B : FinTensorCat.{w, v, v} k)
    [RigidCategory A.carrier] [PivotalCategoryB A.carrier] [IsSphericalFusion k A.carrier]
    [RigidCategory B.carrier] [PivotalCategoryB B.carrier] [IsSphericalFusion k B.carrier] :
    ((∃ _ : PivotalCategoryB (DrinfeldCenter A.carrier),
        (∀ X : DrinfeldCenter A.carrier,
          (DrinfeldCenter.forget A.carrier).map (pivotalIso X).hom =
            (pivotalIso ((DrinfeldCenter.forget A.carrier).obj X)).hom) ∧
        IsSpherical (DrinfeldCenter A.carrier) ∧
          IsModular k (pivotalTwist (DrinfeldCenter A.carrier) pivotalIso pivotalIso_naturality)) ∧
      ∃ _ : PivotalCategoryB (DrinfeldCenter B.carrier),
        (∀ X : DrinfeldCenter B.carrier,
          (DrinfeldCenter.forget B.carrier).map (pivotalIso X).hom =
            (pivotalIso ((DrinfeldCenter.forget B.carrier).obj X)).hom) ∧
        IsSpherical (DrinfeldCenter B.carrier) ∧
          IsModular k (pivotalTwist (DrinfeldCenter B.carrier) pivotalIso pivotalIso_naturality)) ∧
    Equivalence (SurfaceDefect.IsEquivalent :
      SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier) →
        SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier) → Prop) ∧
    (∀ M : FinBimodCat k A B, IsSemisimple M.carrier → M.IsIndecomposable →
      ∃ S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
        S.IsDualOf M) ∧
    (∀ M N : FinBimodCat k A B, IsSemisimple M.carrier → M.IsIndecomposable →
      IsSemisimple N.carrier → N.IsIndecomposable →
        ∀ S T : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
          S.IsDualOf M → T.IsDualOf N → (S.IsEquivalent T ↔ M.IsEquivalent N)) ∧
    ∀ S : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
      ∃ M : FinBimodCat k A B, IsSemisimple M.carrier ∧ M.IsIndecomposable ∧
        ∃ T : SurfaceDefect.{w, v, v} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier),
          T.IsDualOf M ∧ S.IsEquivalent T := by
  refine ⟨⟨((isModular_drinfeldCenter_proved k A.carrier).2
        (DrinfeldCenter.isInherited k _)).2.2,
      ((isModular_drinfeldCenter_proved k B.carrier).2 (DrinfeldCenter.isInherited k _)).2.2⟩,
    SurfaceDefect.isEquivalent_equivalence,
    fun M hM hi => hi.exists_isDualOf,
    fun M N hM hMi hN _ S T hS hT => hS.isEquivalent_iff hM hMi hN hT, fun S => ?_⟩
  obtain ⟨M, hM, hMi, hS⟩ := SurfaceDefect.exists_isDualOf S
  exact ⟨M, hM, hMi, S, hS, SurfaceDefect.IsEquivalent.refl S⟩

end TensorCat
