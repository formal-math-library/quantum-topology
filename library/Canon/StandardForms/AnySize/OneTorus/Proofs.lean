import Canon.Lemmas.StandardForms.AnySize.Proofs.InvertiblePieces
import Canon.Lemmas.StandardForms.AnySize.Proofs.PicardValues
import Canon.FurtherTheorems.ToriDetect.Proofs
import Canon.StandardForms.AnySize.OneTorus.Statements

/-!
# One torus for each component detects invertibility, for targets of any size: proof

The theory comes from one with values in a small target, along a map under which only invertible
morphisms become invertible.  So that theory has invertible values at the framed tori, it is
invertible, and with it the given one.

## Main results

* `StandardForms.AnySize.one_torus_detects_proved`: the theorem.
-/

universe w

open CategoryTheory HigherBord HigherCat CobordismLurie

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **One torus for each component detects invertibility** (Schommer-Pries), **for targets of any
size**.

Route: for small targets this is
`FurtherTheorems.ToriDetect.isInvertibleTheory_and_factorsThroughPicard_proved`, whose route is given
there.  The source says nothing of the size of the target.  Departure: a theory with values in a
target of any universe comes from one with values in a small target, along a map under which only
invertible morphisms become invertible (`StandardForms.AnySize.exists_liftTheory_eq`), and it is
invertible when that one is (`StandardForms.AnySize.isInvertibleTheory_liftTheory`).  That an
invertible theory factors through the maximal Picard subgroupoid is
`StandardForms.AnySize.factorsThroughPicard_of_isInvertibleTheory`. -/
theorem one_torus_detects_proved {k : ℕ} (hk : 1 ≤ k) (ξ : TangentialType (1 + (k + 1)))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + (k + 1))))
      ξ.bundle.E (1 + (k + 1)) (1 + 1))) C).Obj)
    (hZ : HasInvertibleFramedTorusValues Z) :
    symmMonoidalFun.IsInvertibleTheory Z ∧ symmMonoidalFun.FactorsThroughPicard Z := by
  have h : symmMonoidalFun.IsInvertibleTheory Z := by
    obtain ⟨B, G, W, hB, rfl, hG⟩ := exists_liftTheory_eq hC Z
    refine isInvertibleTheory_liftTheory (hB.2 _) G
      (FurtherTheorems.ToriDetect.isInvertibleTheory_and_factorsThroughPicard_proved hk ξ hB W
        fun c => ?_).1
    obtain ⟨x, b, hx, hv⟩ := hZ c
    exact ⟨x, b, hx, hG 1 _ hv⟩
  exact ⟨h, factorsThroughPicard_of_isInvertibleTheory hC h⟩

end StandardForms.AnySize
