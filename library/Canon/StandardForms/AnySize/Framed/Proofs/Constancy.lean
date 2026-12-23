import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories

/-!
# Lifted framed theories with values in targets with duals

The universe-polymorphic theorem on lifted framed theories needs a positive dimension only for
targets without duals.  With duals the functors form an `∞`-groupoid in every dimension, zero
included.

## Main results

* `StandardForms.AnySize.isEssentiallyConstant_liftedFramedTheories_of_hasDuals`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie

noncomputable section

namespace StandardForms.AnySize

open AnyUniverse

/-- In every dimension, zero included, the lifted framed theories with values in a target with
duals form an `∞`-groupoid: small pieces of the target inherit the duals, and there the second
part of the framed cobordism hypothesis applies. -/
theorem isEssentiallyConstant_liftedFramedTheories_of_hasDuals {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) := by
  refine isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma _)
    (hasKanLevels_of_complete hC) fun T hT => ?_
  obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
  exact ⟨Y, hle, hKY, isEssentiallyConstant_of_iso e.hom
    (isEssentiallyConstant_liftGamma
      ((cobordism_hypothesis_framed_proved n Z hZ).2 (hdZ hd)).1)⟩

end StandardForms.AnySize
