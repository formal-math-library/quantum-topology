import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Uniqueness
import Canon.PrTensor.FramedFieldTheory.Proofs.Extension.Restriction

/-!
# Theories that extend

A theory of dimension `n + 1` extends every theory of dimension `n` with an equivalent value at
the point, as the latter is determined by that value.

## Main results

* `BraidedDualizability.FFT.isRestriction_of_evalPoint`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherCat.NUpleSimplicialSpace

universe u

namespace BraidedDualizability.FFT

/-- A theory with a value at the point equivalent to that of a theory of one dimension more is its
restriction. -/
theorem isRestriction_of_evalPoint {n : ℕ} (hn : 1 ≤ n)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hB : IsSymmetricMonoidalComplete B)
    (Z' : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) B).Obj)
    (Z : (symmMonoidalFun ((PBordFrGamma n n ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) ⋙ extensionFunctor n) B).Obj)
    (h : IsEquivalentObj (B.obj (1 : ℕ))
      ((symmMonoidalFun.evalObj B (ULift.up (PBordFrGamma.point (n + 1)))).app (op ⦋0⦌) Z')
      ((symmMonoidalFun.evalObj B (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌) Z)) :
    PBordFrGamma.IsRestriction Z' Z := by
  obtain ⟨ι, hι⟩ := PBordFrGamma.exists_isStabilisation n
  exact ⟨ι, hι, FFTEngine.eq_of_evalPoint hn hB _ Z (evalObj_point_restriction hι Z' ▸ h)⟩

end BraidedDualizability.FFT
