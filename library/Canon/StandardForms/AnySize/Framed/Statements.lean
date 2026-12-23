import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The cobordism hypothesis for framed bordisms, for targets of any size

A symmetric monoidal `(∞, n)`-category is presented by a symmetric monoidal complete `n`-fold
Segal space whose levels lie in an arbitrary universe, to which the framed bordisms are lifted.
For `n = 0` only the part on targets with duals is claimed.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The framed cobordism hypothesis for targets of any size.** Let `C` be a symmetric monoidal
`(∞, n)`-category, of whatever universe.

If `n ≥ 1`, the symmetric monoidal functors from the lifted `n`-framed bordisms to `C` form an
`∞`-groupoid, and evaluation at the framed point takes values in the fully dualizable objects and
is a weak homotopy equivalence onto the space of fully dualizable objects of `C`.

If `C` has duals, then for every `n`, zero included, these functors form an `∞`-groupoid and
evaluation at the point is a weak homotopy equivalence onto the space of objects of `C`.

Catalogue: qt-thm-w-std-anysize-framed

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: ayala-francis-cobordism-hypothesis p.33
Convention: first part for n ≥ 1, the source's range (false for n = 0, C = ℕ); small bordisms lifted to the universe of C; bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C). -/
theorem cobordism_hypothesis_framed (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C) :
    (1 ≤ n →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core ⟶
            (fullyDualizableCore C hC : SSet.{w}),
          φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint n C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        IsWeakEquivalence (liftedEvalPoint n C)) :=
  sorry

end StandardForms.AnySize
