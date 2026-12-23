/-
Free symmetric monoidal higher categories on a fully dualizable object.
-/
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.MonoidalFun

/-!
# Free symmetric monoidal higher categories on a fully dualizable object

* `StatementNotions.IsFreeOnFullyDualizable B b`: the symmetric monoidal `(∞, n)`-category `B` is free
  on the fully dualizable object `b`.
-/

universe u

namespace StatementNotions

open CategoryTheory HigherCat

/-- A symmetric monoidal `(∞, n)`-category `B` is *free on a fully dualizable object* `b` if, for
every symmetric monoidal `(∞, n)`-category `C`, the symmetric monoidal functors from `B` to `C` form
an `∞`-groupoid, and evaluation at `b` is an equivalence from it to the `∞`-groupoid of fully
dualizable objects of `C`. The framed cobordism hypothesis says that the `n`-framed bordisms, for
`n ≥ 1`, are free on the positively framed point.

See more: schommer-pries-dualizability-low-dimensional p.23
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: `B` is any `Γ`-object that presents the category, such as the framed bordisms of Calaque and Scheimbauer, which are not completed; `C` ranges over the complete ones in the universe of `B`. -/
def IsFreeOnFullyDualizable {n : ℕ} (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (b : (B.obj (1 : ℕ)).Obj) : Prop :=
  ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : IsSymmetricMonoidalComplete C),
    IsEssentiallyConstant (symmMonoidalFun B C) ∧
      ∃ φ : (symmMonoidalFun B C).core ⟶ (fullyDualizableCore C hC : SSet.{u}),
        φ ≫ (fullyDualizableCore C hC).ι = symmMonoidalFun.evalObj C b ∧ IsWeakEquivalence φ

end StatementNotions
