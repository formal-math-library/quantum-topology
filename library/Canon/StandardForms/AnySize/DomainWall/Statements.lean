import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.DomainWall

/-!
# The framed cobordism hypothesis with domain walls, for targets of any size

A symmetric monoidal `(∞, n + 1)`-category is presented by a symmetric monoidal complete
`(n + 1)`-fold Segal space whose levels lie in an arbitrary universe, to which the framed bordisms
with a domain wall and the interval that crosses the wall are lifted.  For a target with duals, a
field theory on these bordisms is a 1-morphism, its value at that interval.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

namespace StandardForms.AnySize

/-- **The framed cobordism hypothesis with domain walls, for targets of any size.** Let
`n + 1 ≥ 1` be the dimension and let `C` be a symmetric monoidal `(∞, n + 1)`-category with duals,
of whatever universe. Then the symmetric monoidal functors to `C` from the lifted framed bordisms
with a domain wall form an `∞`-groupoid, and evaluation at the lift of the standard framed interval
that crosses the wall once is a weak homotopy equivalence from the space of these functors onto the
space of all 1-morphisms of `C`.

Catalogue: qt-thm-w-std-anysize-domain-wall

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the source's n ≥ 1 is n + 1; equivariance is dropped, as for framed bordisms with boundary; small bordisms lifted to the universe of C; bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); w runs from M₋ to M₊. -/
theorem domain_wall (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C) ∧
      IsWeakEquivalence (liftedEvalCrossing n C) :=
  sorry

end StandardForms.AnySize
