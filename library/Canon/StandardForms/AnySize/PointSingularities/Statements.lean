import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.Singularities

/-!
# The cobordism hypothesis with cone points, for targets of any size

A symmetric monoidal `(∞, n + 1)`-category is presented by a symmetric monoidal complete
`(n + 1)`-fold Segal space whose levels lie in an arbitrary universe, to which the bordisms with
isolated singular points, their links and their cones are lifted.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

/-- **The cobordism hypothesis with cone points, for targets of any size**, the case of codimension
equal to the dimension `n + 1`.  Let `Y` be a closed framed manifold of dimension `n`, possibly
empty, and `C` a symmetric monoidal `(∞, n + 1)`-category with duals, of whatever universe.  The
symmetric monoidal functors from the lifted bordisms of `Y`-manifolds, whose singular points in top
dimension are isolated, to `C` form an `∞`-groupoid, and sending a functor to its restriction to the
lifted framed bordisms together with its value at the cone on `Y` is a weak homotopy equivalence
onto the space of pairs of a framed theory and an arrow of the `n`-fold looping of `C` from the unit
to its value at `Y`.

Catalogue: qt-thm-w-std-anysize-point-singularities

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the case k = n of the statement for one kind of singularity, the source's n ≥ 1 being n + 1; C is a symmetric monoidal complete (n + 1)-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem point_singularities {n : ℕ} (Y : Link (n + 1) (Fin.last n))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} Y.datum.bord) C) ∧
      IsWeakEquivalence (liftedEvalLinkPairs Y C) :=
  sorry

end StandardForms.AnySize
