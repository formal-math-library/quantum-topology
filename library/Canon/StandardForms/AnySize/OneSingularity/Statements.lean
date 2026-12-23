import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.Singularities

/-!
# The cobordism hypothesis with one kind of singularity, for targets of any size

The field theories on framed bordisms with one kind of conical singularity, with values in a
symmetric monoidal higher category with duals whose spaces lie in an arbitrary universe, are the
pairs of a framed theory and a value on the cone.  The bordisms, the link and its cone are small
and are lifted to the universe of the target.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

/-- **The cobordism hypothesis with one kind of singularity, for targets of any size.**  Let `Y`
be a closed framed manifold of dimension `i < n`, possibly empty, framed in rank `n`, and `C` a
symmetric monoidal `(∞, n)`-category with duals, of whatever universe.  The symmetric monoidal
functors from the lifted bordisms of `Y`-manifolds, with a singular stratum of codimension
`i + 1`, to `C` form an `∞`-groupoid, and sending a functor to its restriction to the lifted
framed bordisms together with its value on the lifted cone on `Y` is a weak homotopy equivalence
onto the space of pairs of a framed theory and an arrow of the `i`-fold looping of `C` from the
unit to its value at `Y`.

Catalogue: qt-thm-w-std-anysize-one-singularity

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.97
Convention: framed, one label, no equivariance; the source's k is i + 1; Y is embedded and thickened by a box; C is a symmetric monoidal complete n-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem one_singularity {n : ℕ} {i : Fin n} (Y : Link n i)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} Y.datum.bord) C) ∧
      IsWeakEquivalence (liftedEvalLinkPairs Y C) :=
  sorry

end StandardForms.AnySize
