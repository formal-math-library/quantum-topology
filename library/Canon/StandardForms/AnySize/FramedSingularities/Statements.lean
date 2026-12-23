import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.Singularities

/-!
# The cobordism hypothesis with framed singularities, for targets of any size

The field theories on framed bordisms with conical singularities with values in a symmetric
monoidal higher category with duals, whose spaces lie in an arbitrary universe, are the pairs of a
theory on the bordisms without the deepest stratum and values on the cones.  The bordisms, the
links and the cones are small and are lifted to the universe of the target.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

/-- **The cobordism hypothesis with framed singularities of any length, for targets of any size.**
Let `X` be a framed singularity datum of length `k + 1 ≤ n` and `C` a symmetric monoidal
`(∞, n)`-category with duals, of whatever universe.  The symmetric monoidal functors from the
lifted bordisms of `X`-manifolds to `C` form an `∞`-groupoid, and sending a functor to its
restriction to the manifolds with empty deepest stratum together with its values on the lifted
cones is a weak homotopy equivalence onto the space of pairs: a functor on the lifted bordisms of
the shorter datum and, for every label of the deepest stratum, an arrow of the `k`-fold looping of
`C` from the unit to the value of this functor at the lifted link.

Catalogue: qt-thm-w-std-anysize-framed-singularities

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: framed: discrete small labels, trivial bundles, no equivariance; the source's k is k + 1; C is a symmetric monoidal complete n-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed; the functor spaces are the spaces of objects. -/
theorem framed_singularities {n k : ℕ} (X : SingularityDatum n (k + 1))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} X.bord) C) ∧
      IsWeakEquivalence (liftedEvalPairs X C) :=
  sorry

end StandardForms.AnySize
