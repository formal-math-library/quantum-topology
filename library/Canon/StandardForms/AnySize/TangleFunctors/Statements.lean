import Canon.HigherCat.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.StandardForms.AnySize.Tangles

/-!
# Monoidal functors out of framed tangles form an infinity-groupoid, for targets of any size

For an `E_m`-monoidal `(∞, k)`-category `C` with duals, of whatever universe, the
`(∞, k)`-category of monoidal functors to it from the framed `k`-dimensional tangles in
`ℝ^m × ℝ^k` is an `∞`-groupoid, and evaluation at the point identifies it with the `∞`-groupoid of
objects of `C`.  The tangles are small and are lifted to the universe of `C`.
-/

universe w

open HigherCat HigherTangle

namespace StandardForms.AnySize

/-- **The tangle hypothesis for the category of monoidal functors, for targets of any size.**  Let
`0 ≤ k ≤ n` and let `m = n - k`.  Let `C` be an `E_m`-monoidal `(∞, k)`-category in an arbitrary
universe with duals or, for `m = 0`, with adjoints, given by its `m`-fold delooping `X` with an
object `x` as its base.  Then evaluation at the point, the origin of `ℝ^m`, is an equivalence from
the `(∞, k)`-category of monoidal functors from the framed `k`-dimensional tangles in `ℝ^m × ℝ^k`,
lifted to the universe of `C`, to `C` onto the underlying `∞`-groupoid `C^∼`.  This says two
things: the map `ev_∗` from the space of monoidal functors to the space of objects of `C` is a weak
homotopy equivalence, and the `(∞, k)`-category of monoidal functors is an `∞`-groupoid, so that
every transformation between two of them is invertible.

The second needs one more hypothesis for `k = n`, without which it is false.  The tangles of
codimension zero are the empty one and the whole space, so that the monoidal functors to `C` are
its objects and form `C` itself; the claim is then that `C` is an `∞`-groupoid if it is one.

Catalogue: qt-thm-w-std-anysize-tangle-functors-groupoid
See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: E_m-monoidal (∞,k)-categories are m-fold deloopings X with base x, m = n - k; duals are adjoints of m-morphisms of X; tangles uncompleted, lifted; for k = n the functors form C itself, so there the groupoid claim fails as we read it unless C is an ∞-groupoid, which is assumed in that case only. -/
theorem tangle_functors_groupoid (m k : ℕ)
    (X : NUpleSimplicialSpace.{w} (m + k)) (hX : IsKMonoidal m 0 X) (hd : AdmitsAdjoints m X)
    (ha : HasAdjoints X) (x : X.Obj) :
    IsWeakEquivalence (liftedMonoidalFun.evalPoint m k (pointedDiagram X x)) ∧
      ((m = 0 → IsEssentiallyConstant X) →
        IsEssentiallyConstant (liftedMonoidalFun m k (pointedDiagram X x))) := sorry

end StandardForms.AnySize
