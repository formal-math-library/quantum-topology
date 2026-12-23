import Canon.HigherCat.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.StandardForms.AnySize.Tangles

/-!
# The tangle hypothesis for categories of functors, for targets of any size

The framed `k`-dimensional tangles in `ℝ^m × ℝ^k` form an `E_m`-monoidal `(∞, k)`-category, which
is small and can be lifted to any universe.  The monoidal functors from it to another
`E_m`-monoidal `(∞, k)`-category of that universe, with their transformations and all higher cells,
form an `(∞, k)`-category again.  The tangle hypothesis says that this is an `∞`-groupoid, and that
it is equivalent to the `∞`-groupoid of objects of the target by evaluation at a single point.
-/

universe w

open HigherCat HigherTangle

namespace StandardForms.AnySize

/-- **The tangle hypothesis as an equivalence of `(∞, k)`-categories, for targets of any size**
(Lurie, Theorem 4.4.4).

Let `0 ≤ k ≤ n`, write `n = m + k`, and let `C` be an `E_m`-monoidal `(∞, k)`-category in an
arbitrary universe, given by its `m`-fold delooping with an object `x` as base.  Suppose that the
delooping has adjoints.  For `0 < k < n` this says that `C` has duals, and for `k = n` that `C` has
adjoints.  For `k = 0` it asks nothing of `C`, so that the configurations of points are free among
all `E_m`-spaces.  Consider the `(∞, k)`-category of `E_m`-monoidal functors to `C` from the framed
`k`-dimensional tangles in `ℝ^m × ℝ^k`, lifted to the universe of `C`, with all its transformations
and higher cells.

* Evaluation at the point `{0}` of `ℝ^m` is a weak homotopy equivalence from the space of these
  functors to the space of objects of `C`.
* If `k < n`, the `(∞, k)`-category of these functors is an `∞`-groupoid: every transformation
  between two of them is invertible, and so are the higher cells.  So evaluation at the point is an
  equivalence of `(∞, k)`-categories from it to the `∞`-groupoid of objects of `C`.

For `k = n` there are only two tangles, the empty one and the point.  An `E_0`-monoidal functor
keeps the base object, so that these functors form the `(∞, k)`-category `C` itself.  The second
part is therefore false for `k = n` when `C` is not an `∞`-groupoid, and it is asserted there for
all `C` that are.

Catalogue: qt-thm-w-std-anysize-tangle-hypothesis-functor-category

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: m = n - k; tangles lifted; C is given by its based m-fold delooping, whose adjoints are the duals of C (none asked if k = 0); Fun⊗ ≃ C^~ reads: Fun⊗ is constant up to equivalence, its objects those of C; for k = n, Tang = {∅, ∗} and Fun⊗ ≃ C, so C must be an ∞-groupoid there, else the claim fails as we read it. -/
theorem tangle_hypothesis_functor_category (m k : ℕ)
    (C : NUpleSimplicialSpace.{w} (m + k)) (hC : IsKMonoidal m 0 C) (hA : HasAdjoints C)
    (x : C.Obj) :
    IsWeakEquivalence (liftedMonoidalFun.evalPoint m k (pointedDiagram C x)) ∧
      (0 < m ∨ IsEssentiallyConstant C →
        IsEssentiallyConstant (liftedMonoidalFun m k (pointedDiagram C x))) :=
  sorry

end StandardForms.AnySize
