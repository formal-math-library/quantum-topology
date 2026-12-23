import Canon.HigherCat.Adjoints
import Canon.HigherCat.EnMonoidal
import Canon.HigherCat.PointedEvaluation
import Canon.Tangle.Higher.Point

/-!
# The tangle hypothesis for `E_k`-monoidal `(∞, n)`-categories

An `E_k`-monoidal `(∞, n)`-category is a `k`-fold iterated monoid in `(∞, n)`-categories. As a
`(k + n)`-uple simplicial space it is its own `k`-fold delooping: the first `k` directions compose
objects by the monoidal product, the last `n` directions compose the morphisms, and the objects are
the `k`-morphisms. The framed `n`-dimensional tangles in `ℝ^(k+n)` form such a delooping, cut along
all `k + n` coordinates and pointed by the empty tangles. The origin of `ℝ^k`, spread out along the
last `n` coordinates, is an object of the `(∞, n)`-category that it deloops.

Monoidal functors are pointed maps of deloopings. Since an `E_k`-monoidal `(∞, n)`-category has Kan
complexes as levels, the maps into it taken up to levelwise weak equivalence of the source are the
homotopy coherent natural transformations, and they do not change when the source is replaced by
its completion. The target may lie in any universe; the spaces of tangles are small and are lifted
to it.

For `k ≥ 1` the space of base objects of an iterated monoid is contractible, so that its pointed
maps are all of its maps (`FurtherNotions.Deloopings.isWeakEquivalence_forget_of_isIteratedMonoid`).
-/

universe u

namespace HigherTangle

open CategoryTheory Opposite Simplicial HigherCat

/-- The tangle hypothesis in its `E_k`-monoidal form. Let `n ≥ 0` and `k ≥ 1` and let `X` be an
`E_k`-monoidal `(∞, n)`-category in any universe. Its iterated monoid `X.carrier` is its `k`-fold
delooping, and an object `x` of that is the base. Suppose that `X` has duals, that is, every
`k`-morphism of the delooping has a left and a right adjoint, and that `X` has adjoints, that is, so
does every `j`-morphism of `X` for `0 < j < n`, these being the `(k + j)`-morphisms of the
delooping. Then evaluation at the origin of `ℝ^k` is a weak equivalence from the space of
`E_k`-monoidal functors out of the framed `n`-dimensional tangles in `ℝ^(k+n)`, which are the
pointed maps between the deloopings, to the space of objects of `X`, the level
`(1, …, 1, 0, …, 0)` of its delooping with `k` ones. The spaces of tangles are small, and here they
are lifted to the universe of `X`.

The source deduces this from its Conjecture 1.2 on factorization homology; that conjecture is
not among the hypotheses here. Without it the claim is the tangle hypothesis of Baez and Dolan
in the form of Lurie's Theorem 4.4.7, applied to the delooping of `X`; its `E_k`-monoidal
wording is Lurie's Theorem 4.4.4.

Catalogue: qt-cor-tangle-hypothesis-2

First proved or stated (we believe): Lurie (2009), On the classification of topological field theories [proof sketch]; Ayala, Francis (2017), The cobordism hypothesis [proof conditional on a conjecture].
See more: lurie-classification-tft-cobordism-hypothesis p.107
See more: ayala-francis-cobordism-hypothesis p.25

Convention: an E_k-monoidal (∞,n)-category is a k-fold iterated monoid, which is its k-fold delooping with base object x; monoidal functors are pointed maps of deloopings, tangles uncompleted; obj(X) is the level (1,…,1,0,…,0); Conjecture 1.2 not assumed: this is Lurie's Theorem 4.4.7 for the delooping. -/
theorem isWeakEquivalence_evalAt_point (n k : ℕ) (hk : 1 ≤ k) (X : EnMonoidalCategory.{u} k n)
    (hd : AdmitsAdjoints k X.carrier)
    (ha : ∀ j : ℕ, k < j → j < k + n → AdmitsAdjoints j X.carrier) (x : X.carrier.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt
      (Functor.whiskerRight (Tang.empty 0 k n) SSet.uliftFunctor.{u, 0}) X.carrier x
      (op fun i : Fin (k + n) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌)
      (ULift.up (Tang.point 0 k n))) :=
  sorry

end HigherTangle
