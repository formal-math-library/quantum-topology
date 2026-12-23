import Canon.Tangle.Higher.Empty
import Canon.Tangle.Higher.Point
import Canon.HigherCat.FreeWithDuals
import Canon.FurtherTheorems.NormalTangle.Category
import Canon.FurtherTheorems.NormalTangle.Monoid

/-!
# The Baez–Dolan tangle hypothesis

The framed tangles of codimension `k` form the free `k`-monoidal higher category with duals on
one object, the framed point. In terms of `k`-fold deloopings: the delooping of the framed
tangles is equivalent to that of a `k`-monoidal higher category with duals, and pointed functors
from it to a higher category with adjoints are classified by their value at the framed point, a
`k`-fold endomorphism of the base object.

In dimensions zero and one the same holds for tangles framed by trivialisations of the normal
bundle, with duals as operations: framed points form the free monoid with involution, and isotopy
classes of framed curves the free monoidal category with duals, with the commutativity that the
codimension gives.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherCat FurtherTheorems

/-- **The Baez–Dolan tangle hypothesis** (Lurie, Theorem 4.4.4). Let `n` and `k` be natural
numbers. The framed `n`-tangles in `n + k` dimensions are presented by the `(k+n)`-uple
simplicial space `Tang 0 k n`, in delooped form: the first `k` directions place tangles side by
side, the last `n` compose them as morphisms.

They form a `k`-tuply monoidal `n`-category with duals: `Tang 0 k n` maps by a weak homotopy
equivalence at every level to a `(k+n)`-fold Segal space that has a completion in common with a
`k`-monoidal complete `n`-fold Segal space, given by its `k`-fold delooping, and this delooping has
adjoints for morphisms of all dimensions. The first map is there because completions are meant for
Segal spaces of Kan complexes, and the spaces of tangles are not Kan complexes.

And they are free on the framed point among the `k`-tuply monoidal `n`-categories with duals. Let
`X` be a complete `(k+n)`-fold Segal space with adjoints and let `x` be an object of `X`, so that
the `k`-fold endomorphisms of `x` are the objects of a `k`-monoidal `n`-category with duals. The
monoidal functors to it are the maps from the framed tangles to `X` that are constant at `x` on the
empty tangles, and restriction to the framed point is a weak homotopy equivalence from the space of
these maps to the space of `k`-fold endomorphisms of `x`. Here `X` lies in an arbitrary universe, to
which the spaces of tangles, which are small, are lifted. For `k = 0` a monoidal structure is no
structure: the maps are pointed by the empty tangle and by an arbitrary object `x`, and a `0`-fold
endomorphism is any object of `X`.

The framings here are those of Lurie's Definition 4.4.1: a nullhomotopy of the Gauss map to a fixed
plane, which trivialises the normal bundle up to homotopy, compatibly with the framing of the
ambient space.

The last clause is about tangles of dimension `n = 0` and `n = 1` in codimension `k + 1` that are
framed by trivialisations of the normal bundle alone. In these dimensions Baez and Dolan say what
duals are: operations on objects and on morphisms, which reflect tangles. The isotopy classes of
framed points form the free monoid with involution on the positive point, which is commutative if
`k > 0`. The isotopy classes of framed curves are the morphisms of a monoidal category with duals,
braided if `k > 0` and symmetric if `k > 1`, whose operations `FurtherTheorems.TangleModel` describes,
and every category of this description is free on the positive point. If
`n > 1`, duals as operations have no general definition, and with such framings the first clause
would be false: a point carries a sign there, so neither the points nor the curves in the plane are
free on a framed point if duals are adjoints
(`FurtherTheorems.NormalTangles.not_isFreeKMonoidalWithDualsOn_normallyFramed`).

Catalogue: qt-thm-baez-dolan-tangle-hypothesis

First proved or stated (we believe): Baez, Dolan (1995), Higher-dimensional algebra and topological quantum field theory [conjectured]; Lurie (2009), On the classification of topological field theories [first part, proof sketch].
See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: schommer-pries-thesis-2d-extended-tqft p.19

Convention: the first clause covers all n and k, with Lurie's framings (4.4.1); duals there are adjoints and n-categories are (∞,n)-categories. Only in the last clause, on tangles of dimension 0 and 1, are duals operations and do framings trivialise the normal bundle, as in Baez–Dolan. In the first clause, as in 4.4.4, top morphisms are spaces of tangles, with the isotopy classes as components, k-monoidal structures are deloopings, duals are unique up to equivalence, and framings are nullhomotopies of the Gauss map: normally framed points get signs and are not free, against 4.4.5. -/
theorem exists_isKMonoidal_and_isWeakEquivalence_evalAt_point :
    (∀ n k : ℕ, IsFreeKMonoidalWithDualsOn.{u} (Tang.empty 0 k n) (Tang.point 0 k n)) ∧
      ∀ k : ℕ,
        (∃ S : FramedPoints k, S.carrier.ncard = 1 ∧
          IsFreeStarMonoidOn.{v, 0} k (M := FramedPoints.IsotopyClass k) (Quotient.mk _ S)) ∧
        (∃ C : CategoryWithDuals.{0, 0} k, Nonempty (TangleModel C)) ∧
        ∀ (C : CategoryWithDuals.{0, 0} k) (T : TangleModel C),
          C.IsFreeOn.{0, 0, v, w} (T.signs.symm [true]) :=
  sorry

end HigherTangle
