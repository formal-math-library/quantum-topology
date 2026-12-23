import Mathlib.Algebra.Notation.Support
import Mathlib.Order.WellFoundedSet
import Canon.GroupTheory.BiOrderableGroup

/-!
# The Malcev–Neumann series of a bi-ordered group

A series is a formal sum of elements of a bi-ordered group whose support is well-ordered. The ring
which the series form is in `Canon.Published2.MalcevNeumann.Basic`.

## See more

* A. I. Malcev, *On the embedding of group algebras in division algebras*, 1948.
* B. H. Neumann, *On ordered division rings*, Trans. Amer. Math. Soc. 66 (1949).
-/

namespace Published2.MalcevNeumann

/-- A Malcev–Neumann series of a group with a bi-ordering `r` is a formal sum of elements of the
group with coefficients in `k`, possibly infinite, in which the elements that occur form a subset
well-ordered by `r`.

See more: standard textbooks -/
@[ext]
structure Series {G : Type*} [Group G] {r : G → G → Prop} (h : Group.IsBiOrdering r) (k : Type*)
    [Zero k] where
  /-- The coefficient of an element of the group. -/
  coeff : G → k
  /-- The elements with nonzero coefficient are well-ordered. -/
  wellFoundedOn_support : (Function.support coeff).WellFoundedOn r

end Published2.MalcevNeumann
