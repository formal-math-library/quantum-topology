/-
The separable tensor categories form the greatest fully dualizable sub-3-category of the
3-category of finite tensor categories.
-/
import Canon.TensorCat.TC.Subcategory
import Mathlib.FieldTheory.Perfect
import Mathlib.Order.Bounds.Defs

/-!
# The greatest fully dualizable sub-3-category of finite tensor categories

* `TensorCat.exists_isTCSep_isGreatest`: over a perfect field, the separable tensor
  categories, with the semisimple bimodule categories between them and every 2-morphism
  and 3-morphism between these, form a sub-3-category of the 3-category of finite tensor
  categories; it is fully dualizable, and it contains every fully dualizable
  sub-3-category (Douglas, Schommer-Pries and Snyder).
-/

namespace TensorCat

universe w

/-- Over a perfect field `k`, the 3-category `TC^sep`, whose objects are the separable tensor
categories and whose 1-morphisms are the semisimple bimodule categories between them, with
every 2-morphism and 3-morphism between these, is the maximal fully dualizable
sub-3-category of the symmetric monoidal 3-category of finite tensor categories over `k`:
there is a sub-3-category with these cells, it is fully dualizable, and it contains every
fully dualizable sub-3-category.

Convention: the 1-morphisms of `TC^sep` are given as in Corollary 2.5.11 of the source, as the semisimple finite bimodule categories between separable tensor categories; by its Proposition 2.5.10 these are the separable bimodule categories between them.

Catalogue: qt-cor-tc-sep-is-the-maximal-fully-dualizable-sub-3-category-of-tc
First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories. -/
theorem exists_isTCSep_isGreatest (k : Type w) [Field k] [PerfectField k] :
    ∃ S : SubThreeCat k,
      S.IsTCSep ∧ IsGreatest {T : SubThreeCat k | T.IsFullyDualizable} S :=
  sorry

end TensorCat
